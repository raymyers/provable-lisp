// The logic backend: Canon definitions and properties become events of the
const T0 = Date.now();
// ACL2-logic prover (../prover.js), whose proofs mm0-c checks.
//
// The elaborator has done everything that needs types or templates; what is
// sent here is first-order and untyped:
//
// * Values: numbers are numbers, Bool is t/nil, lists are conses. A datatype
//   with one constant and one other constructor (Tree, Maybe) is nil or the
//   fields consed together; other datatypes are tagged: 'c or (list 'c f..).
// * Types become hypotheses: each parameter's type is a recognizer, such as
//   (p-list-nat xs). Nat and Int parameters are fixed (nfix, ifix) inside
//   definitions, so every definition is total on all values.
// * Function parameters and interface parameters are templates: each
//   distinct argument compiles to its own first-order function. In a generic
//   property an interface's methods are uninterpreted functions (stubs).
// * Proof steps become hints, or separate lemmas (have, cases).

import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
import { readMMB, writeMMB } from '../mmb.js';
import { Env } from '../env.js';
import { Session, runEvents, ProverError, mm0Name } from '../prover.js';
import { getLogic } from '../logic/index.js';
import { checkMMB } from '../check.js';
import { readAll } from '../sexp.js';
import { writeFileSync } from 'node:fs';
import { CanonError, show } from './reader.js';
import { prune, subst, showType, NAT } from './types.js';
import { walk } from './elaborate.js';
import { decodeTerm } from './decode.js';

const root = join(dirname(fileURLToPath(import.meta.url)), '..', '..');
let baseCache = null;
function base() {
  if (!baseCache) {
    const L = getLogic('acl2');
    baseCache = { L, mmb: readMMB(readFileSync(join(root, `${L.base}.mmb`))), mm0: readFileSync(join(root, `${L.base}.mm0`), 'utf8') };
  }
  return baseCache;
}

/** An ACL2 symbol for a Canon name: lowercase, with ^ before letters that were capitals. */
export const mangle = (s) => s.replace(/[A-Z]/g, (c) => '^' + c.toLowerCase()).replace(/[|#'`,;"\\]/g, '_');
const Q = (s) => ['quote', s];

/** Print an ACL2 s-expression (symbols are lowercase strings, numbers bigints or {num}). */
export function acl2Text(x) {
  if (Array.isArray(x)) return `(${x.map(acl2Text).join(' ')})`;
  if (typeof x === 'bigint') return String(x);
  if (x && typeof x === 'object') {
    if ('str' in x) return JSON.stringify(x.str);
    if ('num' in x) return String(x.num);
  }
  return String(x);
}

export class Prover {
  constructor(prog, file) {
    this.prog = prog;
    this.file = file;
    const { L, mmb } = base();
    this.env = new Env(mmb);
    this.session = new Session(this.env, L);
    this.session.noPush = true;
    this.session.strictOpen = true; // the guide's unfolding rule // auto never starts an induction of its own
    // design B (ADR 0002), on trial: only cited rules, whose conditions close
    // without other rules; no free-variable search; no rewriting of
    // hypotheses against each other
    this.session.designB = process.env.CANON_B === '1';
    this.session.rulesBeforeOpen = true; // a rule about a non-recursive def is tried before the def opens (unlike ACL2)
    // the one fact about conses the encoding needs that the prover does not build in
    this.run(['defthm', 'cons-car-cdr', ['implies', ['consp', 'x'], ['equal', ['cons', ['car', 'x'], ['cdr', 'x']], 'x']]]);
    this.warnings = [];
    this.reports = [];
    this.fnDone = new Map();     // specialization key -> {name, ok, waitsOn}
    this.predDone = new Map();   // type key -> recognizer name
    this.sizeDone = new Map();   // type key -> size function name (null: always 0)
    this.indDone = new Map();
    this.names = new Map();      // ACL2 name (uppercase) -> Canon form for decoding
    this.thmOf = new Map();      // prop name -> ACL2 theorem name (proven)
    this.propStatus = new Map(); // name -> 'proven' | 'open' | ...
    this.stubs = new Map();
    this.counter = 0;
    this.used = new Map();       // prop name -> rules/lemmas it used
  }

  /** Remember what an ACL2 symbol stands for, under the spellings the prover prints. */
  nameOf(sym, what) {
    const U = sym.toUpperCase();
    this.names.set(U, what);
    this.names.set(mm0Name(U), what);
  }

  takeReports() { const r = this.reports; this.reports = []; return r; }

  run(form) {
    const text = acl2Text(form);
    if (process.env.CANON_DEBUG) process.stderr.write(`[acl2] ${((Date.now() - T0) / 1000).toFixed(1)}s ${text}\n`);
    try {
      return runEvents(this.session, text);
    } catch (e) {
      if (process.env.CANON_DEBUG && e instanceof ProverError) process.stderr.write(`[acl2 failed] ${e.message}\n`);
      throw e;
    }
  }

  // ---------------------------------------------------------------------
  // types: shapes, constructors, recognizers

  shape(tname) {
    if (tname === 'List') return 'nilcons';
    const D = this.prog.types.get(tname);
    const nullary = D.ctors.filter((c) => !c.fields.length);
    if (D.ctors.length === 2 && nullary.length === 1) return 'nilcons';
    return 'tagged';
  }

  tag(cname) { const t = `k-${mangle(cname)}`; this.nameOf(t, { tag: cname }); return t; }

  ctorTerm(cname, args) {
    const c = this.prog.ctors.get(cname);
    const sh = this.shape(c.type);
    if (sh === 'nilcons') {
      if (!args.length) return 'nil';
      if (args.length === 1) return ['cons', args[0], 'nil'];
      return args.slice(0, -1).reduceRight((acc, a) => ['cons', a, acc], args.at(-1));
    }
    if (!args.length) return Q(this.tag(cname));
    return ['cons', Q(this.tag(cname)), args.reduceRight((acc, a) => ['cons', a, acc], 'nil')];
  }

  /** The test that x was built by constructor cname. */
  ctorTest(cname, x) {
    const c = this.prog.ctors.get(cname);
    const sh = this.shape(c.type);
    if (sh === 'nilcons') return c.fields.length ? ['consp', x] : ['not', ['consp', x]];
    if (!c.fields.length) return ['equal', x, Q(this.tag(cname))];
    return ['and', ['consp', x], ['equal', ['car', x], Q(this.tag(cname))]];
  }

  field(cname, k, x) {
    const c = this.prog.ctors.get(cname);
    const n = c.fields.length;
    const cdrs = (m, y) => { for (let i = 0; i < m; i++) y = ['cdr', y]; return y; };
    if (this.shape(c.type) === 'nilcons') return n === 1 ? ['car', x] : k < n - 1 ? ['car', cdrs(k, x)] : cdrs(n - 1, x);
    return ['car', cdrs(k + 1, x)];
  }

  typeKey(t) {
    t = prune(t);
    if (t.k === 'con') return t.args.length ? `${t.name}-${t.args.map((a) => this.typeKey(a)).join('-')}` : t.name;
    return '_';
  }

  /** The recognizer of type t applied to x, or null when every value has the type. */
  /**
   * A parameter's value inside a def admitted by a measure: v itself when it
   * has its type, else a fixed value of the type ((nfix v) for a Nat, and
   * (if (p v) v d) for a datatype with recognizer p and a value d). Under the
   * type hypotheses of a proof this is v; and the measure conjectures see
   * values of the right types, so lemmas about them apply.
   */
  fixTerm(t, v) {
    const f = fixed(t, v);
    if (f !== v) return f;
    const h = this.typeHyp(t, v), d = h && this.inhabitant(t);
    return h && d !== null ? ['if', h, v, d] : v;
  }

  /** A value of type t, as a term (the first constructor buildable without the type itself), or null. */
  inhabitant(t, seen = new Set()) {
    t = prune(t);
    if (t.k !== 'con') return null;
    switch (t.name) {
      case 'Nat': case 'Int': return 0n;
      case 'Bool': return 'nil';
      case 'String': return { str: '' };
    }
    const D = this.prog.types.get(t.name), key = this.typeKey(t);
    if (!D || D.opaque || seen.has(key)) return null;
    const m = new Map(D.params.map((q, k) => [q, t.args[k]]));
    for (const c of D.ctors) {
      const args = c.fields.map((fl) => this.inhabitant(subst(fl.type, m), new Set([...seen, key])));
      if (args.every((a) => a !== null)) return this.ctorTerm(c.name, args);
    }
    return null;
  }

  typeHyp(t, x) {
    t = prune(t);
    if (t.k === 'tv' || t.k === 'meta') return null;
    if (t.k !== 'con') return null;
    switch (t.name) {
      case 'Nat': return ['natp', x];
      case 'Int': return ['integerp', x];
      case 'Bool': return ['booleanp', x];
      case 'String': return ['stringp', x];
    }
    // a type nested in one whose recognizer is being built (Sexp in (List Sexp)): no recognizer, as recognizers cannot be mutually recursive
    if (this.building?.size && !this.building.has(this.typeKey(t)) && mentionsBuilding(this, t)) return null;
    // (nor one being built further out: only the innermost may refer to itself)
    if (this.buildStack?.length && this.building.has(this.typeKey(t)) && this.buildStack.at(-1) !== this.typeKey(t)) return null;
    return [this.recognizer(t), x];
  }

  recognizer(t) {
    const key = this.typeKey(t);
    if (this.predDone.has(key)) return this.predDone.get(key);
    const name = `p-${mangle(key)}`;
    this.predDone.set(key, name);
    (this.building ??= new Set()).add(key);
    (this.buildStack ??= []).push(key);
    const D = this.prog.types.get(t.name);
    const m = new Map(D.params.map((p, k) => [p, t.args[k]]));
    const x = 'x';
    const ok = (c) => {
      const hs = c.fields.map((fl, k) => this.typeHyp(subst(fl.type, m), this.field(c.name, k, x))).filter(Boolean);
      // the exact shape: a one-field nilcons value and tagged values end in nil
      const n = c.fields.length;
      let end = null;
      if (this.shape(t.name) === 'nilcons' && n === 1) end = ['equal', ['cdr', x], 'nil'];
      // the inner cells of a nilcons value with three or more fields are conses
      if (this.shape(t.name) === 'nilcons') { let y = x; for (let i = 1; i <= n - 2; i++) { y = ['cdr', y]; hs.unshift(['consp', y]); } }
      if (this.shape(t.name) === 'tagged' && n) { let y = x; for (let i = 0; i <= n; i++) y = ['cdr', y]; end = ['equal', y, 'nil']; }
      if (end) hs.push(end);
      return hs.length ? (hs.length === 1 ? hs[0] : ['and', ...hs]) : 't';
    };
    // test consp first, so that the recognizer opens when the shape is known
    let body;
    if (this.shape(t.name) === 'nilcons') {
      const c1 = D.ctors.find((c) => c.fields.length);
      body = ['if', ['consp', x], ok(c1), ['equal', x, 'nil']];
    } else {
      let pairs = 'nil', atoms = 'nil';
      for (const c of [...D.ctors].reverse()) {
        if (c.fields.length) pairs = ['if', ['equal', ['car', x], Q(this.tag(c.name))], ok(c), pairs];
        else atoms = ['if', ['equal', x, Q(this.tag(c.name))], 't', atoms];
      }
      body = ['if', ['consp', x], pairs, atoms];
    }
    this.building.delete(key);
    this.buildStack.pop();
    this.run(['defun', name, [x], body]);
    this.nameOf(name, { recognizer: t });
    // a recognizer is not Canon code: it opens whenever its shape test is decided,
    // so that a fact (p xs) gives the types of the parts of xs
    (this.session.looseOpen ??= new Set()).add(name.toUpperCase());
    // a value of (List Nat) is a value of (List A): the recognizer implies the one with its arguments erased
    const erased = { ...t, args: t.args.map(() => ({ k: 'tv', name: '_' })) };
    if (t.args.length && this.typeKey(erased) !== key) {
      const gen = this.recognizer(erased);
      (this.session.typeRules ??= new Set()).add(`${name}-sub`.toUpperCase());
      try { this.run(['defthm', `${name}-sub`, ['implies', [name, 'x'], [gen, 'x']]]); } catch (e) { if (!(e instanceof ProverError)) throw e; }
    }
    return name;
  }

  /**
   * The built-in size at type t: the number of constructors (numbers, Bools
   * and strings count 0), as an ACL2 function z-<type key>; null when it is
   * always 0. A type variable's values have an unknown size, (nfix (s-size x)).
   * Types nested through t, as (List Sexp) in Sexp, share one function with a
   * selector, z$<key> (i x).
   */
  sizeFn(t) {
    t = prune(t);
    if (t.k !== 'con') {
      if (!this.sizeDone.has('_')) {
        this.session.defstub('S-SIZE', ['X']);
        this.run(['defun', 'z-_', ['x'], ['nfix', ['s-size', 'x']]]);
        this.nameOf('z-_', { size: true });
        this.sizeDone.set('_', 'z-_');
      }
      return 'z-_';
    }
    if (['Nat', 'Int', 'Bool', 'String', 'Unit', 'IO'].includes(t.name)) return null;
    const key = this.typeKey(t);
    if (this.sizeDone.has(key)) return this.sizeDone.get(key);
    const D = this.prog.types.get(t.name);
    if (!D || D.opaque) return null;
    // the group: t and the field types that mention t
    const fieldTypes = (u) => {
      const Du = this.prog.types.get(u.name);
      const m = new Map(Du.params.map((q, k) => [q, u.args[k]]));
      return Du.ctors.flatMap((c) => c.fields.map((fl) => prune(subst(fl.type, m))));
    };
    const mentions = (u) => u.k === 'con' && (this.typeKey(u) === key || u.args.some(mentions));
    const group = [t];
    for (const f of fieldTypes(t)) if (f.k === 'con' && this.typeKey(f) !== key && mentions(f) && !group.some((g) => this.typeKey(g) === this.typeKey(f))) group.push(f);
    // types nested through t (Sexp with (List Sexp)) share one function with a
    // selector i, as there is no mutual recursion
    const names = group.map((g) => `z-${mangle(this.typeKey(g))}`);
    group.forEach((g, i) => this.sizeDone.set(this.typeKey(g), names[i]));
    const grp = group.length > 1 ? `z$${mangle(key)}` : null;
    const bodyOf = (u) => {
      const Du = this.prog.types.get(u.name);
      const m = new Map(Du.params.map((q, k) => [q, u.args[k]]));
      const ctorSize = (c) => {
        const parts = c.fields.map((fl, k) => {
          const ft = prune(subst(fl.type, m)), y = this.field(c.name, k, 'x');
          const gi = ft.k === 'con' ? group.findIndex((g) => this.typeKey(g) === this.typeKey(ft)) : -1;
          if (gi >= 0) return grp ? [grp, gi, y] : [names[0], y];
          const f = this.sizeFn(ft);
          return f ? [f, y] : null;
        }).filter(Boolean);
        return parts.length ? ['+', 1, ...parts] : 1;
      };
      if (this.shape(u.name) === 'nilcons') return ['if', ['consp', 'x'], ctorSize(Du.ctors.find((c) => c.fields.length)), 1];
      let pairs = 1;
      for (const c of [...Du.ctors].reverse()) if (c.fields.length) pairs = ['if', ['equal', ['car', 'x'], Q(this.tag(c.name))], ctorSize(c), pairs];
      return ['if', ['consp', 'x'], pairs, 1];
    };
    if (grp) {
      let body = bodyOf(group.at(-1));
      for (let i = group.length - 2; i >= 0; i--) body = ['if', ['equal', 'i', i], bodyOf(group[i]), body];
      this.run(['defun', grp, ['i', 'x'], body]);
      this.nameOf(grp, { size: true });
      this.natType({ name: grp }, ['i', 'x']);
      group.forEach((g, i) => { this.run(['defun', names[i], ['x'], [grp, i, 'x']]); this.nameOf(names[i], { size: true }); });
    } else {
      this.run(['defun', names[0], ['x'], bodyOf(t)]);
      this.nameOf(names[0], { size: true });
      this.natType({ name: names[0] }, ['x']);
    }
    return names[0];
  }

  // ---------------------------------------------------------------------
  // functions and their specializations

  /** Template arguments as descriptors with stable keys. */
  descr(t, tenv, scope) {
    switch (t.k) {
      case 'def': return { k: 'def', name: t.name, key: t.name };
      case 'impl': return { k: 'impl', name: t.name, key: t.name };
      case 'tparam': case 'iparam': return tenv.get(t.name);
      case 'lam': {
        const caps = freeVars(t.body, new Set(t.params));
        const id = t.id ?? (t.id = ++this.counter);
        const inner = [...templateParamsUsed(t.body)].map((n) => tenv.get(n)?.key ?? n).join(',');
        // captured values are passed from the enclosing scope
        return { k: 'lam', lam: t, caps, capArgs: caps.map((v) => scope.var(v)), tenv, key: `lam${id}[${inner}]` };
      }
    }
    throw new Error(`bad template ${t.k}`);
  }

  /** Ensure the specialization of def `name` at template descriptors `ds` exists; returns {name, extra} */
  fn(name, ds = []) {
    const key = `${name}<${ds.map((d) => d.key).join(';')}>`;
    if (this.fnDone.has(key)) return this.fnDone.get(key);
    const d = this.prog.defs.get(name);
    const acl = `c-${mangle(name)}${ds.length ? '$' + (this.fnDone.size + 1) : ''}`;
    // captured values of lambda arguments become leading parameters
    const capParams = [];
    const tenv = new Map();
    ds.forEach((ds_, k) => {
      const p = d.templates[k];
      if (ds_.k === 'lam') {
        const names = ds_.caps.map((_, j) => `w-${mangle(p)}-${j + 1}`);
        capParams.push(...names);
        tenv.set(p, { ...ds_, capArgs: names, key: ds_.key });
      } else tenv.set(p, ds_);
    });
    const info = { name: acl, caps: capParams.length, ok: true, waitsOn: [], canon: name, ds };
    this.fnDone.set(key, info);
    this.nameOf(acl, { fn: name, ds, caps: capParams.length });
    if (!d.body) {
      // declared only: an uninterpreted function
      info.ok = false;
      info.waitsOn = [];
      info.undefined = true;
      return info;
    }
    const vparams = d.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
    // with an explicit :measure, Nat and Int parameters are fixed so the measure conjectures hold for all values
    const fix = d.measure ? (t, v) => this.fixTerm(t, v) : (_, v) => v;
    const scope = new Scope(this, vparams.map((p) => p.name), new Map(vparams.map((p) => [p.name, fix(p.type, `v-${mangle(p.name)}`)])));
    const cx = { tenv, self: { name, key, info, templates: d.templates }, deps: new Set() };
    let body, meas = null;
    try {
      body = this.term(d.body, scope, cx);
      if (d.measure) meas = ['nfix', this.term(d.measure, scope, cx)];
    } catch (e) {
      if (e instanceof Blocked) { info.ok = false; info.waitsOn = e.waitsOn; return info; }
      throw e;
    }
    const formals = [...capParams, ...vparams.map((p) => `v-${mangle(p.name)}`)];
    for (const p of vparams) this.nameOf(`V-${mangle(p.name)}`, { var: p.name, type: p.type });
    const ev = ['defun', acl, formals, ...(meas ? [['declare', ['xargs', ':measure', meas]]] : []), body];
    const snap0 = this.session.snapshot();
    try {
      try {
        this.run(ev);
        if (meas) info.meas = { meas, formals };
        // a measure over several parameters: the prover cannot induct on the def
        // directly, so (induct (f ..)) and its type lemmas use the pair scheme, as
        // for a lexicographic order
        if (meas) {
          const vs = new Set();
          const scan = (x) => { if (typeof x === 'string') { if (formals.includes(x)) vs.add(x); } else if (Array.isArray(x) && x[0] !== 'quote') x.forEach(scan); };
          scan(meas);
          if (vs.size > 1) {
            // the scheme follows the body as written (not with its parameters
            // fixed), under the parameters' types, so that its induction
            // hypotheses are at the calls a goal shows
            const scope0 = new Scope(this, vparams.map((p) => p.name), new Map(vparams.map((p) => [p.name, `v-${mangle(p.name)}`])));
            let raw = null;
            try { raw = this.term(d.body, scope0, { ...cx, deps: new Set() }); } catch (e) { if (!(e instanceof Blocked)) throw e; }
            const hyps = vparams.map((p) => this.typeHyp(p.type, `v-${mangle(p.name)}`)).filter(Boolean);
            const sch = raw && hyps.length ? ['if', hyps.length === 1 ? hyps[0] : ['and', ...hyps], raw, 'nil'] : raw ?? body;
            info.lex = { meas, formals, body: sch };
          }
        }
      } catch (e) {
        if (!(e instanceof ProverError) || d.measure || !d.selfCalls.length) throw e;
        // a Nat parameter counting down, as (f (- n 1)) under (= n 0): the
        // parameter itself as the measure, as if written :measure n
        const nat = this.natAdmit(acl, formals, vparams, d, cx);
        if (nat) { body = nat.body; info.meas = { meas: nat.meas, formals }; }
        else {
          // no single parameter's size decreases: a lexicographic order of sizes
          if (vparams.length < 2) throw e;
          const meas = this.lexAdmit(acl, formals, vparams, body);
          if (!meas) throw e;
          info.lex = { meas, formals, body };
        }
      }
    } catch (e) {
      if (!(e instanceof ProverError)) throw e;
      this.session.restore(snap0); // (a failed attempt may have proved some of its lemmas)
      info.ok = false;
      info.failure = e.message;
      // the measure obligations of the Canon def are open
      info.waitsOn = d.selfCalls.map((_, k) => `${name}.measure.${k + 1}`);
      if (!info.waitsOn.length) info.waitsOn = [`${name}.measure.1`];
      return info;
    }
    if (d.ret && prune(d.ret).k === 'con' && prune(d.ret).name === 'Nat' && d.selfCalls.length) this.natType(info, formals, d);
    else this.returnType(info, formals, d, vparams, tenv);
    return info;
  }

  /**
   * Admit a def with a Nat parameter as its measure, trying each in turn. As
   * with an explicit :measure, the parameters are fixed (nfix, ifix) in the
   * body so that the measure conjectures hold for all values. The body admitted, or null.
   */
  natAdmit(acl, formals, vparams, d, cx) {
    const nats = vparams.filter((p) => { const t = prune(p.type); return t.k === 'con' && t.name === 'Nat'; });
    if (!nats.length) return null;
    const scope = new Scope(this, vparams.map((p) => p.name), new Map(vparams.map((p) => [p.name, this.fixTerm(p.type, `v-${mangle(p.name)}`)])));
    let body;
    try { body = this.term(d.body, scope, cx); } catch (e) { if (e instanceof Blocked) return null; throw e; }
    for (const p of nats) {
      const snap = this.session.snapshot();
      try {
        const meas = ['nfix', `v-${mangle(p.name)}`];
        this.run(['defun', acl, formals, ['declare', ['xargs', ':measure', meas]], body]);
        return { body, meas };
      } catch (e) {
        if (!(e instanceof ProverError)) throw e;
        this.session.restore(snap);
      }
    }
    return null;
  }

  /**
   * Admit a def by a lexicographic order of its parameters' sizes, trying the
   * orders of 2 and then 3 parameters. The measure of (c1 .. cn) is the E0
   * ordinal (cons E c_n) with E = (+ 1 c1) for n = 2 and E = (cons E' c_(n-1))
   * above: w^(1+c1) + c2, and so on, compared lexicographically.
   */
  lexAdmit(acl, formals, vparams, body) {
    const vs = vparams.map((p) => `v-${mangle(p.name)}`);
    const orders = [];
    for (const a of vs) for (const b of vs) if (a !== b) orders.push([a, b]);
    if (vs.length >= 3) for (const a of vs) for (const b of vs) for (const c of vs) if (new Set([a, b, c]).size === 3) orders.push([a, b, c]);
    const size = (v) => ['acl2-count', v];
    const expo = (cs) => (cs.length === 1 ? ['+', 1, size(cs[0])] : ['cons', expo(cs.slice(0, -1)), size(cs.at(-1))]);
    for (const o of orders.slice(0, 24)) {
      const meas = ['cons', expo(o.slice(0, -1)), size(o.at(-1))];
      const snap = this.session.snapshot();
      try {
        this.run(['defun', acl, formals, ['declare', ['xargs', ':measure', meas]], body]);
        return meas;
      } catch (e) {
        if (!(e instanceof ProverError)) throw e;
        this.session.restore(snap); // (a failed attempt may have proved some of its lemmas)
      }
    }
    return null;
  }

  /**
   * An induction scheme over one variable p for a def admitted by a
   * lexicographic measure: the def's formals are (car p), (car (cdr p)), ..,
   * and each recursive call (f a b) is a call on (cons a b). Its measure is
   * the def's with the same substitution, so its induction hypotheses are at
   * the recursive calls' arguments.
   */
  pairScheme(info) {
    const name = `i$${info.name}`;
    if (this.pairDone?.has(name)) return this.pairDone.get(name);
    const { meas, formals, body } = info.lex;
    const proj = formals.map((_, k) => {
      let y = 'p';
      for (let i = 0; i < k; i++) y = ['cdr', y];
      return k === formals.length - 1 ? y : ['car', y];
    });
    const tup = (as) => as.slice(0, -1).reduceRight((acc, a) => ['cons', a, acc], as.at(-1));
    const sub = (x) => {
      if (typeof x === 'string') { const k = formals.indexOf(x); return k >= 0 ? proj[k] : x; }
      if (!Array.isArray(x)) return x;
      if (x[0] === 'quote') return x;
      if (x[0] === info.name) return [name, tup(x.slice(1).map(sub))];
      return x.map(sub);
    };
    const info2 = { name, vars: formals, proj, tup };
    this.run(['defun', name, ['p'], ['declare', ['xargs', ':measure', sub(meas)]], sub(body)]);
    (this.pairDone ??= new Map()).set(name, info2);
    return info2;
  }

  /** A Nat-valued recursive function: prove (natp (f ...)) for linear arithmetic and type reasoning. */
  natType(info, formals, d) {
    const call = [info.name, ...formals];
    for (const [suffix, concl] of [['nat', ['integerp', call]], ['nonneg', ['<=', '0', call]]]) {
      const S = this.session, budget = S.stepBudget;
      S.stepBudget = 200000; // best effort: these lemmas help, nothing needs them
      try { this.lexThm(info, `${info.name}-${suffix}`, concl, formals); } catch (e) { if (!(e instanceof ProverError)) throw e; if (process.env.CANON_DEBUG) console.error('[natType]', info.name, suffix, e.message); } finally { S.stepBudget = budget; }
    }
  }

  /**
   * (defthm name concl) about a def's formals; for a def admitted by a
   * lexicographic measure, which the prover cannot induct on by itself, by
   * induction on its pair scheme (as (induct (f ..)) does) and then the
   * instance p := (cons a b).
   */
  lexThm(info, name, concl, formals, extra = []) {
    (this.session.typeRules ??= new Set()).add(name.toUpperCase());
    if (!info.lex) return this.run(['defthm', name, concl, ...extra]);
    const scheme = this.pairScheme(info);
    const sub = (x) => {
      if (typeof x === 'string') { const k = formals.indexOf(x); return k >= 0 ? scheme.proj[k] : x; }
      return Array.isArray(x) ? (x[0] === 'quote' ? x : x.map(sub)) : x;
    };
    const aux = `${name}$pair`;
    const snap = this.session.snapshot();
    try {
      this.run(['defthm', aux, sub(concl), ':rule-classes', 'nil', ':hints', [[{ str: 'Goal' }, ':induct', [scheme.name, 'p']]]]);
      this.run(['defthm', name, concl, ...extra, ':hints', [[{ str: 'Goal' }, ':use', [[':instance', aux, ['p', scheme.tup(formals)]]], ':do-not-induct', 't']]]);
    } catch (e) {
      this.session.restore(snap);
      throw e;
    }
  }

  /** A def returning a datatype: prove its result has the type, given its parameters' types (ACL2's type prescriptions). */
  returnType(info, formals, d, vparams, tenv) {
    const rt = prune(d.ret);
    if (rt.k !== 'con' || ['Nat', 'Int', 'Bool', 'String', 'IO', 'Unit'].includes(rt.name)) return;
    // type variables bound by templates (an impl's types) are erased
    const hyp = this.typeHyp(rt, [info.name, ...formals]);
    if (!hyp) return;
    const hyps = vparams.map((p) => this.typeHyp(p.type, `v-${mangle(p.name)}`)).filter(Boolean);
    // nested implications: the rewriter relieves each hypothesis of a rule separately
    const concl = hyps.reduceRight((acc, h) => ['implies', h, acc], hyp);
    const saved = this.session.noPush;
    this.session.noPush = false;
    try { this.lexThm(info, `${info.name}-type`, concl, formals); } catch (e) { if (!(e instanceof ProverError)) throw e; if (process.env.CANON_DEBUG) console.error("[returnType]", info.name, e.message.split("\n")[0]); } finally { this.session.noPush = saved; }
  }

  /** An uninterpreted function for an interface method in a generic property. */
  stub(iface, param, method) {
    const key = `${iface}.${param}.${method}`;
    if (this.stubs.has(key)) return this.stubs.get(key);
    const I = this.prog.ifaces.get(iface);
    const m = I.methods.get(method);
    const name = `s-${mangle(param)}.${mangle(method)}`;
    const formals = m.params.map((p) => `v-${mangle(p.name)}`);
    this.session.defstub(name.toUpperCase(), formals.map((f) => f.toUpperCase()), prune(m.ret).name === 'Bool');
    this.nameOf(name, { method: `${param}.${method}` });
    this.stubs.set(key, name);
    return name;
  }

  // ---------------------------------------------------------------------
  // terms

  term(e, scope, cx) {
    const t = (y) => this.term(y, scope, cx);
    switch (e.k) {
      case 'num': return e.value;
      case 'bool': return e.value ? 't' : 'nil';
      case 'str': return { str: e.value };
      case 'var': return scope.var(e.name);
      case 'ctor': {
        const args = e.args.map(t);
        // rebuilding a matched value from its fields is that value: (cons h t) in
        // the case (cons h t) of xs is xs, which keeps recursive calls on it structural
        const same = (a, b) => a === b || (Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((y, k) => same(y, b[k])));
        const x = args.length && (scope.known ?? []).find(([y, c]) => c === e.name && args.every((a, k) => same(a, this.field(c, k, y))));
        return x ? x[0] : this.ctorTerm(e.name, args);
      }
      case 'if': return ['if', t(e.c), t(e.a), t(e.b)];
      case 'let': return this.term(e.body, scope.bind(e.name, t(e.value)), cx);
      case 'match': return this.matchTerm(e, scope, cx);
      case 'prim': return this.prim(e, t);
      case 'call': {
        const d = this.prog.defs.get(e.name);
        const ds = e.targs.map((a) => this.descr(a, cx.tenv, scope));
        let info;
        if (cx.self && e.name === cx.self.name && ds.every((x, k) => x.key === cx.tenv.get(cx.self.templates[k])?.key)) info = cx.self.info;
        else info = this.fn(e.name, ds);
        if (!info.ok && info !== cx.self?.info) throw new Blocked(info.undefined ? [`${e.name}`] : info.waitsOn, info.undefined);
        cx.deps?.add(e.name);
        const caps = ds.flatMap((x) => (x.k === 'lam' ? x.capArgs : []));
        return [info.name, ...caps, ...e.args.map(t)];
      }
      case 'tcall': {
        const f = cx.tenv.get(e.param);
        if (!f) throw new Error(`no binding for ${e.param}`);
        if (f.k === 'def') return this.term({ k: 'call', name: f.name, targs: [], args: e.args, ty: e.ty }, scope, cx);
        if (f.k === 'lam') {
          // the lambda's body, with its captured variables bound to the captured values
          let sc = new Scope(this, [], new Map());
          f.caps.forEach((v, k) => { sc = sc.bind(v, f.capArgs[k]); });
          f.lam.params.forEach((v, k) => { sc = sc.bind(v, t(e.args[k])); });
          return this.term(f.lam.body, sc, { ...cx, tenv: f.tenv });
        }
        if (f.k === 'free') return [f.name, ...e.args.map(t)];
        throw new Error(`cannot call template ${f.k}`);
      }
      case 'icall': {
        const b = cx.tenv.get(e.param);
        if (!b) throw new Error(`no binding for ${e.param}`);
        if (b.k === 'impl') return this.term({ k: 'call', name: `${b.name}.${e.method}`, targs: [], args: e.args, ty: e.ty }, scope, cx);
        if (b.k === 'stub') return [this.stub(b.iface, b.param, e.method), ...e.args.map(t)];
        throw new Error(`cannot call method of ${b.k}`);
      }
    }
    throw new Error(`cannot translate ${e.k}`);
  }

  prim(e, t) {
    const a = e.args.map(t);
    const num = prune(e.nty ?? e.ty);
    const nat = num.k === 'con' && num.name === 'Nat';
    switch (e.op) {
      case 'and': return ['if', a[0], a[1], 'nil'];
      case 'or': return ['if', a[0], 't', a[1]];
      case 'not': return ['not', a[0]];
      case 'implies': return ['implies', a[0], a[1]];
      case '=': return ['equal', a[0], a[1]];
      case '+': return ['+', a[0], a[1]];
      case '*': {
        // multiplication by a small constant is repeated addition (linear arithmetic sees it)
        const k = typeof a[0] === 'bigint' ? 0 : typeof a[1] === 'bigint' ? 1 : -1;
        if (k >= 0 && a[k] >= 0n && a[k] <= 16n) {
          const n = Number(a[k]), x = a[1 - k];
          if (n === 0) return '0';
          let r = x;
          for (let i = 1; i < n; i++) r = ['+', x, r];
          return r;
        }
        return ['*', a[0], a[1]];
      }
      case '-': return nat ? ['if', ['<', a[0], a[1]], '0', ['-', a[0], a[1]]] : ['-', a[0], a[1]];
      case '<': return ['<', a[0], a[1]];
      case '<=': return ['<=', a[0], a[1]];
      case '>': return ['>', a[0], a[1]];
      case '>=': return ['>=', a[0], a[1]];
      case '??': return ['if', ['consp', a[0]], ['car', a[0]], a[1]];
      case 'size': { const f = this.sizeFn(e.args[0].ty); return f ? [f, a[0]] : '0'; }
      case '/': case '%': {
        if (!nat) throw new CanonError('logic', 'E016', `${e.op} on Int is not in the logic yet`);
        return [this.natDiv(e.op), a[0], a[1]];
      }
    }
    throw new CanonError('logic', 'E016', `${e.op} is not in the logic`);
  }

  natDiv(op) {
    const name = op === '/' ? 'c-nat-div' : 'c-nat-mod';
    if (!this.fnDone.has(name)) {
      this.fnDone.set(name, { name });
      // one test for the base case, so that a call opens only when it is decided
      // (testing b first would unfold (a - b), (a - 2b), ... while (< a b) is unknown)
      const base = ['or', ['zp', 'b'], ['<', ['nfix', 'a'], 'b']];
      const body = op === '/'
        ? ['if', base, '0', ['+', '1', [name, ['-', ['nfix', 'a'], 'b'], 'b']]]
        : ['if', base, ['nfix', 'a'], [name, ['-', ['nfix', 'a'], 'b'], 'b']];
      this.run(['defun', name, ['a', 'b'], ['declare', ['xargs', ':measure', ['nfix', 'a']]], body]);
    }
    return name;
  }

  matchTerm(e, scope, cx) {
    // the scrutinee is a variable or bound to one by substitution (terms are pure)
    const s = this.term(e.scrut, scope, cx);
    const build = (i) => {
      const cl = e.clauses[i];
      const binds = [], known = [];
      const test = this.patTest(cl.pat, s, binds, known);
      let sc = scope;
      for (const [v, x] of binds) sc = sc.bind(v, x);
      for (const [x, c] of known) sc = sc.know(x, c);
      const body = this.term(cl.body, sc, cx);
      if (i === e.clauses.length - 1 || test === 't') return body;
      return ['if', test, body, build(i + 1)];
    };
    return build(0);
  }

  patTest(p, x, binds, known = []) {
    if (p.k === 'wild') return 't';
    if (p.k === 'pvar') { binds.push([p.name, x]); return 't'; }
    const tests = [this.ctorTest(p.name, x)];
    if (p.args.length) known.push([x, p.name]);
    p.args.forEach((q, k) => {
      const tq = this.patTest(q, this.field(p.name, k, x), binds, known);
      if (tq !== 't') tests.push(tq);
    });
    return tests.length === 1 ? tests[0] : ['and', ...tests];
  }

  // ---------------------------------------------------------------------
  // measures

  async proveMeasure(it) {
    const d = this.prog.defs.get(it.def);
    if (d.templates.length) {
      // a generic def is admitted at each specialization; the obligation is checked at a stub
      return { status: 'proven' };
    }
    const info = this.fn(it.def, []);
    if (info.ok) return { status: 'proven' };
    if (info.undefined || !info.failure) return { status: 'open', code: 'E030' };
    // a proof of one of the def's obligations: its (use lemma ...) hints are
    // rules for admitting the def again (one admission proves every obligation)
    const pf = [...this.prog.proofs.values()].find((q) => q.name.startsWith(`${it.def}.measure.`));
    if (!pf) return { status: 'open', code: 'E030' };
    const names = [];
    for (const st of pf.steps) {
      if (st === 'auto') continue;
      if (!Array.isArray(st) || (st[0] !== 'use' && st[0] !== 'auto') || !st.slice(1).every((h) => typeof h === 'string'))
        throw new CanonError(pf.name, 'E020', `a measure obligation's proof takes (use lemma ...) with lemma names only, got ${show(st)}`);
      names.push(...st.slice(1));
    }
    const waits = [];
    for (const n of names) {
      if (!this.prog.props.has(n)) throw new CanonError(pf.name, 'E020', `(use ${n}): ${n} is not a property`);
      const r = this.ensure(n);
      if (r?.status !== 'proven') waits.push(n);
    }
    if (waits.length) return { status: 'blocked', waitsOn: waits };
    const S = this.session, saved = new Set(S.disabled);
    for (const n of names) S.disabled.delete(this.thmOf.get(n).thm.toUpperCase());
    let info2;
    try {
      this.fnDone.delete(`${it.def}<>`);
      info2 = this.fn(it.def, []);
    } finally { S.disabled = saved; }
    if (info2.ok) return { status: 'proven', uses: names };
    return { status: 'open', code: 'E030' };
  }

  // ---------------------------------------------------------------------
  // properties

  /** The obligation of an impl for an interface property, as a property. */
  implObligation(impl, propName) {
    const I = this.prog.ifaces.get(impl.iface);
    const p = I.props.find((q) => q.name === propName);
    const tm = new Map(I.tparams.map((v, k) => [v, impl.targs[k]]));
    return { ...p, name: `${impl.name}.${p.short}`, params: p.params.map((q) => ({ ...q, type: subst(q.type, tm) })), selfImpl: impl.name, tm };
  }

  hasWitness(iname) {
    for (const impl of this.prog.impls.values()) {
      if (impl.iface !== iname) continue;
      const I = this.prog.ifaces.get(iname);
      if (I.props.every((p) => this.propStatus.get(`${impl.name}.${p.short}`) === 'proven' || this.prog.files.get(impl.file)?.base)) return true;
    }
    return false;
  }

  /** The statement of a property: {formals, hyps, concl} as ACL2 terms. */
  statement(p, tenvExtra = new Map()) {
    const vals = p.params.filter((q) => q.type.k !== 'fn' && q.type.k !== 'iface');
    const tenv = new Map(tenvExtra);
    for (const q of p.params) {
      if (q.type.k === 'iface' && !tenv.has(q.name)) tenv.set(q.name, { k: 'stub', iface: q.type.name, param: q.name, key: `stub:${q.name}` });
      if (q.type.k === 'fn' && !tenv.has(q.name)) tenv.set(q.name, this.freeFn(q));
    }
    if (p.selfImpl) tenv.set('$self', { k: 'impl', name: p.selfImpl, key: p.selfImpl });
    else if (p.iface) tenv.set('$self', { k: 'stub', iface: p.iface, param: 'self', key: 'stub:self' });
    const scope = new Scope(this, vals.map((q) => q.name), new Map(vals.map((q) => [q.name, `v-${mangle(q.name)}`])));
    for (const q of vals) this.nameOf(`V-${mangle(q.name)}`, { var: q.name, type: q.type });
    const cx = { tenv, self: null, deps: new Set() };
    const body = this.term(p.body, scope, cx);
    const hyps = vals.map((q) => this.typeHyp(q.type, `v-${mangle(q.name)}`)).filter(Boolean);
    return { formals: vals.map((q) => `v-${mangle(q.name)}`), hyps, body, tenv, scope, cx };
  }

  /**
   * The laws of a property's interface parameters that are generic (stubs):
   * [{param, short, vars, body}], each meaning A. vars (holds body). They are
   * the hypotheses of the property's theorem (ACL2: the constraints of an
   * encapsulate).
   */
  lawsFor(p, tenv) {
    const out = [];
    for (const q of p.params) {
      const b = q.type.k === 'iface' ? tenv.get(q.name) : null;
      if (!b || b.k !== 'stub') continue;
      const I = this.prog.ifaces.get(q.type.name);
      for (const law of I.props) {
        const vals = law.params.filter((x) => x.type.k !== 'fn' && x.type.k !== 'iface');
        const vars = vals.map((x) => `l-${mangle(q.name)}-${mangle(law.short)}-${mangle(x.name)}`);
        const sc = new Scope(this, [], new Map(vals.map((x, k) => [x.name, vars[k]])));
        let body = this.term(law.body, sc, { tenv: new Map([['$self', b]]), self: null, deps: new Set() });
        const hyps = vals.map((x, k) => this.typeHyp(x.type, vars[k])).filter(Boolean);
        if (hyps.length) body = ['implies', hyps.length === 1 ? hyps[0] : ['and', ...hyps], body];
        out.push({ param: q.name, short: law.short, vars, body });
      }
    }
    return out;
  }

  /** A function parameter in a generic property is an uninterpreted function. */
  freeFn(q) {
    const key = `free:${q.name}:${showType(q.type)}`;
    if (!this.stubs.has(key)) {
      const name = `f-${mangle(q.name)}`;
      const formals = q.type.args.map((_, k) => `a${k + 1}`);
      this.session.defstub(name.toUpperCase(), formals.map((f) => f.toUpperCase()), false);
      this.nameOf(name, { param: q.name });
      this.stubs.set(key, name);
    }
    return { k: 'free', name: this.stubs.get(key), key };
  }

  /** The result for a property, proving it now if it has not been tried (citations may come before the cited proof). */
  ensure(name) {
    if (this.results?.has(name)) return this.results.get(name);
    const p = this.prog.props.get(name);
    if (!p) return null;
    const pf = this.prog.proofs.get(name);
    if (!pf) return { status: 'open' };
    return this.proveProp(p, pf);
  }

  proveProp(p, pf) {
    const name = p.name;
    if (this.results?.has(name)) return this.results.get(name);
    (this.stack ??= []);
    if (this.stack.includes(name)) {
      const cycle = [...this.stack.slice(this.stack.indexOf(name)), name];
      throw new CanonError(cycle[0], 'E013', `circular citation: ${cycle.join(' -> ')}`, [':cycle', cycle]);
    }
    this.stack.push(name);
    try {
      const r = this.proveProp1(p, pf);
      (this.results ??= new Map()).set(name, r);
      return r;
    } finally { this.stack.pop(); }
  }

  proveProp1(p, pf) {
    const name = p.name;
    let st;
    try {
      st = this.statement(p);
    } catch (e) {
      if (e instanceof Blocked) { this.propStatus.set(name, 'blocked'); return { status: e.undefinedOnly ? 'open' : 'blocked', waitsOn: e.waitsOn, code: 'E032' }; }
      throw e;
    }
    const thm = `t-${mangle(name)}`;
    const goal = st.hyps.length ? ['implies', st.hyps.length === 1 ? st.hyps[0] : ['and', ...st.hyps], st.body] : st.body;
    const steps = pf ? pf.steps : [];
    const plan = new ProofPlan(this, p, st, steps);
    let r;
    try {
      r = plan.run(thm, goal);
    } catch (e) {
      if (e instanceof Blocked) return { status: 'blocked', waitsOn: e.waitsOn };
      throw e;
    }
    this.propStatus.set(name, r.status);
    if (r.status === 'proven') {
      this.thmOf.set(name, { thm, formals: st.formals });
      this.setRule(p, thm);
    }
    return r;
  }

  /** :simp rules are enabled in their own file and where (use name) asks; others only by hints. */
  setRule(p, thm) {
    const T = thm.toUpperCase();
    if (!this.session.rules.some((r) => r.name === T)) return;
    const f = this.prog.files.get(this.file.path);
    const on = (p.simp && (p.file === this.file.path || f.uses.has(p.name) || this.prog.files.get(p.file).base));
    if (!on) this.session.disabled.add(T);
  }

  /**
   * A :simp rule that is generic over a function parameter is a rule about an
   * uninterpreted function; for each specialization of a def it mentions
   * (with that parameter as the template argument), replay it as an instance.
   */
  instantiateGenericRules(p, cited = new Set()) {
    const f = this.prog.files.get(p.file);
    const out = [];
    for (const [name] of [...this.thmOf]) {
      const R = this.prog.props.get(name);
      if (!R || name === p.name) continue;
      // (a rule the proof cites by name, or a visible :simp rule)
      const isCited = cited.has(name);
      if (!isCited && (!R.simp || !(R.file === p.file || f.uses.has(name) || this.prog.files.get(R.file).base))) continue;
      const tps = R.params.filter((q) => q.type.k === 'fn' || q.type.k === 'iface').map((q) => q.name);
      if (!tps.length) continue;
      // calls in R of defs whose template arguments are R's template parameters
      const pos = [];
      walk(R.body, (n) => {
        if (n.k !== 'call' || !n.targs.length) return;
        n.targs.forEach((t, k) => { if ((t.k === 'tparam' || t.k === 'iparam') && tps.includes(t.name)) pos.push({ def: n.name, k, param: t.name }); });
      });
      for (const info of [...this.fnDone.values()]) {
        if (!info.canon || !info.ds?.length) continue;
        const matches = pos.filter((x) => x.def === info.canon);
        if (!matches.length) continue;
        const tenv = new Map();
        for (const x of matches) tenv.set(x.param, info.ds[x.k]);
        if (tps.some((t) => !tenv.has(t)) || [...tenv.values()].some((b) => b.k === 'free' || b.k === 'stub')) continue;
        const thm = this.instanceTheorem(R, tenv);
        if (thm && isCited) out.push(thm);
      }
    }
    return out;
  }

  /**
   * Enable the :simp rules visible from the file of property p, and the
   * instances of the generic rules its proof cites (`enable`, theorem names)
   * at the specializations it calls: for this proof only.
   */
  theoryFor(p, enable = []) {
    for (const t of this.citedInsts ?? []) this.session.disabled.add(t.toUpperCase());
    this.citedInsts = [];
    const en = new Set(enable.map((t) => t.toUpperCase()));
    const cited = new Set([...this.thmOf].filter(([, i]) => en.has(i.thm.toUpperCase())).map(([n]) => n));
    if (this.prog.props.has(p.name)) this.citedInsts = this.instantiateGenericRules(p, cited);
    const f = this.prog.files.get(p.file);
    for (const [name, info] of this.thmOf) {
      const q = this.prog.props.get(name);
      if (!q) continue;
      const T = info.thm.toUpperCase();
      if (!this.session.designB && q.simp && (q.file === p.file || f.uses.has(name) || this.prog.files.get(q.file).base)) this.session.disabled.delete(T);
      else this.session.disabled.add(T);
    }
    for (const t of this.citedInsts) this.session.disabled.delete(t.toUpperCase());
  }

  /** The theorem of property q at the template bindings tenv (proving or replaying it if needed), or null. */
  instanceTheorem(q, tenv) {
    if (!q.selfImpl && this.prog.props.has(q.name) && !this.thmOf.has(q.name)) this.ensure(q.name);
    const generic = [...tenv.values()].every((b) => b.k === 'stub' || b.k === 'free');
    if ((tenv.size === 0 || generic) && this.thmOf.has(q.name)) return this.thmOf.get(q.name).thm;
    if (tenv.size === 0 && q.selfImpl) {
      // an impl obligation: prove it now (Base's are proven when first used)
      if (!this.propStatus.has(q.name)) {
        const r = this.proveSync(q, this.prog.proofs.get(q.name) ?? null, new Map());
        this.propStatus.set(q.name, r.status);
        if (r.status === 'proven') this.thmOf.set(q.name, { thm: r.thm });
      }
      return this.thmOf.get(q.name)?.thm ?? null;
    }
    if (tenv.size === 0) return null;
    const key = `${q.name}<${[...tenv].map(([k, v]) => `${k}=${v.key}`).join(';')}>`;
    if (this.instDone?.has(key)) return this.instDone.get(key);
    (this.instDone ??= new Map()).set(key, null);
    const pf = this.prog.proofs.get(q.name);
    if (!pf && !this.thmOf.has(q.name)) return null;
    const r = this.proveSync(q, pf ?? { steps: [] }, tenv, `$i${this.instDone.size}`);
    const thm = r.status === 'proven' ? r.thm : null;
    this.instDone.set(key, thm);
    return thm;
  }

  /** Prove property p (at template bindings tenv) without registering it as the property's theorem. */
  proveSync(p, pf, tenv, suffix = '') {
    const st = this.statement(p, tenv);
    const thm = `t-${mangle(p.name)}${suffix}`;
    const goal = st.hyps.length ? ['implies', st.hyps.length === 1 ? st.hyps[0] : ['and', ...st.hyps], st.body] : st.body;
    const saved = this.reports.length;
    const r = new ProofPlan(this, p, st, pf ? pf.steps : []).run(thm, goal);
    this.reports.length = saved; // a replay's reports are not the user's
    if (r.status === 'proven') this.setRule(p, thm);
    return { ...r, thm };
  }

  /** A structural induction scheme for a datatype: a function recurring on every field of the same type. */
  inductionFn(t) {
    t = prune(t);
    if (t.k !== 'con' || !this.prog.types.has(t.name) || this.prog.types.get(t.name).opaque) throw new CanonError('induct', 'E020', `cannot induct on a value of ${showType(t)}`);
    const key = t.name;
    if (this.indDone.has(key)) return this.indDone.get(key);
    const name = `i-${mangle(key)}`;
    this.indDone.set(key, name);
    const D = this.prog.types.get(t.name);
    let body = 't';
    for (let i = D.ctors.length - 1; i >= 0; i--) {
      const c = D.ctors[i];
      const recs = c.fields.map((f, k) => [f, k]).filter(([f]) => prune(f.type).k === 'con' && prune(f.type).name === t.name).map(([, k]) => [name, this.field(c.name, k, 'x')]);
      if (!recs.length) continue;
      const val = recs.length === 1 ? recs[0] : ['cons', recs[0], recs[1]];
      body = ['if', this.ctorTest(c.name, 'x'), val, body];
    }
    this.run(['defun', name, ['x'], body]);
    return name;
  }

  async verdict(cert) {
    const { mm0 } = base();
    const { file, mm0: text } = this.env.session(mm0);
    const mmb = writeMMB(file);
    const r = await checkMMB(mmb, text);
    if (cert) { writeFileSync(cert, mmb); writeFileSync(cert + '.mm0', text); }
    return { ok: r.ok, lines: r.ok ? [] : [['rejected', { str: r.output.trim().slice(0, 500) }]] };
  }
}

/** Thrown when a term needs a def that is not admitted. */
export class Blocked extends Error {
  constructor(waitsOn, undefinedOnly = false) { super('blocked'); this.waitsOn = waitsOn; this.undefinedOnly = undefinedOnly; }
}

/** Variables in a translation: Canon name -> ACL2 term. */
export class Scope {
  constructor(prover, order, map) { this.prover = prover; this.order = order; this.map = map; }
  var(n) {
    if (!this.map.has(n)) throw new Error(`unbound ${n}`);
    return this.map.get(n);
  }
  bind(n, x) { const m = new Map(this.map); m.set(n, x); const s = new Scope(this.prover, this.order, m); s.known = this.known; return s; }
  /** A scope where the value x is known to be built by constructor c (inside a match case). */
  know(x, c) { const s = new Scope(this.prover, this.order, this.map); s.known = [...(this.known ?? []), [x, c]]; return s; }
}

function mentionsBuilding(P, t) {
  t = prune(t);
  if (t.k !== 'con') return false;
  if (P.building.has(P.typeKey(t))) return true;
  return t.args.some((a) => mentionsBuilding(P, a)) || (P.prog.types.get(t.name)?.ctors ?? []).some(() => false);
}

/** A parameter's value inside a definition: Nat and Int are fixed. */
function fixed(t, v) {
  t = prune(t);
  if (t.k === 'con' && t.name === 'Nat') return ['nfix', v];
  if (t.k === 'con' && t.name === 'Int') return ['ifix', v];
  return v;
}

function freeVars(e, bound) {
  const out = [];
  const go = (n, b) => {
    switch (n.k) {
      case 'var': if (!b.has(n.name) && !out.includes(n.name)) out.push(n.name); return;
      case 'let': go(n.value, b); go(n.body, new Set([...b, n.name])); return;
      case 'match': {
        go(n.scrut, b);
        for (const cl of n.clauses) { const b2 = new Set(b); patVars(cl.pat, b2); go(cl.body, b2); }
        return;
      }
      case 'call': n.args.forEach((y) => go(y, b)); n.targs.forEach((t) => { if (t.k === 'lam') go(t.body, new Set([...b, ...t.params])); }); return;
      case 'if': go(n.c, b); go(n.a, b); go(n.b, b); return;
      case 'ctor': case 'prim': case 'tcall': case 'icall': n.args.forEach((y) => go(y, b)); return;
    }
  };
  go(e, bound);
  return out;
}
function patVars(p, b) { if (p.k === 'pvar') b.add(p.name); else if (p.k === 'pctor') p.args.forEach((q) => patVars(q, b)); }
function templateParamsUsed(e) {
  const s = new Set();
  walk(e, (n) => {
    if (n.k === 'tcall' || n.k === 'icall') s.add(n.param);
    if (n.k === 'call') n.targs.forEach((t) => { if (t.k === 'tparam' || t.k === 'iparam') s.add(t.name); });
  });
  return s;
}

import { ProofPlan } from './proof.js';
