// Proof steps (defproof) to prover hints and lemmas, and stuck reports.
//
//   (use h ...)       an instance (name args) becomes a :use hint; a bare
//                     name enables that property as a rewrite rule
//   (induct [x|call]) an :induct hint (a variable inducts on its type)
//   (cases e)         one lemma per constructor (or Bool value), then the goal
//   (case pat :if g step ...)  extra steps for one case
//   (have term step ...)       a lemma under the current case, used as a hint
//   (auto h ...)      hints, then close the goal
//   ?  todo           leave the goal open (? prints it)
// Whatever goal is left is closed by auto: simplification, no induction.

import { ProverError, mm0Name } from '../prover.js';
import { CanonError, show } from './reader.js';
import { prune, subst, meta, NAT, unify } from './types.js';
import { decodeTerm, decode, shapeNames, decodeMessage, showAcl2 } from './decode.js';
import { Tester, TESTS } from './testing.js';
import { freeTermVars } from './ask.js';
import { mangle, Blocked, Scope } from './prover.js';
import { walk } from './elaborate.js';
import { readAll } from '../sexp.js';
import { acl2Text } from './prover.js';

export class ProofPlan {
  constructor(prover, prop, st, steps) {
    this.prover = prover;
    this.prog = prover.prog;
    this.prop = prop;
    this.st = st;
    this.steps = steps;
    this.uses = new Set();
    this.lemmaCount = 0;
    this.assume = [];
    // the interface laws of the property's interface parameters: hypotheses of its theorems
    this.laws = prover.lawsFor(prop, st.tenv);
  }

  /** Canon types of the property's value parameters. */
  varTypes() {
    return new Map(this.prop.params.map((q) => [q.name, q.type]));
  }

  /** Translate a Canon term written in a proof, in the scope of the property (plus case bindings). */
  canonTerm(x, binds = new Map()) {
    const vars = this.varTypes();
    for (const [n, b] of binds) vars.set(n, b.type);
    const e = this.prog.term(x, vars, this.prop.name);
    let scope = this.st.scope;
    for (const [n, b] of binds) scope = scope.bind(n, b.acl2);
    return { core: e, acl2: this.prover.term(e, scope, this.st.cx) };
  }

  run(thm, goal) {
    const hints = { use: [], enable: [], induct: null, doNotInduct: true, caseTerms: [], assume: [] };
    try {
      const r = this.steps1(this.steps, hints, { binds: new Map(), tests: [] }, thm);
      if (r) return r;
    } catch (e) {
      if (e instanceof OpenProof) return e.result;
      throw e;
    }
    return this.prove(thm, goal, hints);
  }

  /** Process steps into hints; returns a status object when the proof is left open. */
  steps1(steps, hints, ctx, thm) {
    for (const s of steps) {
      if (s === 'todo') return { status: 'open', code: 'E033' };
      if (s === '?') {
        // the case, in the proof's own terms: what was split and how, the guards, and the goal
        const r = ['goal', this.prop.name];
        if (ctx.where?.length) r.push(':where', ctx.where);
        if (ctx.shown?.length) r.push(':hyps', ctx.shown);
        r.push(':goal', this.goalCanon());
        this.prover.reports.push(r);
        return { status: 'open', code: 'E033' };
      }
      if (!Array.isArray(s) || typeof s[0] !== 'string') throw new CanonError(this.prop.name, 'E020', `bad proof step ${show(s)}`);
      const [k, ...a] = s;
      switch (k) {
        case 'use': case 'auto':
          for (const h of a) this.hint(h, hints, ctx);
          break;
        case 'induct': {
          let rest = a;
          if (a.length && !(Array.isArray(a[0]) && a[0][0] === 'case')) { hints.inductArg = a[0]; rest = a.slice(1); }
          hints.induct = true;
          hints.doNotInduct = false;
          hints.inductCases = rest;
          this.inductTerm(hints);
          hints.ihCalls = [];
          for (const c of rest) this.caseSteps(c, hints, ctx, thm);
          this.ihScheme(hints, thm);
          break;
        }
        case 'cases': {
          const [on, ...sub] = a;
          const subj = this.subject(on, ctx);
          hints.caseTerms.push(...subj.terms);
          for (const c of sub) {
            if (!Array.isArray(c) || c[0] !== 'case') throw new CanonError(this.prop.name, 'E020', `expected (case pattern step ...), got ${show(c)}`);
            this.caseSteps(c, hints, ctx, thm, subj);
          }
          break;
        }
        case 'have': {
          const [term, ...sub] = a;
          this.have(term, sub, hints, ctx, thm);
          break;
        }
        case 'case':
          throw new CanonError(this.prop.name, 'E020', '(case ...) goes inside (induct ...) or (cases ...)');
        default:
          throw new CanonError(this.prop.name, 'E020', `unknown proof step ${k}`);
      }
    }
    return null;
  }

  goalCanon() {
    return this.prop.src[3];
  }

  /** A hint: a bare name enables a rule, (name args) is an instance. */
  hint(h, hints, ctx) {
    const P = this.prover;
    if (typeof h === 'string') {
      if (!P.thmOf.has(h)) P.ensure(h);
      const info = P.thmOf.get(h);
      // a property not proven yet: this proof waits on it
      if (!info && this.prog.props.has(h)) throw new Blocked([h]);
      if (!info) throw new CanonError(this.prop.name, 'E020', `(use ${h}): ${h} is not a property`);
      // in a replay at impls, the rule's instance at the same bindings (its
      // interface parameters of the same name and interface)
      const q = this.prog.props.get(h);
      const tq = new Map();
      for (const x of q?.params ?? []) {
        const b = x.type.k === 'iface' ? this.st.tenv.get(x.name) : null;
        const mine = this.prop.params.find((y) => y.name === x.name && y.type.k === 'iface' && y.type.name === x.type.name);
        if (b && mine && b.k === 'impl') tq.set(x.name, b);
      }
      const thm = tq.size ? P.instanceTheorem(q, tq) : info.thm;
      if (!thm) throw new Blocked([h]);
      hints.enable.push(thm);
      this.uses.add(h);
      return;
    }
    if (!Array.isArray(h) || typeof h[0] !== 'string') throw new CanonError(this.prop.name, 'E020', `bad hint ${show(h)}`);
    const [name, ...args] = h;
    if (name === 'ih') { this.ih(args, hints, ctx); return; }
    const dot = name.lastIndexOf('.');
    const ip = dot > 0 ? this.prop.params.find((q) => q.name === name.slice(0, dot) && q.type.k === 'iface') : null;
    if (ip) { this.ifaceHyp(ip, name.slice(dot + 1), args, hints, ctx); return; }
    const q = this.prog.props.get(name) ?? this.implProp(name);
    if (!q) throw new CanonError(this.prop.name, 'E020', `(use ${show(h)}): unknown property ${name}`);
    if (args.length !== q.params.length) throw new CanonError(this.prop.name, 'E020', `(use ${show(h)}): ${name} has ${q.params.length} parameters`);
    // template arguments select an instance of the property; value arguments instantiate it
    const tenv = new Map();
    const inst = [];
    q.params.forEach((p, k) => {
      if (p.type.k === 'iface') {
        const a = args[k];
        if (this.prog.impls.has(a)) tenv.set(p.name, { k: 'impl', name: a, key: a });
        else if (this.st.tenv.has(a)) tenv.set(p.name, this.st.tenv.get(a));
        else throw new CanonError(this.prop.name, 'E020', `(use ${show(h)}): ${a} is not an impl`);
      } else if (p.type.k === 'fn') {
        const a = args[k];
        if (this.st.tenv.has(a)) tenv.set(p.name, this.st.tenv.get(a));
        else if (this.prog.defs.has(a)) tenv.set(p.name, { k: 'def', name: a, key: a });
        else throw new CanonError(this.prop.name, 'E020', `(use ${show(h)}): ${a} is not a function`);
      } else inst.push([`v-${mangle(p.name)}`, this.canonTerm(args[k], ctx.binds).acl2]);
    });
    const thm = P.instanceTheorem(q, tenv);
    if (!thm) throw new Blocked([name]);
    this.uses.add(name);
    hints.use.push([':instance', thm, ...inst]);
  }

  implProp(name) {
    const dot = name.lastIndexOf('.');
    if (dot < 0) return null;
    const impl = this.prog.impls.get(name.slice(0, dot));
    if (!impl) return null;
    const I = this.prog.ifaces.get(impl.iface);
    const p = I.props.find((x) => x.short === name.slice(dot + 1));
    return p ? this.prover.implObligation(impl, p.name) : null;
  }

  /** (use (O.total x h)) in a generic proof: the interface property at those arguments is a hypothesis. */
  ifaceHyp(ip, short, args, hints, ctx) {
    const P = this.prover;
    const binding = this.st.tenv.get(ip.name);
    const I = this.prog.ifaces.get(ip.type.name);
    const p = I.props.find((x) => x.short === short);
    if (!p) throw new CanonError(this.prop.name, 'E020', `${ip.type.name} has no property ${short}`);
    if (binding.k === 'impl') {
      // a replay at an impl: the impl's obligation is a theorem
      const impl = this.prog.impls.get(binding.name);
      const q = P.implObligation(impl, p.name);
      const thm = P.instanceTheorem(q, new Map());
      if (!thm) throw new Blocked([q.name]);
      hints.use.push([':instance', thm, ...q.params.map((x, k) => [`v-${mangle(x.name)}`, this.canonTerm(args[k], ctx.binds).acl2])]);
      return;
    }
    // generic: an instance of the law, which is a hypothesis of the theorem
    const k = this.laws.findIndex((l) => l.param === ip.name && l.short === short);
    if (k < 0) throw new CanonError(this.prop.name, 'E020', `${ip.name}.${short} is not a law of ${ip.type.name}`);
    if (args.length !== p.params.length) throw new CanonError(this.prop.name, 'E020', `(use (${ip.name}.${short} ...)): ${short} has ${p.params.length} parameters`);
    hints.use.push([':law', k, ...args.map((a) => this.canonTerm(a, ctx.binds).acl2)]);
  }

  ih(args, hints, ctx) {
    // ih at smaller arguments: the prover's induction provides it (generalizing
    // other arguments); check that the induction variable's position shrinks
    if (hints.pair) throw new CanonError(this.prop.name, 'E022', `(ih ...): the def followed has an order over several arguments, so its induction hypotheses are at its own recursive calls, which auto uses by itself. Cite lemmas with (use ...) instead`);
    if (hints.inHave) throw new CanonError(this.prop.name, 'E022', `(ih ...) cannot be cited inside a have: a have is proved on its own, without the induction hypothesis. Cite (use (ih ...)) in the case's own steps instead, or state the fact as a lemma`);
    if (!hints.induct) throw new CanonError(this.prop.name, 'E022', '(ih ...) is only available inside (induct ...)');
    const vals = this.prop.params.filter((q) => q.type.k !== 'fn' && q.type.k !== 'iface');
    const v = hints.inductVar;
    if (!v) return;
    const k = vals.findIndex((q) => q.name === v);
    if (k < 0) return;
    const a = args[k];
    const sub = ctx.subterms ?? new Set();
    if (!hints.inductMeasured && !(typeof a === 'string' && sub.has(a))) throw new CanonError(this.prop.name, 'E022', `(ih ${args.map(show).join(' ')}): ${show(a)} is not a strict subterm of ${v}`);
    if (args.length !== vals.length) throw new CanonError(this.prop.name, 'E022', `(ih ...) takes ${vals.length} arguments, one per value parameter`);
    hints.ihCalls?.push({ args: args.map((x) => this.canonTerm(x, ctx.binds).acl2), tests: ctx.tests, src: args });
  }

  /**
   * When an (ih ...) changes a parameter other than the induction variable
   * (an accumulator), induct by a scheme whose recursive calls are exactly the
   * ih's in each case, so that the induction hypotheses are at those arguments.
   */
  ihScheme(hints, thm) {
    const calls = hints.ihCalls ?? [];
    const formals = this.st.formals;
    if (!calls.some((c) => c.args.some((a, k) => a !== formals[k]))) return;
    const name = `i$${thm}`;
    const byCase = new Map();
    for (const c of calls) {
      const key = JSON.stringify(c.tests, (_, v) => (typeof v === "bigint" ? `${v}n` : v));
      if (!byCase.has(key)) byCase.set(key, { tests: c.tests, recs: [] });
      byCase.get(key).recs.push([name, ...c.args]);
    }
    let body = 't';
    for (const { tests, recs } of [...byCase.values()].reverse()) {
      // (with the type hypotheses, so a measure over a Nat is known to decrease)
      const ts = hints.inductMeasure ? [...tests, ...this.st.hyps] : tests;
      const val = recs.reduceRight((acc, r) => (acc === null ? r : ['cons', r, acc]), null);
      // the tests nested, not conjoined, so that each base case of the induction
      // has one test decided, as the def's own cases do
      const rest = body;
      body = ts.reduceRight((acc, t) => ['if', t, acc, rest], val);
    }
    try {
      this.prover.run(['defun', name, formals, ...(hints.inductMeasure ? [['declare', ['xargs', ':measure', hints.inductMeasure]]] : []), body]);
    } catch (e) {
      if (!(e instanceof ProverError)) throw e;
      const at = calls.map((c) => show(['ih', ...c.src])).join(' ');
      throw new CanonError(this.prop.name, 'E022', hints.inductMeasure
        ? `${at}: the measure of the followed def is not known to be smaller there`
        : `${at}: the arguments are not known to be smaller than the case's`);
    }
    hints.inductTermAcl2 = [name, ...formals];
  }

  /** The :induct term of (induct), (induct x) or (induct (f ...)). */
  inductTerm(hints) {
    const P = this.prover;
    const a = hints.inductArg;
    if (a === undefined) {
      const body = this.prop.body.k === 'prim' && this.prop.body.op === 'implies' ? this.prop.body.args[1] : this.prop.body;
      const on = defaultInduction(this.prog, body);
      if (on) { hints.inductOn = on; hints.inductVar = on.var; }
      return;
    }
    if (typeof a === 'string') {
      const q = this.prop.params.find((p) => p.name === a);
      if (!q) throw new CanonError(this.prop.name, 'E020', `(induct ${a}): ${a} is not a parameter`);
      hints.inductTermAcl2 = [P.inductionFn(q.type), `v-${mangle(a)}`];
      hints.inductVar = a;
      hints.inductOn = { var: a, type: q.type };
      return;
    }
    const { core, acl2 } = this.canonTerm(a);
    if (core.k !== 'call') throw new CanonError(this.prop.name, 'E020', `(induct ${show(a)}): expected a call of a recursive def`);
    const d0 = this.prog.defs.get(core.name);
    if (d0 && !d0.selfCalls?.length && !d0.templates?.length) throw new CanonError(this.prop.name, 'E020', `(induct ${show(a)}): ${core.name} is not recursive, so it gives no induction; split its cases with (cases ...) instead`);
    hints.inductTermAcl2 = acl2;
    // a def admitted by a lexicographic measure: induct on its arguments packed in one
    const fi = P.fnDone.get(`${core.name}<${(core.targs ?? []).map((t) => t.key ?? '').join(';')}>`) ?? [...P.fnDone.values()].find((f) => f.name === acl2[0]);
    if (fi?.lex) {
      const args = acl2.slice(1 + (fi.caps ?? 0));
      if (!args.every((x) => typeof x === 'string' && x.startsWith('v-')) || new Set(args).size !== args.length) throw new CanonError(this.prop.name, 'E020', `(induct ${show(a)}): following a def with a lexicographic measure needs distinct variables as its arguments`);
      hints.pair = { scheme: P.pairScheme(fi), args };
    }
    // the variable the followed def matches on
    const d = this.prog.defs.get(core.name);
    const sv = scrutParam(d);
    if (sv !== null) {
      const vals = d.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
      const arg = core.args[vals.findIndex((p) => p.name === sv)];
      if (arg?.k === 'var') { hints.inductVar = arg.name; hints.inductOn = { var: arg.name, type: arg.ty, def: d }; }
    }
    // a def admitted by a measure: ih may be cited wherever the measure is smaller
    // (auto checks that), not only at subterms of the variable it matches on
    if (fi?.meas) {
      hints.inductMeasured = true;
      // the followed def's measure, at the call's arguments: the measure of an
      // induction scheme following the ih citations
      const args = acl2.slice(1);
      const at = new Map(fi.meas.formals.map((f, k) => [f, args[k]]));
      const sub = (x) => (typeof x === 'string' && at.has(x) ? at.get(x) : Array.isArray(x) ? (x[0] === 'quote' ? x : x.map(sub)) : x);
      hints.inductMeasure = sub(fi.meas.meas);
    }
  }

  /** (case pattern [:if guard] step ...) inside an induction. */
  /** The subject of (cases e): its ACL2 term, type, and the terms to split on. */
  subject(on, ctx) {
    const P = this.prover;
    let acl2, type;
    if (typeof on === 'string' && ctx.binds.has(on)) ({ acl2, type } = ctx.binds.get(on));
    else {
      const r = this.canonTerm(on, ctx.binds);
      acl2 = r.acl2; type = r.core.ty;
    }
    const t = prune(type);
    if (t.k === 'con' && t.name === 'Bool') return { acl2, type: t, terms: [acl2], src: on };
    const D = t.k === 'con' ? this.prog.types.get(t.name) : null;
    if (!D || D.opaque) throw new CanonError(this.prop.name, 'E020', `(cases ${show(on)}): only values of a datatype and Bool terms can be split`);
    return { acl2, type: t, terms: D.ctors.slice(0, -1).map((c) => P.ctorTest(c.name, acl2)), src: on };
  }

  caseSteps(c, hints, ctx, thm, subj = null) {
    if (!Array.isArray(c) || c[0] !== 'case') throw new CanonError(this.prop.name, 'E020', `expected (case pattern step ...), got ${show(c)}`);
    let [, pat, ...rest] = c;
    let guard = null;
    if (rest[0] === ':if') { guard = rest[1]; rest = rest.slice(2); }
    const on = subj ? { acl2: subj.acl2, type: subj.type } : hints.inductOn && { acl2: `v-${mangle(hints.inductOn.var)}`, type: hints.inductOn.type };
    if (!on) throw new CanonError(this.prop.name, 'E020', '(case ...) needs an induction on a variable or a call that matches on one');
    const binds = new Map(ctx.binds);
    const tests = [...ctx.tests];
    const subterms = new Set(ctx.subterms ?? []);
    const x = on.acl2;
    const tests1 = (pat === 'true' || pat === 'false') ? [pat === 'true' ? x : ['not', x]] : this.patBind(pat, x, on.type, binds, subterms);
    tests.push(...tests1);
    if (guard !== null) tests.push(this.canonTerm(guard, binds).acl2);
    const where = [...(ctx.where ?? [])], shown = [...(ctx.shown ?? [])];
    const subjSrc = subj ? subj.src : hints.inductOn.var;
    if (pat === 'true' || pat === 'false') shown.push(pat === 'true' ? subjSrc : ['not', subjSrc]);
    else if (pat !== '_') where.push([subjSrc, pat]);
    if (guard !== null) shown.push(guard);
    const ctx2 = { binds, tests, subterms, where, shown };
    const r = this.steps1(rest, hints, ctx2, thm);
    if (r) throw new OpenProof(r);
  }

  /** Bind a pattern's variables to accessors of x; returns the tests. */
  patBind(pat, x, type, binds, subterms) {
    const P = this.prover;
    const tests = [];
    const go = (p, y, t) => {
      t = prune(t);
      if (p === '_') return;
      if (typeof p === 'string' && !this.prog.ctors.has(p)) { binds.set(p, { type: t, acl2: y }); subterms.add(p); return; }
      const [cn, ...ps] = Array.isArray(p) ? p : [p];
      const c = this.prog.ctors.get(cn);
      if (!c) throw new CanonError(this.prop.name, 'E020', `unknown constructor ${cn} in a case`);
      const { result, fields } = this.prog.ctorType(c);
      unify(result, t);
      tests.push(P.ctorTest(cn, y));
      ps.forEach((q, k) => go(q, P.field(cn, k, y), fields[k]));
    };
    go(pat, x, type);
    return tests;
  }

  /** (have term step ...): a lemma under the case's tests, then a hint. */
  have(term, sub, hints, ctx, thm) {
    const P = this.prover;
    const { acl2 } = this.canonTerm(term, ctx.binds);
    const name = `${thm}$have${++this.lemmaCount}`;
    const hyps = [...ctx.tests, ...this.st.hyps];
    const goal = hyps.length ? ['implies', hyps.length === 1 ? hyps[0] : ['and', ...hyps], acl2] : acl2;
    const h2 = { use: [], enable: [...hints.enable], induct: null, doNotInduct: true, caseTerms: [], assume: [...(hints.assume ?? [])], inHave: !!hints.induct || !!hints.inHave };
    const r = this.steps1(sub, h2, ctx, name);
    if (r) throw new OpenProof(r);
    const res = this.prove(name, goal, h2, { lemma: true });
    if (res.status !== 'proven') throw new OpenProof(res);
    hints.use.push([':instance', name, ...this.st.formals.map((f) => [f, f])]);
  }

  /** Run the prover on `goal` with the hints; the result status. */
  prove(thm, goal, hints, { lemma = false } = {}) {
    const P = this.prover;
    if (hints.pair) {
      // induct on p, with the arguments as its parts, then instantiate p := (cons a b)
      const { scheme, args } = hints.pair;
      const p = `v-p$${thm}`.replace(/[^a-z0-9$-]/gi, '');
      const proj = scheme.proj.map((x) => JSON.parse(JSON.stringify(x).replace(/"p"/g, JSON.stringify(p))));
      const sub = (x) => {
        if (typeof x === 'string') { const k = args.indexOf(x); return k >= 0 ? proj[k] : x; }
        return Array.isArray(x) ? (x[0] === 'quote' ? x : x.map(sub)) : x;
      };
      const aux = `${thm}$pair`;
      // (a stuck report names the projections of p by the arguments they stand for)
      this.pairNames = args.map((a, k) => [proj[k], a]);
      // (in a hint (:instance thm (var term) ..), only the terms are the goal's)
      const subUse = (u) => (Array.isArray(u) && u[0] === ':instance' ? [u[0], u[1], ...u.slice(2).map(([v, t]) => [v, sub(t)])] : Array.isArray(u) && u[0] === ':law' ? [u[0], u[1], ...u.slice(2).map(sub)] : sub(u));
      const h1 = { ...hints, pair: null, inductTermAcl2: [scheme.name, p], use: hints.use.map(subUse), caseTerms: (hints.caseTerms ?? []).map(sub) };
      const r = this.prove(aux, sub(goal), h1, { lemma: true });
      if (r.status !== 'proven') return r;
      const h2 = { use: [[':instance', aux, [p, scheme.tup(args)]]], enable: hints.enable, induct: null, doNotInduct: true, caseTerms: [], assume: [] };
      return this.prove(thm, goal, h2, { lemma });
    }
    if (this.assume.length) goal = ['implies', this.assume.length === 1 ? this.assume[0] : ['and', ...this.assume], goal];
    const h = [];
    if (hints.induct && hints.inductTermAcl2) h.push(':induct', hints.inductTermAcl2);
    if (hints.doNotInduct) h.push(':do-not-induct', 't');
    if (hints.use.length) h.push(':use', hints.use);
    if (hints.caseTerms?.length) h.push(':cases', hints.caseTerms);
    if (hints.enable.length) h.push(':in-theory', ['enable', ...hints.enable]);
    P.theoryFor(this.prop, hints.enable);
    P.session.disabled.delete(thm.toUpperCase());
    const ev = ['defthm', thm, goal, ...(lemma ? [':rule-classes', 'nil'] : []), ...(h.length ? [':hints', [[{ str: 'Goal' }, ...h]]] : [])];
    P.session.lastFailure = null;
    P.session.trace = new Set();
    P.session.laws = this.laws.length ? this.laws.map((l) => ({ vars: l.vars.map((v) => v.toUpperCase()), body: readAll(acl2Text(l.body))[0] })) : null;
    P.session.lawKey = this.laws.length ? JSON.stringify(this.laws.map((l) => [l.vars, l.body])) : null;
    try {
      P.run(ev);
    } catch (e) {
      if (!(e instanceof ProverError)) throw e;
      return this.stuck(e, hints, lemma);
    } finally {
      // the rules used by every prover call of this proof (its have lemmas too)
      this.traced = new Set([...(this.traced ?? []), ...(P.session.trace ?? [])]);
      P.session.trace = null;
      P.session.laws = null;
      P.session.lawKey = null;
    }
    // a rule given as a hint that the proof never used
    if (!lemma) for (const t of hints.enable) {
      if (this.traced.has(t.toUpperCase())) continue;
      const name = [...P.thmOf].find(([, i]) => i.thm === t)?.[0] ?? t;
      P.warnings.push(['warning', this.prop.name, ':code', 'W001', { str: `the hint ${name} was not used` }, ':unused', name]);
    }
    return { status: 'proven', uses: [...this.uses].filter((u) => u !== this.prop.name) };
  }

  /** A stuck report for a failed proof. */
  stuck(e, hints, lemma) {
    const P = this.prover;
    const f = P.session.lastFailure;
    const msg = e.message;
    if (/rewriting ran too deep|looping|too many rewrites|budget/i.test(msg)) {
      // the rules that cycled, by their property names
      const rules = (P.session.lastLoop ?? []).map((r) => canonRule(P, r));
      this.report({ looped: rules });
      return { status: 'open', code: 'E021' };
    }
    const cp = f?.checkpoints?.[0];
    const fields = this.fieldNames(hints);
    let hyps = [], goal = null, where = [];
    if (cp) {
      try {
        const hs = cp.hyps.map((h) => readAll(h)[0]), g = readAll(cp.concl)[0];
        // the destructured variables as patterns, (t (node l v r)), with their
        // fields by name; the constructor tests and Nat facts that says are dropped
        const taken = new Set(this.prop.params.map((q) => q.name));
        const sh = shapeNames(P, [...hs, g], fields, taken, this.rootTypes());
        where = sh.where;
        hyps = hs.filter((h) => !sh.implied.has(showAcl2(h))).map((h) => decode(P, h, fields, 'bool'))
          .filter((h) => h !== 'true' && !(Array.isArray(h) && h[0] === 'not' && Array.isArray(h[1]) && h[1][0] === '<' && h[1][2] === 0n && sh.nats.has(h[1][1])));
        goal = decode(P, g, fields, 'bool');
      } catch (err) { if (process.env.CANON_DEBUG) console.error('[stuck decode]', err.stack); goal = { str: cp.concl }; }
    }
    const nats = new Set([...this.prop.params.filter((q) => prune(q.type).k === 'con' && prune(q.type).name === 'Nat').map((q) => q.name)]);
    let natsAll = nats;
    try { natsAll = new Set([...nats, ...(cp ? shapeNames(P, [...cp.hyps, cp.concl].map((h) => readAll(h)[0]), new Map(fields), new Set(), this.rootTypes()).nats : [])]); } catch { /* */ }
    hyps = hyps.map((h) => tidy(h, natsAll)).filter((h) => h !== 'true');
    if (goal && typeof goal !== 'object') goal = tidy(goal, natsAll);
    else if (Array.isArray(goal)) goal = tidy(goal, natsAll);
    // (a near-miss keeps its Nat facts: one may be the condition that failed)
    const near = (f?.unfired ?? []).map((u) => [canonRule(P, u.rule), tidy(decodeSafe(P, u.needs, fields))]);
    this.report({ where, hyps, goal, near, message: cp ? null : decodeMessage(P, msg), hints });
    return { status: 'open', code: 'E021' };
  }

  /** The property's value parameters by the ACL2 symbols they print as. */
  rootTypes() {
    const m = new Map();
    for (const q of this.prop.params) {
      if (q.type.k === 'fn' || q.type.k === 'iface') continue;
      const U = `V-${mangle(q.name)}`.toUpperCase();
      m.set(U, { var: q.name, type: q.type });
      m.set(mm0Name(U), { var: q.name, type: q.type });
    }
    return m;
  }

  fieldNames(hints) {
    const m = new Map();
    const sh = (x) => (Array.isArray(x) ? `(${x.map(sh).join(' ')})` : typeof x === 'string' && /^v-/i.test(x) ? mm0Name(x.toUpperCase()) : String(x).toUpperCase());
    for (const [pr, a] of this.pairNames ?? []) {
      const q = this.prop.params.find((y) => `v-${mangle(y.name)}` === a);
      if (q) m.set(sh(pr), q.name);
    }
    const on = hints.inductOn;
    if (!on?.def) return m;
    // name the fields of the induction variable as the followed def's first matching pattern does
    const d = on.def;
    const cl = d.body?.k === 'match' ? d.body.clauses.find((c) => c.pat.k === 'pctor' && c.pat.args.length) : null;
    if (!cl) return m;
    const x = mm0Name(`V-${mangle(on.var)}`.toUpperCase());
    const go = (p, path) => {
      if (p.k === 'pvar') m.set(path, p.name);
      if (p.k === 'pctor') p.args.forEach((q, k) => go(q, showField(this.prover, p.name, k, path)));
    };
    go(cl.pat, x);
    return m;
  }

  report({ where = [], hyps = [], goal = null, near = [], looped = null, message = null, hints = {} }) {
    const P = this.prover;
    const r = ['stuck', this.prop.name, ':code', 'E021'];
    if (looped) {
      r.push(':looped', looped);
      P.reports.push(r);
      return;
    }
    if (where.length) r.push(':where', where);
    if (hyps.length) r.push(':hyps', hyps);
    if (goal !== null) r.push(':goal', goal);
    else if (message) r.push(':message', { str: message.split('\n')[0] });
    // (a goal false: the hypotheses contradict, and their calls are what is blocked)
    const blocked = goal ? blockedCalls(this.prog, goal === 'false' ? ['and', ...hyps] : goal) : [];
    r.push(':blocked', blocked.map((b) => [b.term, ':waits-on', b.waitsOn, ':because', b.because]));
    r.push(':near-misses', near);
    // a counterexample search on the stuck goal with its hypotheses (a
    // variable taken apart is its pattern there)
    const pats = new Map(where);
    const atPat = (x) => (typeof x === 'string' && pats.has(x) ? atPat(pats.get(x)) : Array.isArray(x) ? x.map(atPat) : x);
    hyps = hyps.map(atPat);
    goal = goal === null ? null : atPat(goal);
    let cex = ['none', ':tested', BigInt(TESTS)];
    if (goal) {
      try {
        const term = hyps.length ? ['implies', hyps.length === 1 ? hyps[0] : ['and', ...hyps], goal] : goal;
        const vars = freeTermVars(this.prog, term);
        for (const q of this.prop.params) if (vars.has(q.name)) vars.set(q.name, q.type);
        const body = this.prog.term(term, vars, this.prop.name);
        const params = [...vars].map(([name, type]) => ({ name, type }));
        const t = new Tester(this.prog).test(params, body);
        if (!t.ok) cex = t.counterexample;
        else cex = ['none', ':tested', BigInt(t.tested)];
      } catch (e) { if (process.env.CANON_DEBUG) process.stderr.write(`[cex] ${e.stack}\n`); /* the goal is not a Canon term we can test */ }
    }
    r.push(':counterexample', cex);
    r.push(':suggest', this.suggest(goal, hyps, blocked, near, { where, hints }));
    P.reports.push(r);
  }

  suggest(goal, hyps, blocked, near, { where = [], hints = {} } = {}) {
    const out = [];
    // a value already split (a case's variable) is not split again
    const seen = new Set(where.map(([v]) => v));
    for (const b of blocked) {
      if (b.because[0] === 'variable' && !seen.has(b.because[1])) { seen.add(b.because[1]); out.push(['cases', b.because[1]]); }
    }
    // a near-miss condition: a Bool call in it that no hypothesis decides is a
    // split to try, (cases (in x t)); the condition itself is a fact to prove
    const known = new Set(hyps.flatMap((h) => [show(h), Array.isArray(h) && h[0] === 'not' ? show(h[1]) : null]).filter(Boolean));
    for (const [, cond] of near) {
      if (cond === 'true') continue;
      const parts = Array.isArray(cond) && cond[0] === 'and' ? cond.slice(1) : [cond];
      for (const q of parts) {
        const d = Array.isArray(q) && this.prog.defs.get(q[0]);
        const ret = d && prune(d.ret);
        if (ret?.k === 'con' && ret.name === 'Bool' && !known.has(show(q)) && !out.some((x) => show(x) === show(['cases', q]))) out.push(['cases', q]);
      }
      out.push(cond);
    }
    // a call of a def that does not match on its argument, blocked on a
    // non-variable argument: the equation for one step of it, if testing agrees
    for (const b of blocked) for (const l of this.unfoldLemmas(b.waitsOn)) if (!out.some((x) => show(x) === show(l))) out.push(l);
    // a near-miss condition that a hypothesis states about a different term:
    // the equation between the two terms, as a lemma
    for (const [, cond] of near) for (const b of this.bridgeLemmas(cond, hyps)) {
      if (!out.some((x) => show(x) === show(b))) out.push(b);
    }
    // a fact that would close the goal: an argument of a comparison or test that a hypothesis implies (ordering facts)
    if (goal) {
      for (const f of this.orderFacts(goal, hyps)) out.push(f);
      const lemma = this.candidateLemma(goal, hyps, blocked, hints.induct);
      if (lemma) out.push(['lemma', lemma, ':tested', BigInt(TESTS)]);
    }
    return out;
  }

  /**
   * (lemma (= a b) :tested ..) when the condition c and a hypothesis h have the
   * same form and differ in one place, with a in h and b in c: proving it
   * turns h into c. E.g. h = (< i (ln (app xs nil))), c = (< i (ln xs)).
   */
  bridgeLemmas(c, hyps) {
    const out = [];
    const diff = (x, y) => {
      if (show(x) === show(y)) return [];
      if (!Array.isArray(x) || !Array.isArray(y) || x.length !== y.length || x[0] !== y[0]) return [[x, y]];
      return x.slice(1).flatMap((a, k) => diff(a, y[k + 1]));
    };
    for (const h of hyps) {
      if (!Array.isArray(h) || !Array.isArray(c) || h[0] !== c[0]) continue;
      const d = diff(h, c);
      if (d.length !== 1) continue;
      const [a, b] = d[0];
      if (!Array.isArray(a) && !Array.isArray(b)) continue;
      const cand = this.testedCandidate(['=', a, b]);
      if (cand) out.push(['lemma', cand, ':tested', BigInt(TESTS)]);
    }
    return out;
  }

  /** (O.le h x) when (not (O.le x h)) is a hypothesis: by totality. */
  orderFacts(goal, hyps) {
    const out = [];
    for (const h of hyps) {
      if (Array.isArray(h) && h[0] === 'not' && Array.isArray(h[1]) && /\.le$/.test(h[1][0]) && h[1].length === 3) out.push([h[1][0], h[1][2], h[1][1]]);
    }
    return out;
  }

  /** Generalize the blocked non-variable arguments of the goal, and keep the result if testing does not refute it. */
  candidateLemma(goal, hyps, blocked, inducting) {
    // (an induction hypothesis's form only when the proof inducts)
    return (inducting ? this.ihLemma(goal) : null) ?? this.blockedLemma(goal, hyps, blocked);
  }

  /**
   * For a call (f a ..) of a def whose body is an if: each branch with the
   * parameters replaced by the arguments, as (lemma (= (f a ..) branch)) when
   * testing does not refute it. (+ 1 n) - 1 is folded to n.
   */
  unfoldLemmas(call) {
    if (!Array.isArray(call)) return [];
    const d = this.prog.defs.get(call[0]);
    const src = d?.srcBody;
    if (!d || !Array.isArray(src) || src[0] !== 'if' || d.params.some((p) => p.type.k === 'fn' || p.type.k === 'iface')) return [];
    if (call.slice(1).every((a) => typeof a === 'string')) return [];
    const m = new Map(d.params.map((p, k) => [p.name, call[k + 1]]));
    const sub = (x) => (typeof x === 'string' && m.has(x) ? m.get(x) : Array.isArray(x) ? x.map(sub) : x && typeof x === 'object' && 'num' in x ? x.num : x);
    const out = [];
    for (const br of [src[2], src[3]]) {
      const rhs = foldArith(sub(br));
      const cand = this.testedCandidate(['=', call, rhs]);
      if (cand) out.push(['lemma', cand, ':tested', BigInt(TESTS)]);
    }
    return out;
  }

  /** A candidate passes 2000 tests: the candidate, else null. One whose conclusion is trivially true says nothing. */
  testedCandidate(cand) {
    let concl = cand;
    while (Array.isArray(concl) && concl[0] === 'implies') concl = concl[2];
    if (concl === 'true' || (Array.isArray(concl) && concl[0] === '=' && show(concl[1]) === show(concl[2]))) return null;
    try {
      const vars = freeTermVars(this.prog, cand);
      for (const q of this.prop.params) if (vars.has(q.name)) vars.set(q.name, q.type);
      const body = this.prog.term(cand, vars, this.prop.name);
      const params = [...vars].map(([name, type]) => ({ name, type }));
      return new Tester(this.prog).test(params, body).ok ? cand : null;
    } catch { return null; }
  }

  /**
   * The induction hypothesis's call, generalized: when the goal contains a call
   * c that the property at a smaller argument w also contains (as (isort O t)
   * in (sorted O (insert O h (isort O t)))), the lemma (implies P' goal') with c
   * replaced by a fresh variable in the property P[v := w] and the goal.
   */
  ihLemma(goal) {
    const body = this.prop.src[3];
    const vals = this.prop.params.filter((q) => q.type.k !== 'fn' && q.type.k !== 'iface').map((q) => q.name);
    const atoms = new Set();
    const subs = [];
    const scan = (x) => { if (Array.isArray(x)) { subs.push(x); x.slice(1).forEach(scan); } else if (typeof x === 'string') atoms.add(x); };
    scan(goal);
    const inGoal = new Set(subs.map(show));
    let fresh = 'ys';
    while (atoms.has(fresh) || vals.includes(fresh)) fresh += '1';
    const sub = (x, a, b) => (x === a ? b : Array.isArray(x) ? x.map((y) => sub(y, a, b)) : x);
    const rep = (x, c) => (show(x) === show(c) ? fresh : Array.isArray(x) ? x.map((y) => rep(y, c)) : x);
    for (const v of vals) for (const w of atoms) {
      if (vals.includes(w) || this.prog.ctors.has(w) || this.prog.defs.has(w)) continue;
      const P = sub(body, v, w);
      const calls = [];
      const walkP = (x) => { if (Array.isArray(x)) { if (x !== P && inGoal.has(show(x)) && x.some((y) => y === w)) calls.push(x); x.slice(1).forEach(walkP); } };
      walkP(P);
      for (const c of calls) {
        const cand = ['implies', rep(P, c), rep(goal, c)];
        if (show(cand[1]) === show(cand[2])) continue;
        if (this.testedCandidate(cand)) return cand;
      }
    }
    return null;
  }

  blockedLemma(goal, hyps, blocked) {
    const gens = blocked.filter((b) => Array.isArray(b.waitsOn) && b.because[0] !== 'variable').map((b) => b.waitsOn);
    const terms = gens.length ? gens : blocked.map((b) => b.waitsOn).filter((w) => Array.isArray(w));
    if (!terms.length) return null;
    const t = terms[0];
    const fresh = 'xs';
    const rep = (x) => (show(x) === show(t) ? fresh : Array.isArray(x) ? x.map(rep) : x);
    const g = rep(goal);
    const hs = hyps.map(rep).filter((h) => show(h).includes(fresh) && !show(h).includes(show(t)));
    const cand = hs.length ? ['implies', hs.length === 1 ? hs[0] : ['and', ...hs], g] : g;
    return this.testedCandidate(cand);
  }
}

export class OpenProof extends Error {
  constructor(result, k) { super('open'); this.result = result; this.k = k; }
}

/** (- (+ k a) j) with constants k >= j folded to (+ (k-j) a); nested + flattened. */
function foldArith(x) {
  if (!Array.isArray(x)) return x;
  x = x.map(foldArith);
  if (x[0] === '-' && x.length === 3 && typeof x[2] === 'bigint' && Array.isArray(x[1]) && x[1][0] === '+') {
    const k = x[1].find((y) => typeof y === 'bigint');
    if (k !== undefined && k >= x[2]) {
      const rest = x[1].slice(1).filter((y) => y !== k);
      const r = k - x[2];
      return r === 0n ? (rest.length === 1 ? rest[0] : ['+', ...rest]) : ['+', r, ...rest];
    }
  }
  return x;
}

/**
 * A decoded term without the noise of the encoding: true dropped from (and ..),
 * (and) flattened, and (not (< x 0)) dropped for x a Nat.
 */
export function tidy(x, nats = new Set()) {
  if (!Array.isArray(x)) return x;
  if (x[0] === 'not' && Array.isArray(x[1]) && x[1][0] === '<' && x[1][2] === 0n && nats.has(x[1][1])) return 'true';
  const y = x.map((a, i) => (i ? tidy(a, nats) : a));
  if (y[0] === 'and') {
    const items = y.slice(1).flatMap((a) => (Array.isArray(a) && a[0] === 'and' ? a.slice(1) : [a])).filter((a) => a !== 'true');
    if (items.includes('false')) return 'false';
    return items.length === 0 ? 'true' : items.length === 1 ? items[0] : ['and', ...items];
  }
  if (y[0] === 'or') {
    const items = y.slice(1).filter((a) => a !== 'false');
    if (items.includes('true')) return 'true';
    return items.length === 0 ? 'false' : items.length === 1 ? items[0] : ['or', ...items];
  }
  if (y[0] === 'implies' && y[1] === 'true') return y[2];
  // (= false p) and (= p false) for a test p: (not p)
  if (y[0] === '=' && (y[1] === 'false' || y[2] === 'false')) return ['not', y[1] === 'false' ? y[2] : y[1]];
  return y;
}

function decodeSafe(P, text, fields) { try { return decodeTerm(P, text, fields); } catch { return { str: text }; } }
function canonRule(P, rule) {
  for (const [name, info] of P.thmOf) if (info.thm.toUpperCase() === rule.toUpperCase()) return name;
  return rule;
}
function showField(P, cname, k, path) {
  const f = P.field(cname, k, path);
  const sh = (x) => (Array.isArray(x) ? `(${x.map(sh).join(' ')})` : String(x).toUpperCase());
  return sh(f);
}

/** For (induct) with no argument: the first call in the conclusion of a recursive def matching on a variable. */
function defaultInduction(prog, body) {
  let found = null;
  walk(body, (n) => {
    if (found || n.k !== 'call') return;
    const d = prog.defs.get(n.name);
    if (!d?.selfCalls?.length) return;
    const sv = scrutParam(d);
    if (sv === null) return;
    const vals = d.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
    const arg = n.args[vals.findIndex((p) => p.name === sv)];
    if (arg?.k === 'var') found = { var: arg.name, type: arg.ty, def: d };
  });
  return found;
}

function sameCase(pat, want, prog) {
  const head = (p) => (Array.isArray(p) ? p[0] : p);
  return head(pat) === head(want);
}

/** The variable a def matches on at its top. */
export function scrutParam(d) {
  let b = d?.body;
  while (b && b.k === 'let') b = b.body;
  if (b?.k === 'match' && b.scrut.k === 'var') return b.scrut.name;
  if (b?.k === 'if') {
    // (if (... x ...) ...): the first parameter compared or matched
    return null;
  }
  return null;
}

/**
 * Calls in `goal` (Canon syntax) of recursive defs that cannot open: each
 * with the subterm its match waits on and why.
 */
export function blockedCalls(prog, goal) {
  const out = [];
  const seen = new Set();
  const visit = (x) => {
    if (!Array.isArray(x)) return;
    x.slice(1).forEach(visit);
    const d = prog.defs.get(x[0]);
    if (!d || !d.selfCalls?.length) return;
    const why = waitOn(prog, x);
    if (why && !seen.has(show(x))) { seen.add(show(x)); out.push({ term: x, ...why }); }
  };
  visit(goal);
  // innermost first in the source order: report outer calls (the goal's), as the guide's example does
  out.sort((a, b) => show(b.term).length - show(a.term).length);
  return out.filter((b, i) => !out.slice(0, i).some((o) => show(o.waitsOn) === show(b.term) && show(o.because) === show(b.because)));
}

function waitOn(prog, call) {
  const d = prog.defs.get(call[0]);
  const sv = scrutParam(d);
  if (sv === null) return null;
  const k = d.params.findIndex((p) => p.name === sv);
  const arg = call[k + 1];
  // the deepest constructor the patterns inspect
  const depth = patDepth(d.body);
  let y = arg;
  for (let i = 0; i < depth; i++) {
    if (Array.isArray(y) && prog.ctors.has(y[0])) { y = y[y.length - 1]; continue; }
    if (y === 'nil' || (typeof y === 'string' && prog.ctors.has(y))) return null;
    break;
  }
  if (typeof y === 'string' && !prog.ctors.has(y)) return { waitsOn: y, because: ['variable', y] };
  if (Array.isArray(y) && prog.defs.has(y[0])) {
    const inner = waitOn(prog, y);
    return { waitsOn: y, because: inner ? inner.because : ['call', y[0]] };
  }
  return null;
}

function patDepth(b) {
  if (b?.k !== 'match') return 1;
  let m = 1;
  const go = (p, d) => { if (p.k === 'pctor') { m = Math.max(m, d); p.args.forEach((q) => go(q, d + 1)); } };
  b.clauses.forEach((c) => go(c.pat, 1));
  return m;
}
