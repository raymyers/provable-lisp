// Elaboration: Canon source forms to a checked program.
//
// A Program holds the datatypes, definitions, interfaces, impls, properties
// and proofs of a file and everything it imports, with every expression
// type-checked and turned into a core node (see `ex` below). Static errors
// are CanonErrors with the name of the definition at fault.

import { readFileSync, existsSync } from 'node:fs';
import { dirname, join, resolve, basename } from 'node:path';
import { fileURLToPath } from 'node:url';
import { read, show, CanonError } from './reader.js';
import {
  con, NAT, INT, BOOL, UNIT, STRING, listOf, maybeOf, ioOf, meta, prune, zonk, showType, unify, expectType,
  subst, typeVars, instantiate, parseType, isTypeVarName,
} from './types.js';

const here = dirname(fileURLToPath(import.meta.url));
export const BASE_PATH = join(here, 'base.canon');

const SPECIAL = new Set(['if', 'let', 'match', 'list', 'and', 'or', 'not', 'implies', '=', '+', '-', '*', '/', '%',
  '<', '<=', '>', '>=', '??', 'size', 'print', 'fn', 'do']);
const ARITH = new Set(['+', '-', '*', '/', '%']);
const COMPARE = new Set(['<', '<=', '>', '>=']);

const kw = (list, start) => {
  // trailing keyword options such as :simp, or :measure m before a body
  const m = new Map();
  for (let i = start; i < list.length; i++) if (typeof list[i] === 'string' && list[i].startsWith(':')) m.set(list[i], i);
  return m;
};

export class Program {
  constructor() {
    this.types = new Map();     // name -> {name, params, ctors: [{name, fields: [{name, type}]}], builtin}
    this.ctors = new Map();     // ctor name -> {type, index, fields}
    this.defs = new Map();      // name -> def (see defun)
    this.ifaces = new Map();    // name -> {name, tparams, methods: Map name -> {params, ret}, props: [prop]}
    this.impls = new Map();     // name -> {name, iface, targs, methods: Map name -> def}
    this.props = new Map();     // name -> prop
    this.proofs = new Map();    // name -> {name, steps, file}
    this.items = [];            // gate items in source order: {kind: 'prop'|'measure'|'impl', name, ...}
    this.files = new Map();     // path -> {path, uses: Set, simp: Set, imports: [path]}
    this.loading = new Set();
    this.allNames = new Set();  // every name defined anywhere in the files being loaded, for "defined later"
    this.builtinTypes();
  }

  builtinTypes() {
    const add = (name, params, ctors, opaque = false) => {
      const T = { name, params, ctors: [], builtin: true, opaque };
      this.types.set(name, T);
      ctors.forEach(([cn, fields], index) => {
        const c = { name: cn, type: name, index, fields: fields.map(([fname, ft]) => ({ name: fname, type: ft })) };
        T.ctors.push(c);
        this.ctors.set(cn, c);
      });
      return T;
    };
    const A = { k: 'tv', name: 'A' };
    for (const n of ['Nat', 'Int', 'Bool', 'String']) add(n, [], [], true);
    add('IO', ['A'], [], true);
    add('Unit', [], [['unit', []]]);
    add('List', ['A'], [['nil', []], ['cons', [['head', A], ['tail', listOf(A)]]]]);
    add('Maybe', ['A'], [['none', []], ['some', [['value', A]]]]);
  }

  // ---------------------------------------------------------------------
  // files

  loadBase() {
    this.loadFile(BASE_PATH, { base: true });
  }

  loadFile(path, { base = false } = {}) {
    path = resolve(path);
    if (this.files.has(path)) return this.files.get(path);
    if (this.loading.has(path)) throw new CanonError(basename(path), 'E015', `import cycle through ${basename(path)}`);
    if (!existsSync(path)) throw new CanonError(basename(path), 'E002', `no file ${path}`);
    this.loading.add(path);
    const forms = read(readFileSync(path, 'utf8'), basename(path));
    const file = { path, name: basename(path), base, uses: new Set(), imports: [], forms };
    for (const f of forms) if (Array.isArray(f) && typeof f[1] === 'string') this.allNames.add(f[1]);
    for (const f of forms) {
      if (Array.isArray(f) && f[0] === 'import') {
        if (!f[1] || typeof f[1] !== 'object' || !('str' in f[1])) throw new CanonError(file.name, 'E001', 'import takes a file name in quotes');
        file.imports.push(this.loadFile(join(dirname(path), f[1].str)).path);
      }
    }
    this.files.set(path, file);
    this.loading.delete(path);
    for (const f of forms) this.topForm(f, file);
    return file;
  }

  topForm(f, file) {
    if (!Array.isArray(f) || typeof f[0] !== 'string') throw new CanonError(file.name, 'E001', `expected a top-level form, got ${show(f)}`);
    switch (f[0]) {
      case 'import': return;
      case 'use': for (const n of f.slice(1)) file.uses.add(n); return;
      case 'deftype': return this.deftype(f, file);
      case 'defun': return this.defun(f, file);
      case 'declare': return this.declare(f, file);
      case 'defprop': return this.defprop(f, file);
      case 'defproof': return this.defproof(f, file);
      case 'definterface': return this.definterface(f, file);
      case 'defimpl': return this.defimpl(f, file);
      case 'defaxiom': case 'axiom': case 'defthm':
        throw new CanonError(f[1] ?? f[0], 'E014', `${f[0]}: there are no axioms outside Base; state a defprop and prove it`);
      default:
        throw new CanonError(typeof f[1] === 'string' ? f[1] : file.name, 'E001', `unknown top-level form ${f[0]}`);
    }
  }

  checkFresh(name, where) {
    if (typeof name !== 'string') throw new CanonError(where, 'E001', `expected a name, got ${show(name)}`);
    if (this.defs.has(name) && !this.defs.get(name).declaredOnly) throw new CanonError(name, 'E011', `${name} is already defined`);
    if (this.ctors.has(name) || this.types.has(name) || this.props.has(name) || this.ifaces.has(name) || this.impls.has(name))
      throw new CanonError(name, 'E011', `${name} is already defined`);
  }

  ptype(x, where) { return parseType(x, this.types, this.ifaces, where); }

  // ---------------------------------------------------------------------
  // deftype

  deftype(f, file) {
    const head = f[1];
    const [name, ...params] = Array.isArray(head) ? head : [head];
    if (this.types.has(name)) throw new CanonError(name, 'E011', `type ${name} is already defined${this.types.get(name).file !== file.path ? ' (a file may not redefine a type it imports)' : ''}`);
    this.checkFresh(name, name);
    for (const p of params) if (!isTypeVarName(p)) throw new CanonError(name, 'E003', `type parameter ${p} must be a single capital letter`);
    if (f.length < 3) throw new CanonError(name, 'E001', `deftype ${name} has no constructors`);
    const T = { name, params, ctors: [], file: file.path };
    this.types.set(name, T);
    try {
      f.slice(2).forEach((c, index) => {
        const [cn, ...fields] = Array.isArray(c) ? c : [c];
        this.checkFresh(cn, name);
        const ctor = {
          name: cn, type: name, index,
          fields: fields.map((fl) => {
            if (!Array.isArray(fl) || fl.length !== 2) throw new CanonError(name, 'E001', `constructor ${cn}: a field is (name Type), got ${show(fl)}`);
            const ft = this.ptype(fl[1], name);
            for (const v of typeVars(ft)) if (!params.includes(v)) throw new CanonError(name, 'E003', `type variable ${v} is not a parameter of ${name}`);
            return { name: fl[0], type: ft };
          }),
        };
        T.ctors.push(ctor);
      });
    } catch (e) { this.types.delete(name); throw e; }
    // every type must be inhabited: some constructor buildable from inhabited field types
    const inhabited = (t, seen) => {
      t = prune(t);
      if (t.k !== 'con') return true;
      const D = this.types.get(t.name);
      if (D.opaque) return true;
      if (seen.has(t.name)) return false;
      return D.ctors.some((c) => c.fields.every((fl) => inhabited(fl.type, new Set([...seen, t.name]))));
    };
    if (!inhabited(con(name, params.map((p) => ({ k: 'tv', name: p }))), new Set())) {
      this.types.delete(name);
      throw new CanonError(name, 'E005', `type ${name} is empty: every constructor needs a value of ${name} to build`);
    }
    for (const c of T.ctors) this.ctors.set(c.name, c);
    this.items.push({ kind: 'type', name, file: file.path });
  }

  ctorType(c) {
    const T = this.types.get(c.type);
    const m = instantiate(T.params);
    return { result: con(T.name, T.params.map((p) => m.get(p))), fields: c.fields.map((fl) => subst(fl.type, m)) };
  }

  // ---------------------------------------------------------------------
  // signatures and defun

  params(list, where, { allowTemplates = true } = {}) {
    if (!Array.isArray(list)) throw new CanonError(where, 'E001', `expected a parameter list, got ${show(list)}`);
    return list.map((p) => {
      if (typeof p === 'string') throw new CanonError(where, 'E007', `parameter ${p} needs a type: write (${p} Type)`);
      if (!Array.isArray(p) || p.length !== 2 || typeof p[0] !== 'string') throw new CanonError(where, 'E001', `a parameter is (name Type), got ${show(p)}`);
      const type = this.ptype(p[1], where);
      if (!allowTemplates && (type.k === 'fn' || type.k === 'iface')) throw new CanonError(where, 'E003', `${p[0]}: function and interface parameters are not allowed here`);
      return { name: p[0], type };
    });
  }

  signature(name, f, start) {
    // (name params Ret [:measure m] body)
    const params = this.params(f[start], name);
    if (f.length <= start + 1) throw new CanonError(name, 'E001', `${name}: missing return type`);
    const ret = this.ptype(f[start + 1], name);
    const tvs = new Set();
    for (const p of params) typeVars(p.type, tvs);
    typeVars(ret, tvs);
    return { params, ret, tvs };
  }

  declare(f, file) {
    const name = f[1];
    this.checkFresh(name, name);
    const sig = this.signature(name, f, 2);
    this.defs.set(name, { name, ...sig, body: null, measure: null, declaredOnly: true, file: file.path, io: isIO(sig.ret) });
  }

  defun(f, file) {
    const name = f[1];
    this.checkFresh(name, name);
    const sig = this.signature(name, f, 2);
    let i = 4, measureS = null;
    if (f[i] === ':measure') { measureS = f[i + 1]; i += 2; }
    if (f.length !== i + 1) throw new CanonError(name, 'E001', `defun ${name}: expected (defun ${name} (params) Ret [:measure m] body)`);
    const prev = this.defs.get(name);
    if (prev?.declaredOnly) {
      const same = prev.params.length === sig.params.length &&
        prev.params.every((p, k) => p.name === sig.params[k].name && showType(p.type) === showType(sig.params[k].type)) &&
        showType(prev.ret) === showType(sig.ret);
      if (!same) throw new CanonError(name, 'E010', `${name} must have the declared signature ${sigString(prev)}, not ${sigString(sig)}`);
    }
    const def = { name, ...sig, body: null, measure: null, file: file.path, io: isIO(sig.ret), selfCalls: [], declaredFile: prev?.file, srcBody: f[i] };
    this.elabDef(def, f[i], measureS);
    this.defs.set(name, def);
    if (!def.io && def.selfCalls.length && !file.base) {
      def.selfCalls.forEach((_, k) => this.items.push({ kind: 'measure', name: `${name}.measure.${k + 1}`, def: name, call: k, file: file.path }));
    }
  }

  elabDef(def, bodyS, measureS, extra = {}) {
    const scope = new Map();
    for (const p of def.params) {
      if (scope.has(p.name)) throw new CanonError(def.name, 'E011', `parameter ${p.name} appears twice`);
      scope.set(p.name, { type: p.type, kind: p.type.k === 'fn' ? 'fn' : p.type.k === 'iface' ? 'iface' : 'val' });
    }
    def.templates = def.params.filter((p) => p.type.k === 'fn' || p.type.k === 'iface').map((p) => p.name);
    const cx = { where: def.name, self: def, io: def.io, ...extra };
    this.defs.set(def.name, { ...def, pending: true }); // visible for recursion while its body is checked
    try {
      const body = this.ex(bodyS, scope, cx);
      expectType(def.name, body.ty, def.ret, `the body of ${def.name}`);
      def.body = body;
      if (measureS !== null) {
        const m = this.ex(measureS, scope, { ...cx, io: false });
        expectType(def.name, m.ty, NAT, 'a :measure');
        def.measure = m;
      }
      finish(def.body);
      if (def.measure) finish(def.measure);
      this.checkMatches(def.body, def.name);
    } catch (e) {
      this.defs.delete(def.name);
      throw e;
    }
  }

  // ---------------------------------------------------------------------
  // properties and proofs

  defprop(f, file, iface = null) {
    const name = iface ? `${iface.name}.${f[1]}` : f[1];
    if (!iface) this.checkFresh(name, name);
    const params = this.params(f[2], name);
    let body = f[3];
    const opts = f.slice(4);
    for (const o of opts) if (o !== ':simp') throw new CanonError(name, 'E001', `defprop ${name}: unknown option ${show(o)}`);
    if (body === undefined) throw new CanonError(name, 'E001', `defprop ${name} has no body`);
    const scope = new Map();
    for (const p of params) scope.set(p.name, { type: p.type, kind: p.type.k === 'fn' ? 'fn' : p.type.k === 'iface' ? 'iface' : 'val' });
    const cx = { where: name, self: null, io: false, iface, inProp: true };
    const core = this.ex(body, scope, cx);
    expectType(name, core.ty, BOOL, `property ${name}`);
    finish(core);
    this.checkMatches(core, name);
    const tvs = new Set();
    for (const p of params) typeVars(p.type, tvs);
    const prop = { name, short: f[1], params, body: core, simp: opts.includes(':simp'), file: file.path, tvs, iface: iface?.name ?? null, src: f };
    if (iface) return prop;
    this.props.set(name, prop);
    if (!file.base) this.items.push({ kind: 'prop', name, file: file.path });
    return prop;
  }

  defproof(f, file) {
    const name = f[1];
    if (this.proofs.has(name)) throw new CanonError(name, 'E011', `${name} already has a proof`);
    this.proofs.set(name, { name, steps: f.slice(2), file: file.path, src: f });
  }

  // ---------------------------------------------------------------------
  // interfaces

  definterface(f, file) {
    const [name, ...tparams] = Array.isArray(f[1]) ? f[1] : [f[1]];
    this.checkFresh(name, name);
    const iface = { name, tparams, methods: new Map(), props: [], file: file.path };
    this.ifaces.set(name, iface);
    try {
      for (const m of f.slice(2)) {
        if (Array.isArray(m) && m[0] === 'defprop') { iface.props.push(this.defprop(m, file, iface)); continue; }
        if (!Array.isArray(m) || typeof m[0] !== 'string') throw new CanonError(name, 'E001', `definterface ${name}: expected a method (name (params) Ret) or a defprop`);
        const params = this.params(m[1], `${name}.${m[0]}`, { allowTemplates: false });
        const ret = this.ptype(m[2], `${name}.${m[0]}`);
        iface.methods.set(m[0], { name: m[0], params, ret });
      }
    } catch (e) { this.ifaces.delete(name); throw e; }
    this.items.push({ kind: 'iface', name, file: file.path });
  }

  defimpl(f, file) {
    const name = f[1];
    this.checkFresh(name, name);
    const [iname, ...targsS] = Array.isArray(f[2]) ? f[2] : [f[2]];
    const iface = this.ifaces.get(iname);
    if (!iface) throw new CanonError(name, 'E002', `unknown interface ${iname}`);
    const targs = targsS.map((t) => this.ptype(t, name));
    const tmap = new Map(iface.tparams.map((p, k) => [p, targs[k]]));
    const impl = { name, iface: iname, targs, methods: new Map(), file: file.path };
    for (const m of f.slice(3)) {
      const mname = m[0];
      const sigI = iface.methods.get(mname);
      if (!sigI) throw new CanonError(name, 'E002', `${iname} has no method ${mname}`);
      const dname = `${name}.${mname}`;
      const sig = this.signature(dname, m, 1);
      const want = { params: sigI.params.map((p) => ({ ...p, type: subst(p.type, tmap) })), ret: subst(sigI.ret, tmap) };
      if (sig.params.length !== want.params.length || sig.params.some((p, k) => showType(p.type) !== showType(want.params[k].type)) || showType(sig.ret) !== showType(want.ret))
        throw new CanonError(dname, 'E010', `${dname} must have the signature ${sigString(want)}`);
      const def = { name: dname, ...sig, body: null, measure: null, file: file.path, io: false, selfCalls: [], implOf: name };
      this.elabDef(def, m[3], null);
      this.defs.set(dname, def);
      impl.methods.set(mname, def);
    }
    for (const mname of iface.methods.keys()) if (!impl.methods.has(mname)) throw new CanonError(name, 'E002', `${name} does not define ${iname}.${mname}`);
    this.impls.set(name, impl);
    if (!file.base) for (const p of iface.props) this.items.push({ kind: 'impl', name: `${name}.${p.short}`, impl: name, prop: p.name, file: file.path });
  }

  // ---------------------------------------------------------------------
  // expressions
  //
  // Core nodes, each with .ty:
  //   {k:'var', name}  {k:'num', value}  {k:'bool', value}  {k:'str', value}
  //   {k:'ctor', name, args}  {k:'call', name, targs: [targ], args}
  //   {k:'tcall', param, args}           call of a function parameter
  //   {k:'icall', param, method, args}   call of an interface parameter's method
  //   {k:'prim', op, args}               + - * / % < <= > >= = and or not implies ?? size print
  //   {k:'if', c, a, b}  {k:'let', name, value, body}  {k:'match', scrut, clauses: [{pat, body}]}
  // A targ (template argument) is {k:'def', name} | {k:'lam', params, body} |
  //   {k:'tparam', name} | {k:'impl', name} | {k:'iparam', name}.
  // Patterns: {k:'wild'} | {k:'pvar', name} | {k:'pctor', name, args}.

  ex(x, scope, cx) {
    const where = cx.where;
    if (typeof x === 'bigint') return { k: 'num', value: x, ty: x < 0n ? INT : meta(true) }; // from decoded prover terms
    if (typeof x === 'object' && !Array.isArray(x)) {
      if ('num' in x) return { k: 'num', value: x.num, ty: x.num < 0n ? INT : meta(true) };
      if ('str' in x) return { k: 'str', value: x.str, ty: STRING };
    }
    if (typeof x === 'string') return this.symbol(x, scope, cx);
    if (!Array.isArray(x) || !x.length) throw new CanonError(where, 'E001', `unexpected ${show(x)}`);
    const [h, ...a] = x;
    if (typeof h !== 'string') throw new CanonError(where, 'E001', `cannot call ${show(h)}`);
    const sub = (y) => this.ex(y, scope, cx);
    const arity = (n) => { if (a.length !== n) throw new CanonError(where, 'E001', `${h} takes ${n} argument${n === 1 ? '' : 's'}: ${show(x)}`); };
    if (!scope.has(h) && SPECIAL.has(h)) {
      switch (h) {
        case 'if': {
          arity(3);
          const c = sub(a[0]); expectType(where, c.ty, BOOL, 'an if test');
          const t = sub(a[1]), e = sub(a[2]);
          expectType(where, e.ty, t.ty, 'the branches of an if');
          return { k: 'if', c, a: t, b: e, ty: t.ty };
        }
        case 'let': {
          arity(2);
          if (!Array.isArray(a[0])) throw new CanonError(where, 'E001', 'let: expected ((x e) ...)');
          const build = (k, sc) => {
            if (k === a[0].length) return this.ex(a[1], sc, cx);
            const b = a[0][k];
            if (!Array.isArray(b) || b.length !== 2 || typeof b[0] !== 'string') throw new CanonError(where, 'E001', `let: a binding is (x e), got ${show(b)}`);
            const value = this.ex(b[1], sc, cx);
            const sc2 = new Map(sc); sc2.set(b[0], { type: value.ty, kind: 'val' });
            const body = build(k + 1, sc2);
            return { k: 'let', name: b[0], value, body, ty: body.ty };
          };
          return build(0, scope);
        }
        case 'match': return this.match(x, scope, cx);
        case 'list': {
          const el = meta();
          const items = a.map(sub);
          for (const it of items) expectType(where, it.ty, el, 'a list element');
          let e = { k: 'ctor', name: 'nil', args: [], ty: listOf(el) };
          for (let k = items.length - 1; k >= 0; k--) e = { k: 'ctor', name: 'cons', args: [items[k], e], ty: listOf(el) };
          return e;
        }
        case 'and': case 'or': {
          if (!a.length) return { k: 'bool', value: h === 'and', ty: BOOL };
          const items = a.map(sub);
          for (const it of items) expectType(where, it.ty, BOOL, `an argument of ${h}`);
          return items.reduceRight((acc, it) => (acc ? { k: 'prim', op: h, args: [it, acc], ty: BOOL } : it), null);
        }
        case 'not': { arity(1); const e = sub(a[0]); expectType(where, e.ty, BOOL, 'not'); return { k: 'prim', op: 'not', args: [e], ty: BOOL }; }
        case 'implies': {
          arity(2);
          const p = sub(a[0]), q = sub(a[1]);
          expectType(where, p.ty, BOOL, 'a hypothesis'); expectType(where, q.ty, BOOL, 'a conclusion');
          return { k: 'prim', op: 'implies', args: [p, q], ty: BOOL };
        }
        case '=': {
          arity(2);
          const p = sub(a[0]), q = sub(a[1]);
          expectType(where, q.ty, p.ty, '=');
          return { k: 'prim', op: '=', args: [p, q], ty: BOOL };
        }
        case '??': {
          arity(2);
          const m = sub(a[0]), d = sub(a[1]);
          expectType(where, m.ty, maybeOf(d.ty), '??');
          return { k: 'prim', op: '??', args: [m, d], ty: d.ty };
        }
        case 'size': { arity(1); const e = sub(a[0]); return { k: 'prim', op: 'size', args: [e], ty: NAT }; }
        case 'print': {
          arity(1);
          if (!cx.io) throw new CanonError(where, 'E012', `print is IO, and ${where} is not an IO def`);
          return { k: 'prim', op: 'print', args: [sub(a[0])], ty: ioOf(UNIT) };
        }
        case 'fn': throw new CanonError(where, 'E003', 'a (fn ...) lambda can only be the argument of a function parameter');
        case 'do': throw new CanonError(where, 'E016', 'do blocks are not implemented yet');
        default: {
          // arithmetic and comparisons
          const n = meta(true);
          if (ARITH.has(h)) {
            if (h === '+' || h === '*') { if (a.length < 2) arity(2); } else arity(2);
            const items = a.map(sub);
            for (const it of items) expectType(where, it.ty, n, `an argument of ${h}`);
            return items.slice(1).reduce((acc, it) => ({ k: 'prim', op: h, args: [acc, it], ty: n }), items[0]);
          }
          if (COMPARE.has(h)) {
            arity(2);
            const items = a.map(sub);
            for (const it of items) expectType(where, it.ty, n, `an argument of ${h}`);
            return { k: 'prim', op: h, args: items, ty: BOOL, nty: n };
          }
        }
      }
    }
    // a function parameter
    const local = scope.get(h);
    if (local?.kind === 'fn') {
      const t = local.type;
      if (a.length !== t.args.length) throw new CanonError(where, 'E001', `${h} takes ${t.args.length} arguments`);
      const args = a.map(sub);
      args.forEach((y, k) => expectType(where, y.ty, t.args[k], `argument ${k + 1} of ${h}`));
      return { k: 'tcall', param: h, args, ty: t.ret };
    }
    if (local) throw new CanonError(where, 'E003', `${h} is not a function`);
    // a method: O.le with O an interface parameter, NatOrder.le, or le inside an interface
    const dot = h.lastIndexOf('.');
    if (dot > 0) {
      const pre = h.slice(0, dot), mname = h.slice(dot + 1);
      const ip = scope.get(pre);
      if (ip?.kind === 'iface') return this.icall(pre, ip.type, mname, a, scope, cx);
    }
    if (cx.iface && cx.iface.methods.has(h)) {
      const tself = { k: 'iface', name: cx.iface.name, args: cx.iface.tparams.map((p) => ({ k: 'tv', name: p })) };
      return this.icall('$self', tself, h, a, scope, cx);
    }
    if (this.ctors.has(h)) return this.ctorApp(h, a, scope, cx);
    if (this.defs.has(h)) return this.callDef(h, a, scope, cx);
    if (this.props.has(h)) throw new CanonError(where, 'E003', `${h} is a property; cite it in a proof with (use (${h} ...))`);
    if (this.allNames.has(h)) throw new CanonError(where, 'E006', `${h} is used before its definition (definitions come before use)`);
    throw new CanonError(where, 'E002', `unknown function ${h}`);
  }

  symbol(s, scope, cx) {
    const where = cx.where;
    if (s === 'true' || s === 'false') return { k: 'bool', value: s === 'true', ty: BOOL };
    const local = scope.get(s);
    if (local) {
      if (local.kind !== 'val') throw new CanonError(where, 'E003', `${s} is a ${local.kind === 'fn' ? 'function' : 'interface'} parameter; call it, or pass it to a def`);
      return { k: 'var', name: s, ty: local.type };
    }
    if (this.ctors.has(s)) return this.ctorApp(s, [], scope, cx);
    if (this.defs.has(s)) throw new CanonError(where, 'E003', `${s} is a def; call it as (${s} ...)`);
    if (this.allNames.has(s)) throw new CanonError(where, 'E006', `${s} is used before its definition (definitions come before use)`);
    throw new CanonError(where, 'E002', `unknown name ${s}`);
  }

  ctorApp(name, a, scope, cx) {
    const c = this.ctors.get(name);
    const { result, fields } = this.ctorType(c);
    if (a.length !== fields.length) throw new CanonError(cx.where, 'E001', `${name} takes ${fields.length} argument${fields.length === 1 ? '' : 's'}`);
    const args = a.map((y, k) => {
      const e = this.ex(y, scope, cx);
      expectType(cx.where, e.ty, fields[k], `field ${c.fields[k].name} of ${name}`);
      return e;
    });
    return { k: 'ctor', name, args, ty: result };
  }

  icall(param, itype, mname, a, scope, cx) {
    const iface = this.ifaces.get(itype.name);
    const m = iface.methods.get(mname);
    if (!m) throw new CanonError(cx.where, 'E002', `${iface.name} has no method ${mname}`);
    const tm = new Map(iface.tparams.map((p, k) => [p, itype.args[k]]));
    if (a.length !== m.params.length) throw new CanonError(cx.where, 'E001', `${param}.${mname} takes ${m.params.length} arguments`);
    const args = a.map((y, k) => {
      const e = this.ex(y, scope, cx);
      expectType(cx.where, e.ty, subst(m.params[k].type, tm), `argument ${k + 1} of ${mname}`);
      return e;
    });
    return { k: 'icall', param, iface: iface.name, method: mname, args, ty: subst(m.ret, tm) };
  }

  callDef(name, a, scope, cx) {
    const where = cx.where;
    const d = this.defs.get(name);
    if (d.io && !cx.io) throw new CanonError(where, cx.inProp ? 'E012' : 'E012', `${name} returns IO, which ${cx.inProp ? 'properties' : 'pure defs'} cannot use`);
    if (a.length !== d.params.length) throw new CanonError(where, 'E001', `${name} takes ${d.params.length} argument${d.params.length === 1 ? '' : 's'}`);
    const tm = instantiate(d.tvs);
    const targs = [], args = [];
    d.params.forEach((p, k) => {
      const pt = subst(p.type, tm);
      if (pt.k === 'fn' || pt.k === 'iface') targs.push(this.targ(a[k], pt, scope, cx, `argument ${p.name} of ${name}`));
      else {
        const e = this.ex(a[k], scope, cx);
        expectType(where, e.ty, pt, `argument ${p.name} of ${name}`);
        args.push(e);
      }
    });
    const node = { k: 'call', name, targs, args, ty: subst(d.ret, tm) };
    if (cx.self && name === cx.self.name) this.selfCall(node, cx);
    return node;
  }

  selfCall(node, cx) {
    const self = cx.self;
    // nested recursion: an argument mentions the def itself
    if (node.args.some((y) => mentionsCall(y, self.name))) throw new CanonError(self.name, 'E009', `nested recursion: an argument of a recursive call of ${self.name} calls ${self.name}`);
    // a template argument of a recursive call is the parameter itself, or does not mention the template parameters
    node.targs.forEach((t, k) => {
      const p = self.templates[k];
      if ((t.k === 'tparam' || t.k === 'iparam') && t.name === p) return;
      if (mentionsTemplates(t, self.templates)) throw new CanonError(self.name, 'E008', `the recursive call passes ${showTarg(t)} for ${p}; it must be ${p} itself or not mention ${self.templates.join(', ')}, or each level would need a new function`);
    });
    self.selfCalls.push(node);
  }

  targ(x, pt, scope, cx, what) {
    const where = cx.where;
    if (pt.k === 'fn') {
      if (typeof x === 'string') {
        const local = scope.get(x);
        if (local?.kind === 'fn') { expectType(where, local.type, pt, what); return { k: 'tparam', name: x }; }
        if (local) throw new CanonError(where, 'E003', `${what}: ${x} is not a function`);
        const d = this.defs.get(x);
        if (!d) throw new CanonError(where, this.allNames.has(x) ? 'E006' : 'E002', `${what}: unknown function ${x}`);
        if (d.params.some((p) => p.type.k === 'fn' || p.type.k === 'iface')) throw new CanonError(where, 'E003', `${what}: ${x} takes function parameters itself; pass (fn ...) instead`);
        const tm = instantiate(d.tvs);
        expectType(where, { k: 'fn', args: d.params.map((p) => subst(p.type, tm)), ret: subst(d.ret, tm) }, pt, what);
        if (d.io) throw new CanonError(where, 'E012', `${what}: ${x} returns IO`);
        return { k: 'def', name: x };
      }
      if (Array.isArray(x) && x[0] === 'fn') {
        const [, ps, body] = x;
        if (!Array.isArray(ps) || ps.length !== pt.args.length || x.length !== 3) throw new CanonError(where, 'E001', `${what}: expected (fn (${pt.args.map((_, k) => `x${k + 1}`).join(' ')}) body)`);
        const sc = new Map(scope);
        const names = ps.map((p, k) => {
          const n = Array.isArray(p) ? p[0] : p;
          if (Array.isArray(p)) expectType(where, this.ptype(p[1], where), pt.args[k], what);
          sc.set(n, { type: pt.args[k], kind: 'val' });
          return n;
        });
        const b = this.ex(body, sc, cx);
        expectType(where, b.ty, pt.ret, `the body of a lambda for ${what}`);
        return { k: 'lam', params: names, body: b, ty: pt };
      }
      throw new CanonError(where, 'E003', `${what} must be a def name or a (fn ...) lambda`);
    }
    // interface
    if (typeof x !== 'string') throw new CanonError(where, 'E003', `${what} must be an impl of ${pt.name}`);
    const local = scope.get(x);
    if (local?.kind === 'iface') { expectType(where, local.type, pt, what); return { k: 'iparam', name: x }; }
    const impl = this.impls.get(x);
    if (!impl) throw new CanonError(where, 'E002', `${what}: unknown impl ${x}`);
    expectType(where, { k: 'iface', name: impl.iface, args: impl.targs }, pt, what);
    return { k: 'impl', name: x };
  }

  match(x, scope, cx) {
    const where = cx.where;
    const [, scrutS, ...clausesS] = x;
    if (!clausesS.length) throw new CanonError(where, 'E004', 'match needs at least one case');
    const scrut = this.ex(scrutS, scope, cx);
    const res = meta();
    const clauses = clausesS.map((cl) => {
      if (!Array.isArray(cl) || cl.length !== 2) throw new CanonError(where, 'E001', `a match case is (pattern body), got ${show(cl)}`);
      const sc = new Map(scope);
      const pat = this.pattern(cl[0], scrut.ty, sc, cx);
      const body = this.ex(cl[1], sc, cx);
      expectType(where, body.ty, res, 'the cases of a match');
      return { pat, body };
    });
    return { k: 'match', scrut, clauses, ty: res };
  }

  pattern(p, ty, sc, cx) {
    const where = cx.where;
    if (p === '_') return { k: 'wild', ty };
    if (typeof p === 'string' && !this.ctors.has(p)) {
      if (sc.has(p) && sc.get(p).bound === cx) throw new CanonError(where, 'E011', `${p} appears twice in a pattern`);
      sc.set(p, { type: ty, kind: 'val' });
      return { k: 'pvar', name: p, ty };
    }
    const [cn, ...ps] = Array.isArray(p) ? p : [p];
    const c = this.ctors.get(cn);
    if (!c) throw new CanonError(where, 'E002', `unknown constructor ${show(cn)} in a pattern`);
    const { result, fields } = this.ctorType(c);
    expectType(where, result, ty, `pattern ${show(p)}`);
    if (ps.length !== fields.length) throw new CanonError(where, 'E001', `${cn} has ${fields.length} field${fields.length === 1 ? '' : 's'}`);
    return { k: 'pctor', name: cn, args: ps.map((q, k) => this.pattern(q, fields[k], sc, cx)), ty };
  }

  /** Every match is exhaustive (after types are known). */
  checkMatches(e, where) {
    walk(e, (n) => {
      if (n.k !== 'match') return;
      const missing = this.uncovered(n.clauses.map((c) => [c.pat]), [n.scrut.ty]);
      if (missing) throw new CanonError(where, 'E004', `match is not exhaustive: ${show(missing[0])} is not covered`, [':missing', missing[0]]);
    });
  }

  /** A row of patterns not covered by `rows` (as s-expressions), or null. */
  uncovered(rows, tys) {
    if (!tys.length) return rows.length ? null : [];
    const t = prune(tys[0]);
    const D = t.k === 'con' ? this.types.get(t.name) : null;
    const heads = rows.map((r) => r[0]).filter((p) => p.k === 'pctor');
    if (D && !D.opaque && heads.length) {
      for (const c of D.ctors) {
        const m = new Map(D.params.map((p, k) => [p, t.args[k]]));
        const ftys = c.fields.map((fl) => subst(fl.type, m));
        const sub = [];
        for (const r of rows) {
          if (r[0].k === 'pctor') { if (r[0].name === c.name) sub.push([...r[0].args, ...r.slice(1)]); }
          else sub.push([...ftys.map(() => ({ k: 'wild' })), ...r.slice(1)]);
        }
        const miss = this.uncovered(sub, [...ftys, ...tys.slice(1)]);
        if (miss) {
          const n = c.fields.length;
          return [n ? [c.name, ...miss.slice(0, n)] : c.name, ...miss.slice(n)];
        }
      }
      return null;
    }
    const rest = rows.filter((r) => r[0].k !== 'pctor').map((r) => r.slice(1));
    const miss = this.uncovered(rest, tys.slice(1));
    return miss ? ['_', ...miss] : null;
  }

  /** Elaborate a term for a query, with the given variables in scope. */
  term(x, vars = new Map(), where = 'query') {
    const scope = new Map([...vars].map(([n, t]) => [n, { type: t, kind: t.k === 'fn' ? 'fn' : t.k === 'iface' ? 'iface' : 'val' }]));
    const e = this.ex(x, scope, { where, self: null, io: false, inProp: true, freeVars: true });
    finish(e);
    this.checkMatches(e, where);
    return e;
  }
}

// ---------------------------------------------------------------------
// helpers

const isIO = (t) => t.k === 'con' && t.name === 'IO';
const sigString = (s) => `(${s.params.map((p) => `(${p.name} ${showType(p.type)})`).join(' ')}) ${showType(s.ret)}`;
const showTarg = (t) => (t.k === 'lam' ? '(fn ...)' : t.name);

/** Visit every core node (and lambda bodies). */
export function walk(e, f) {
  if (!e || typeof e !== 'object') return;
  f(e);
  switch (e.k) {
    case 'ctor': case 'prim': case 'tcall': case 'icall': e.args.forEach((y) => walk(y, f)); break;
    case 'call': e.args.forEach((y) => walk(y, f)); e.targs.forEach((t) => { if (t.k === 'lam') walk(t.body, f); }); break;
    case 'if': walk(e.c, f); walk(e.a, f); walk(e.b, f); break;
    case 'let': walk(e.value, f); walk(e.body, f); break;
    case 'match': walk(e.scrut, f); e.clauses.forEach((c) => walk(c.body, f)); break;
  }
}

/** Resolve types once a def is checked; numeric literals default to Nat. */
function finish(e) {
  walk(e, (n) => {
    n.ty = zonk(n.ty, true);
    if (n.nty) n.nty = zonk(n.nty, true);
    if (n.k === 'call') n.targs.forEach((t) => { if (t.ty) t.ty = zonk(t.ty, true); });
    if (n.k === 'match') n.clauses.forEach((c) => walkPat(c.pat, (p) => { p.ty = zonk(p.ty, true); }));
  });
}
export function walkPat(p, f) { f(p); if (p.k === 'pctor') p.args.forEach((q) => walkPat(q, f)); }

function mentionsCall(e, name) {
  let found = false;
  walk(e, (n) => { if (n.k === 'call' && n.name === name) found = true; });
  return found;
}

function mentionsTemplates(t, names) {
  if (t.k === 'tparam' || t.k === 'iparam') return names.includes(t.name);
  if (t.k !== 'lam') return false;
  let found = false;
  walk(t.body, (n) => {
    if ((n.k === 'tcall' || n.k === 'icall') && names.includes(n.param)) found = true;
    if (n.k === 'call') for (const u of n.targs) if (mentionsTemplates(u, names)) found = true;
  });
  return found;
}
