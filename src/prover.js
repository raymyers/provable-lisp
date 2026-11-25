// The prover: events (defun/defthm and the Nqthm forms) on top of the MM0
// environment, for a base logic given by a descriptor (src/logic/*.js).
// Every event produces MM0 definitions/theorems whose proofs are checked
// later by an MMB verifier; nothing here is trusted.

import { Ctx } from './env.js';
import { readAll, show as showS } from './sexp.js';
import { Evaluator, fromSexp, toSexp, list as lispList, Cons, STATE } from './lisp.js';

export class ProverError extends Error {}
/** The guide's limit: auto stops after this many rewrites in one proof and reports :looped. */
const REWRITE_LIMIT = 10000;
/** Simplifier steps for a type lemma the prover tries by itself (it may not hold, or need a real proof). */
const TYPE_BUDGET = 40000;
export { ProverError as NqthmError };
// Messages are printed in lowercase, like modern Lisp style (input is case-insensitive).
export const fail = (msg) => { throw new ProverError(msg.toLowerCase()); };

// Lisp names may contain characters that MM0 identifiers cannot: '-' becomes '_',
// and other characters are spelled out.
const CHAR_NAMES = { '*': 'STAR', '?': 'P', '!': 'BANG', '<': 'LT', '>': 'GT', '=': 'EQ', '/': 'SLASH', '+': 'PLUS', '.': 'DOT', '%': 'PCT', '&': 'AMP', '$': 'DOLLAR', '^': 'HAT', '~': 'TILDE', '@': 'AT', ':': 'COLON' };
export const mm0Name = (s) => {
  let r = s.replace(/-/g, '_').replace(/[^A-Za-z0-9_]/g, (ch) => `_${CHAR_NAMES[ch] ?? ch.codePointAt(0).toString(16)}_`).replace(/__+/g, '_').replace(/_$/, '');
  if (/^[0-9]/.test(r)) r = 'N' + r;
  return r;
};
const key = (c) => JSON.stringify(c);

const optKeys = new WeakMap();

/** Are a and b the same up to a renaming of variables (a permutative rule)? */
function isVariant(a, b) {
  if (a === b) return false;
  const fw = new Map(), bw = new Map();
  const go = (x, y) => {
    if (x.k === 'v' || y.k === 'v') {
      if (x.k !== 'v' || y.k !== 'v') return false;
      if ((fw.get(x) ?? y) !== y || (bw.get(y) ?? x) !== x) return false;
      fw.set(x, y); bw.set(y, x);
      return true;
    }
    if (x.k !== y.k || x.t !== y.t || x.args?.length !== y.args?.length) return false;
    return (x.args ?? []).every((z, i) => go(z, y.args[i]));
  };
  return go(a, b);
}
const tsize = (x) => (x.k === 'a' ? (x._size ??= 1 + x.args.reduce((n, y) => n + tsize(y), 0)) : 1);
/** A total order on terms: by size, then variables before applications, then term id and arguments. */
const groundMemo = new WeakMap();
const constMemo = new WeakMap();
const isGround = (x) => {
  if (x.k !== 'a') return false;
  let g = groundMemo.get(x);
  if (g === undefined) { g = x.args.every(isGround); groundMemo.set(x, g); }
  return g;
};

function termCmp(a, b) {
  if (a === b) return 0;
  const d = tsize(a) - tsize(b);
  if (d) return d;
  const ka = a.k === 'a' ? 1 : 0, kb = b.k === 'a' ? 1 : 0;
  if (ka !== kb) return ka - kb;
  if (!ka) return a.id < b.id ? -1 : a.id > b.id ? 1 : 0;
  if (a.t !== b.t) return a.t - b.t;
  for (let i = 0; i < a.args.length; i++) { const c = termCmp(a.args[i], b.args[i]); if (c) return c; }
  return 0;
}

// NQTHM_PROF=1 prints, per induction leaf, timings and simplifier counters to stderr
const ENV = typeof process !== 'undefined' ? process.env ?? {} : {};
const PROF = !!ENV.NQTHM_PROF;
const IHFIRST = !ENV.NQTHM_IHLAST;
let prof = null;

/** Does the term x occur in y? */
const occursIn = (x, y) => x === y || (y.k === 'a' && y.args.some((z) => occursIn(x, z)));

/** A proof context: hypothesis G (a conjunction) and facts with proofs `G -> fact`. */
class Context {
  constructor(s, G, facts = []) { this.s = s; this.G = G; this.facts = facts; }
  extend(f) {
    const s = this.s, G2 = s.c.app('an', this.G, f);
    const facts = this.facts.map((x) => {
      let cached = null;
      return { concl: x.concl, get pf() { return cached ??= s.use('anwl', [x.pf], { b: f }); } };
    });
    let cached = null;
    const G = this.G;
    facts.push({ concl: f, get pf() { return cached ??= s.use('anr', [], { a: G, b: f }); } });
    return new Context(s, G2, facts);
  }
  /** Add a fact already provable in this context (no new hypothesis). */
  withFact(concl, pf) { return new Context(this.s, this.G, [...this.facts, { concl, pf }]); }
  // indexes, built on first use (a context's facts do not change)
  index() {
    if (!this._byConcl) {
      this._byConcl = new Map(); this._eqByLhs = new Map();
      const eqId = this.s.env.termIds.get('eq');
      for (const x of this.facts) {
        if (!this._byConcl.has(x.concl)) this._byConcl.set(x.concl, x);
        const c = x.concl;
        if (c.k === 'a' && c.t === eqId && !this._eqByLhs.has(c.args[0])) this._eqByLhs.set(c.args[0], x);
      }
    }
    return this;
  }
  find(concl) { return this.index()._byConcl.get(concl)?.pf ?? null; }
  /** The first equation fact `e = ...`. */
  eqFact(e) { return this.index()._eqByLhs.get(e) ?? null; }
}

export class Session {
  constructor(env, logic) {
    this.env = env;
    this.L = logic;
    // declarations of the base theory: user names that clash with them are renamed
    this.baseTerms = env.terms.length;
    this.baseThms = env.thms.length;
    this.obj = env.sortId('obj');
    this.fun = env.sortId('fun');
    this.wff = env.sortId('wff');
    this.fns = new Map(); // surface name -> {kind: 'def'|'rec', mm0, formals, ...}
    this.rules = []; // user rewrite lemmas: {thm, name, lhs template}
    this.skipCount = 0; // (refuteByHyps: a fresh simplifier option per attempt)
    this.disabled = new Set(); // rules and definitions turned off by IN-THEORY
    // the logic's built-in rewrite rules (permutative ones are used for ordered rewriting)
    for (const [rn, name] of Object.entries(logic.builtinRules ?? {})) {
      if (!env.hasThm(rn)) continue;
      const [lhs, rhs] = env.thms[env.thmId(rn)].concl.args[0].args;
      this.rules.push({ thm: rn, name, lhs, rhs, hyps: [], perm: isVariant(lhs, rhs), builtin: true });
    }
    this.macros = new Map(); // defmacro: name -> {name, params, body}
    this.progFns = new Map(); // program-mode functions (for macros only): name -> {formals, body}
    this.consts = new Map(); // defconst: *name* -> value (an s-expression)
    this.tables = new Map(); // table: name -> Map(key (printed) -> [key, value]) (evaluator values)
    this.included = new Set(); // books included so far
    this.bookCache = new Map(); // book name -> text (or null if missing); filled by preloadBooks
    this.log = [];
  }

  /** Snapshot of the whole session state (theory + prover tables), for undo. */
  snapshot() {
    return { env: this.env.snapshot(), fns: new Map(this.fns), rules: this.rules.length, genCount: this.genCount, subCount: this.subCount,
      macros: new Map(this.macros), progFns: new Map(this.progFns), consts: new Map(this.consts),
      tables: new Map([...this.tables].map(([k, v]) => [k, new Map(v)])), included: new Set(this.included), disabled: new Set(this.disabled) };
  }
  restore(s) {
    this.env.restore(s.env);
    this.fns = new Map(s.fns);
    this.macros = new Map(s.macros);
    this.progFns = new Map(s.progFns);
    this.consts = new Map(s.consts);
    this.tables = new Map([...s.tables].map(([k, v]) => [k, new Map(v)]));
    this.included = new Set(s.included);
    this.disabled = new Set(s.disabled);
    this.rules.length = s.rules;
    this.genCount = s.genCount;
    this.subCount = s.subCount;
  }

  // -------------------------------------------------------------------------
  // helpers for building proofs in the current declaration context `this.c`
  use(name, hyps = [], sub = {}, target = null) {
    // a theorem stated under interface laws gets the current theorem's (the same laws)
    const lk = this.thmLaw?.get(name);
    if (lk && !hyps.length) {
      const law = this.c.law;
      if (!law || law.key !== lk) fail(`internal: ${name} needs the interface laws it was proved under`);
      hyps = law.hyps;
      sub = { ...law.sub, ...sub };
    }
    return this.env.use(this.c, this.L.thm?.[name] ?? name, hyps, sub, target);
  }
  /**
   * A user rule fired: after REWRITE_LIMIT rewrites in one proof, stop and
   * report the rules that cycled (those repeating among the recent ones).
   */
  noteRewrite(name) {
    if (!name) return;
    const r = (this.recentRules ??= []);
    r.push(name);
    if (r.length > 64) r.shift();
    this.rewrites = (this.rewrites ?? 0) + 1;
    if (this.rewrites > REWRITE_LIMIT) this.loopFail();
  }
  loopFail() {
    const n = new Map();
    for (const x of this.recentRules ?? []) n.set(x, (n.get(x) ?? 0) + 1);
    this.lastLoop = [...n].filter(([, k]) => k > 2).map(([x]) => x);
    fail(`too many rewrites (looping rewrite rules?)${this.lastLoop.length ? `: ${this.lastLoop.join(', ').toLowerCase()}` : ''}`);
  }

  /** Bind a law theorem's binders (which no rule pattern mentions) to the current theorem's. */
  lawBinders(thm, subst) {
    const law = this.c.law;
    if (!law || !this.thmLaw?.has(thm.name)) return;
    thm.varNames.forEach((n, i) => { if (subst[i] === undefined && law.sub[n]) subst[i] = law.sub[n]; });
  }
  /** A rule usable here: stated without interface laws, or under the current ones. */
  ruleOk(r) { const lk = this.thmLaw?.get(r.thm); return !lk || lk === this.c.law?.key; }
  mp(name, ...args) { return this.env.useMP(this.c, this.L.thm?.[name] ?? name, args); }
  /** The constants true and false of the logic, as expressions. */
  get T() { return this.c.app(this.L.T); }
  get F() { return this.c.app(this.L.F); }
  isT(e) { return this.tname(e) === this.L.T; }
  isF(e) { return this.tname(e) === this.L.F; }
  a1i(pf, G) { return this.use('a1i', [pf], { a: G }); }
  eqtrd(p, q) { return p ? (q ? this.use('eqtrd', [p, q]) : p) : q; }
  eqidd(G, a) { return this.use('eqidd', [], { G, a }); }

  // -------------------------------------------------------------------------
  // Front end: Nqthm s-expressions -> core forms -> MM0 expressions.
  // core: {v: name} | {app: mm0TermName, args} | {self: args}

  /**
   * Expand surface syntax into a core form. `vars` are the variables in scope,
   * `self` describes the function being defined, and `lets` maps let-bound
   * names to their (already expanded) values.
   */
  expand(s, vars, self = null, lets = new Map()) {
    const ex = (x) => this.expand(x, vars, self, lets);
    // a truth-valued argument (the logic may warn, e.g. about nil in Nqthm)
    const test = (x, j, list = s) => {
      const w = this.L.testWarning?.(x);
      if (w) this.warn(w, list?.spans?.[j]);
      return ex(x);
    };
    if (typeof s === 'object' && !Array.isArray(s)) return this.quote(s);
    if (typeof s === 'string') {
      if (lets.has(s)) return lets.get(s);
      const k = this.L.expandSymbol(this, s);
      if (k) return k;
      if (s.startsWith(':')) return this.quote(s);
      if (this.consts.has(s)) return this.quote(this.consts.get(s));
      if (vars.has(s)) return { v: s };
      fail(`unknown variable ${s}`);
    }
    if (s.length === 0) fail('empty application');
    const [f, ...args] = s;
    if (typeof f !== 'string') fail(`bad function position: ${showS(f)}`);
    if (this.macros.has(f)) return this.expand(this.macroexpand1(s), vars, self, lets);
    const arity = (n) => { if (args.length !== n) fail(`${f} takes ${n} argument${n === 1 ? '' : 's'}`); };
    switch (f) {
      case 'QUOTE': arity(1); return this.quote(args[0]);
      case 'QUASIQUOTE': arity(1); return this.quasi(args[0], ex);
      case 'LIST': { let e = this.quote('NIL'); for (let i = args.length - 1; i >= 0; i--) e = { app: 'CONS', args: [ex(args[i]), e] }; return e; }
      case 'LIST*': { if (!args.length) fail('list* needs arguments'); let e = ex(args.at(-1)); for (let i = args.length - 2; i >= 0; i--) e = { app: 'CONS', args: [ex(args[i]), e] }; return e; }
      case 'AND': case 'OR':
        if (args.length === 0) return f === 'AND' ? this.L.trueCore() : this.L.falseCore();
        if (args.length === 1) return test(args[0], 1);
        return { app: f, args: [test(args[0], 1), args.length === 2 ? test(args[1], 2) : ex(Object.assign([f, ...args.slice(1)], { spans: [s.spans?.[0], ...(s.spans ?? []).slice(2)] }))] };
      case 'NOT': arity(1); return { app: 'NOT', args: [test(args[0], 1)] };
      case 'IMPLIES': arity(2); return { app: 'IMPLIES', args: [test(args[0], 1), test(args[1], 2)] };
      case 'IF': arity(3); return { app: 'IF', args: [test(args[0], 1), ex(args[1]), ex(args[2])] };
      case 'LET': case 'LET*': {
        if (args[0] === 'NIL') args[0] = []; // (let () body)
        if (args.length !== 2 || !Array.isArray(args[0])) fail(`${f.toLowerCase()} needs bindings and a body`);
        let inner = new Map(lets);
        for (const b of args[0]) {
          if (!Array.isArray(b) || b.length !== 2 || typeof b[0] !== 'string') fail(`bad ${f.toLowerCase()} binding ${showS(b)}`);
          // let: values see the outer scope; let*: each sees the previous bindings
          const val = this.expand(b[1], vars, self, f === 'LET' ? lets : inner);
          inner.set(b[0], val);
        }
        return this.expand(args[1], vars, self, inner);
      }
      case 'COND': {
        // (cond (c1 e1) (c2 e2) ... (t e)); with no matching clause the value is f (false)
        const go = (cls) => {
          if (!cls.length) return this.L.falseCore();
          const [cl, ...rest] = cls;
          if (!Array.isArray(cl) || cl.length < 1 || cl.length > 2) fail(`bad cond clause ${showS(cl)}`);
          if (cl[0] === 'T' && cl.length === 2) return ex(cl[1]);
          const c = test(cl[0], 0, cl);
          return { app: 'IF', args: [c, cl.length === 2 ? ex(cl[1]) : c, go(rest)] };
        };
        return go(args);
      }
      case 'CASE': {
        // (case x (key e) ((k1 k2) e) (otherwise e)); keys are constants; default f
        if (!args.length) fail('case needs an expression');
        const x = ex(args[0]);
        const go = (cls) => {
          if (!cls.length) return this.L.falseCore();
          const [cl, ...rest] = cls;
          if (!Array.isArray(cl) || cl.length !== 2) fail(`bad case clause ${showS(cl)}`);
          if (cl[0] === 'OTHERWISE' || cl[0] === 'T') return ex(cl[1]);
          const keys = Array.isArray(cl[0]) ? cl[0] : [cl[0]];
          const conds = keys.map((k) => ({ app: 'EQUAL', args: [x, this.quote(k)] }));
          const c = conds.reduce((a, b) => ({ app: 'OR', args: [a, b] }));
          return { app: 'IF', args: [c, ex(cl[1]), go(rest)] };
        };
        return go(args.slice(1));
      }
    }
    {
      const k = this.L.expandForm?.(this, f, args, { ex, test, arity, list: s, self });
      if (k) return k;
    }
    if (/^C[AD]{2,4}R$/.test(f)) {
      arity(1);
      let e = ex(args[0]);
      for (const ch of f.slice(1, -1).split('').reverse()) e = { app: ch === 'A' ? 'CAR' : 'CDR', args: [e] };
      return e;
    }
    if (self && f === self.name) {
      if (args.length !== self.formals.length) fail(`${f} takes ${self.formals.length} arguments`);
      return { self: args.map(ex) };
    }
    let name = this.L.builtin[f];
    if (!name) {
      const fn = this.fns.get(f);
      if (!fn) fail(`unknown function ${f}`);
      name = fn.mm0;
    }
    const n = this.env.terms[this.env.termId(name)].args.length;
    if (args.length !== n) fail(`${f} takes ${n} arguments, got ${args.length}`);
    return { app: name, args: args.map(ex) };
  }

  /** Simplify an ACL2 term over the variables fv (strings): {text, used} with the names of the rules and definitions used. */
  simplifyTerm(termS, fv, hypsS = []) {
    termS = this.macroexpandAll(termS);
    const c = (this.c = new Ctx(this.env, fv.map((v) => ({ name: mm0Name(v), sort: this.obj }))));
    const vm = new Map(fv.map((v, i) => [v, c.vars[i]]));
    const e = this.trans(this.expand(termS, new Set(fv)), vm);
    let cx = new Context(this, c.app('tru'));
    for (const h of hypsS) {
      const he = this.trans(this.expand(this.macroexpandAll(h), new Set(fv)), vm);
      cx = cx.extend(c.app('holds', he));
    }
    this.trace = new Set();
    this.openBudget = 400;
    try {
      const r = this.simp(cx, e);
      return { text: this.nq(r ? r.to : e).toLowerCase(), used: [...this.trace] };
    } finally { this.trace = null; }
  }

  /** An uninterpreted function (a term with no definition and no axioms), as for a generic proof. */
  defstub(name, formals) {
    if (this.fns.has(name) || this.L.builtin[name]) fail(`${name} is already defined`);
    // f(x1 .. xn) = app F (x1, .., xn) for a new constant F: fun, so f has congruence like any def
    const mm0 = this.freshName(mm0Name(name), 'term');
    const k = this.freshName(`${mm0}_F`, 'term');
    this.env.addTerm(k, 0, this.env.sortId('fun'));
    const fv = formals.map(mm0Name);
    const c = (this.c = new Ctx(this.env, fv.map((v) => ({ name: v, sort: this.obj }))));
    this.env.addDef(mm0, c, c.app('app', c.app(k), fv.length ? this.tuple(c.vars) : c.app('NIL')));
    this.addEqd(mm0, fv.length);
    this.fns.set(name, { kind: 'stub', name, mm0, formals: fv });
    return `${name} declared (uninterpreted).`;
  }

  /** Backquote: `(a ,x ,@y) builds the list structure; ,@ needs a function append. */
  quasi(x, ex) {
    if (!Array.isArray(x)) return this.quote(x);
    if (x[0] === 'UNQUOTE') return ex(x[1]);
    if (x[0] === 'UNQUOTE-SPLICING') fail(',@ is only allowed inside a list');
    let e = x.tail !== undefined ? this.quasi(x.tail, ex) : this.quote('NIL');
    for (let i = x.length - 1; i >= 0; i--) {
      const it = x[i];
      if (Array.isArray(it) && it[0] === 'UNQUOTE-SPLICING') {
        const app = this.fns.get('APPEND');
        if (!app || app.formals.length !== 2) fail(',@ needs a two-argument function append to be defined first');
        e = { app: app.mm0, args: [ex(it[1]), e] };
      } else e = { app: 'CONS', args: [this.quasi(it, ex), e] };
    }
    return e;
  }

  // -------------------------------------------------------------------------
  // Macros (defmacro), program-mode functions and constants

  evaluator() {
    return new Evaluator({
      macro: (n) => this.macros.get(n),
      function: (n) => this.progFns.get(n) ?? this.fns.get(n)?.evalDef,
      constant: (n) => (this.consts.has(n) ? fromSexp(this.consts.get(n)) : undefined),
      // most recent entries first, as in ACL2
      table: (n) => lispList(...[...(this.tables.get(n)?.values() ?? [])].reverse().map(([k, v]) => new Cons(k, v))),
    });
  }
  /** Expand a macro call once (s is a reader s-expression whose head is a macro). */
  macroexpand1(s) {
    return toSexp(this.evaluator().expand(this.macros.get(s[0]), fromSexp(s)));
  }
  /**
   * Expand all macro calls in a term (needed before computing free variables).
   * Understands quote, backquote, let/let*, cond and case.
   */
  macroexpandAll(s) {
    const go = (x) => this.macroexpandAll(x);
    if (!Array.isArray(s) || !s.length || typeof s[0] !== 'string') return s;
    const [f, ...args] = s;
    if (f === 'QUOTE' || f === 'QUASIQUOTE') return s;
    if (this.macros.has(f)) return go(this.macroexpand1(s));
    const keep = (arr) => Object.assign(arr, s.tail !== undefined ? { tail: s.tail } : {});
    if ((f === 'LET' || f === 'LET*') && Array.isArray(args[0]))
      return [f, args[0].map((b) => (Array.isArray(b) ? [b[0], go(b[1])] : b)), ...args.slice(1).map(go)];
    if (f === 'COND') return [f, ...args.map((cl) => (Array.isArray(cl) ? cl.map(go) : cl))];
    if (f === 'CASE') return [f, go(args[0]), ...args.slice(1).map((cl) => (Array.isArray(cl) ? [cl[0], ...cl.slice(1).map(go)] : cl))];
    return keep([f, ...args.map(go)]);
  }

  /** An MM0 name for a user declaration: base theory names are avoided by adding `_`. */
  freshName(n, kind) {
    const isBase = kind === 'term' ? (x) => this.env.hasTerm(x) && this.env.termId(x) < this.baseTerms
      : (x) => this.env.hasThm(x) && this.env.thmId(x) < this.baseThms;
    const baseThm = (x) => this.env.hasThm(x) && this.env.thmId(x) < this.baseThms;
    const baseTerm = (x) => this.env.hasTerm(x) && this.env.termId(x) < this.baseTerms;
    // a function F also declares F_fn, F_def, Feqd, F_TYPE, ...
    const taken = (x) => isBase(x) || (kind === 'term' && (baseTerm(`${x}_fn`) || [`${x}_def`, `${x}eqd`, `${x}_fn_eq`, `${x}_TYPE`, `${x}_bool`].some(baseThm)));
    while (taken(n)) n += '_';
    return n;
  }

  /** Record a warning, with the source span (relative to the event) when known. */
  warn(message, span) {
    if (!this.warnings) return;
    if (this.warnings.some((w) => w.message === message && w.span?.[0] === span?.[0])) return;
    this.warnings.push({ message, span: span ? [...span] : null });
  }

  /** Core form of a quoted constant. */
  quote(x) { return this.L.quote(this, x); }

  /**
   * Each literal atom gets a named definition (`def Q_NIL: obj = PACK ...`), so
   * that statements stay readable. The simplifier opens these definitions.
   */
  atomDef(name, core, prefix = 'Q_') {
    const id = `${prefix}${/^[A-Z0-9_-]+$/.test(name) ? mm0Name(name) : [...name].map((ch) => ch.codePointAt(0).toString(16)).join('_')}`;
    if (!this.env.hasTerm(id)) {
      const saved = this.c;
      const c = (this.c = new Ctx(this.env));
      try { this.env.addDef(id, c, this.trans(core, new Map())); } finally { this.c = saved; }
      this.fns.set(`'${name}`, { kind: 'def', name: `'${name}`, mm0: id, formals: [] });
    }
    return id;
  }

  /** Replace literal-atom definitions in a template by their bodies. */
  expandAtoms(n) {
    if (!('t' in n)) return n;
    const term = this.env.terms[n.t];
    if (term.isDef && n.args.length === 0 && this.fnOf(term.name)?.name?.startsWith("'")) return this.expandAtoms(term.body);
    return { t: n.t, args: n.args.map((a) => this.expandAtoms(a)) };
  }

  /** Recognize an explicit value and print it in surface syntax (or null). */
  constStr(e) { return this.L.constStr(this, e); }
  /** Is e an atomic constant in normal form (numeral, symbol, string, character)? (cached: terms are shared) */
  isConst(e) {
    let v = constMemo.get(e);
    // not CONS: a list constant can still be rewritten by the context (to a variable)
    if (v === undefined) { v = e.k === 'a' && e.args.length > 0 && this.tname(e) !== 'CONS' && this.constStr(e) !== null; constMemo.set(e, v); }
    return v;
  }

  /** Translate a core form; `vars` maps names to expressions, `self` builds self calls. */
  trans(core, vars, self = null) {
    const c = this.c;
    const go = (x) => {
      if (x.v) return vars.get(x.v);
      if (x.self) return self(x.self.map(go));
      return c.app(x.app, ...x.args.map(go));
    };
    return go(core);
  }

  tuple(es) {
    let e = es[es.length - 1];
    for (let i = es.length - 2; i >= 0; i--) e = this.c.app('CONS', es[i], e);
    return e;
  }
  proj(x, i, n) {
    let e = x;
    for (let j = 0; j < i; j++) e = this.c.app('CDR', e);
    return i < n - 1 ? this.c.app('CAR', e) : e;
  }

  /** Free variables of a term, in order of appearance (understands let, cond, case, backquote). */
  freeVars(s, acc = [], bound = new Set()) {
    const fv = (x, b = bound) => this.freeVars(x, acc, b);
    if (typeof s === 'string') {
      if (!this.L.constSyms.includes(s) && !s.startsWith(':') && !this.consts.has(s) && !bound.has(s) && !acc.includes(s)) acc.push(s);
      return acc;
    }
    if (!Array.isArray(s) || !s.length) return acc;
    const [f, ...args] = s;
    if (f === 'QUOTE') return acc;
    if (f === 'QUASIQUOTE') {
      const q = (x) => { if (!Array.isArray(x)) return; if (x[0] === 'UNQUOTE' || x[0] === 'UNQUOTE-SPLICING') fv(x[1]); else { x.forEach(q); if (x.tail) q(x.tail); } };
      q(args[0]);
      return acc;
    }
    if ((f === 'LET' || f === 'LET*') && Array.isArray(args[0])) {
      const inner = new Set(bound);
      for (const b of args[0]) if (Array.isArray(b)) { fv(b[1], f === 'LET' ? bound : inner); inner.add(b[0]); }
      fv(args[1], inner);
      return acc;
    }
    if (f === 'COND') { args.forEach((cl) => Array.isArray(cl) && cl.forEach((x) => fv(x))); return acc; }
    if (f === 'CASE') { fv(args[0]); args.slice(1).forEach((cl) => Array.isArray(cl) && fv(cl[1])); return acc; }
    args.forEach((a) => fv(a));
    return acc;
  }

  // -------------------------------------------------------------------------
  // Printing MM0 expressions back in Nqthm syntax

  nq(e) {
    if (e.k === 'v' || e.k === 'd') return e.name;
    const cs = this.constStr(e);
    if (cs !== null) return cs;
    const t = this.env.terms[e.t].name;
    const name = [...this.fns.values()].find((f) => f.mm0 === t)?.name ?? this.L.surfaceName?.[t] ?? t.replace(/_/g, '-');
    return `(${name}${e.args.map((a) => ' ' + this.nq(a)).join('')})`;
  }

  // -------------------------------------------------------------------------
  // Congruence: prove `G -> e = e'` (or `G -> (e <-> e')` for wffs) given
  // rewrites of some subterms. `rw(x)` returns {to, pf} or null.

  congr(G, e, rw) {
    const r = rw(e);
    if (r) return r;
    if (e.k !== 'a' || e.args.length === 0) return null;
    const term = this.env.terms[e.t];
    if (term.name === 'al') {
      // under a binder: G -> (A. x a <-> A. x b) from G -> (a <-> b), x not in G
      const [x, body] = e.args, r = this.congr(G, body, rw);
      if (!r) return null;
      const iff = this.use('iald', [r.pf], { x });
      return { to: this.c.app('al', x, r.to), pf: this.use('syl', [this.use('aleq', [], { x, a: body, b: r.to }), iff]) };
    }
    if (term.args.some((a) => a.bound)) return null;
    const subs = e.args.map((a) => this.congr(G, a, rw));
    if (subs.every((x) => !x)) return null;
    const hyps = e.args.map((a, i) => subs[i]?.pf ?? this.refl(G, a));
    const to = this.c.app(e.t, ...e.args.map((a, i) => subs[i]?.to ?? a));
    const lemma = { im: 'imeqd', an: 'aneqd', not: 'noteqd', iff: 'bieqd', eq: 'eqeqd', ne: 'neeqd' }[term.name] ?? `${term.name}eqd`;
    return { to, pf: this.use(lemma, hyps) };
  }
  refl(G, a) {
    if (a.sort === this.obj) return this.eqidd(G, a);
    if (a.sort === this.wff) return this.use('biidd', [], { a: G, b: a });
    return this.use('feqidd', [], { G, f: a });
  }
  // -------------------------------------------------------------------------
  // Type reasoning

  tname(e) { return e.k === 'a' ? this.env.terms[e.t].name : null; }
  fnOf(name) { return [...this.fns.values()].find((f) => f.mm0 === name) ?? null; }

  /** An unconditional proof of `e = T \/ e = F`, or null. */
  boolProof(e) {
    const n = this.tname(e);
    if (!n) return null;
    if (n === this.L.T) return this.use('bool_TRUE');
    if (n === this.L.F) return this.use('bool_FALSE');
    if (n === 'EQUAL') return this.use('bool_EQUAL', [], { a: e.args[0], b: e.args[1] });
    const bl = this.L.boolLemma[n] ?? this.L.boolLemma2?.[n];
    if (bl) return this.use(bl, [], Object.fromEntries(e.args.map((a, i) => ['ab'[i], a])));
    if (n === 'IF') {
      const pb = this.boolProof(e.args[1]), pc = pb && this.boolProof(e.args[2]);
      return pc ? this.use('bool_IF', [pb, pc], { a: e.args[0] }) : null;
    }
    if (this.L.openable.has(n) && n !== 'FIX') {
      const p = this.boolProof(this.env.unfold(this.c, e));
      return p ? this.env.conv(this.c.app('or', this.c.app('eq', e, this.T), this.c.app('eq', e, this.F)), p) : null;
    }
    const fn = this.fnOf(n);
    if (fn?.type === 'bool') return this.use(fn.boolThm, [], Object.fromEntries(fn.formals.map((x, i) => [x, e.args[i]])));
    // a non-recursive def whose body is Boolean
    if (fn?.kind === 'def' && !(this._boolDepth > 8)) {
      this._boolDepth = (this._boolDepth ?? 0) + 1;
      try {
        const p = this.boolProof(this.env.unfold(this.c, e));
        if (p) return this.env.conv(this.c.app('or', this.c.app('eq', e, this.T), this.c.app('eq', e, this.F)), p);
      } finally { this._boolDepth--; }
    }
    // a theorem (booleanp (f ..)) of the user's
    const tr = this.env.termIds.has('BOOLEANP') && this.env.hasThm('booleanp_bool') ? this.typeRule('BOOLEANP', e) : null;
    if (tr) return this.use('booleanp_bool', [this.use(tr.thm, [], {}, this.c.app('holds', this.c.app('BOOLEANP', e)))]);
    return null;
  }

  /** An unconditional proof that e is a number (`NUMBERP e = T` in Nqthm), or null. */
  numProof(e) {
    const r = this.L.numProof?.(this, e);
    if (r !== undefined) return r;
    const fn = this.fnOf(this.tname(e));
    if (fn?.type === 'num' && this.L.numRec) {
      const T = this.c.app('tru');
      const inst = this.use(fn.typeThm, [], Object.fromEntries(fn.formals.map((x, i) => [x, e.args[i]])));
      return this.use('trud', [this.use('hd_bool', [this.use(this.L.boolLemma[this.L.numRec], [], { a: e }), this.a1i(inst, T)])]);
    }
    return null;
  }

  /** The type (recognizer name) of a constructor term, or a pseudo-shell, or null. */
  shellOf(e) { return this.L.shellOf(this, e); }
  /** `R e = T` for a constructor term e of the type recognized by R. */
  recTrue(R, e) { return this.L.recTrue(this, R, e); }
  /** `R e = F` for a constructor term e not of the type recognized by R. */
  recFalse(R, e) { return this.L.recFalse(this, R, e); }
  /** An unconditional proof of `a != b` for distinct constructor terms, or null. */
  diff(a, b) { return a === b ? null : this.L.diff(this, a, b); }

  /** Lift an IF out of an argument: f(.. (IF a b c) ..) = IF a (f .. b ..) (f .. c ..). */
  liftIf(cx, e) {
    const n = this.tname(e);
    const i = e.args.findIndex((x, j) => x.sort === this.obj && this.tname(x) === 'IF' && (n !== 'IF' || j === 0));
    if (i < 0) return null;
    const [a, b, c] = e.args[i].args;
    const ha = this.c.app('holds', a);
    const branch = (val, ctx, lemma, hfact) => {
      const eqIf = this.use(lemma, [hfact], { b, c });
      const r = this.congr(ctx.G, e, (x) => (x === e.args[i] ? { to: val, pf: eqIf } : null));
      return r;
    };
    const cxT = cx.extend(ha), cxF = cx.extend(this.c.app('not', ha));
    const rT = branch(b, cxT, 'IF_hd', cxT.facts.at(-1).pf), rF = branch(c, cxF, 'IF_nhd', cxF.facts.at(-1).pf);
    const to = this.c.app('IF', a, rT.to, rF.to);
    const pT = this.use('eqtr4d', [rT.pf, this.use('IF_hd', [cxT.facts.at(-1).pf], { b: rT.to, c: rF.to })]);
    const pF = this.use('eqtr4d', [rF.pf, this.use('IF_nhd', [cxF.facts.at(-1).pf], { b: rT.to, c: rF.to })]);
    return { to, pf: this.use('casesd', [this.use('exp', [pT]), this.use('exp', [pF])]) };
  }

  /** Extend the context with hypothesis `f`, adding the facts that follow from it. */
  assume(cx, f) {
    if (prof) { prof.assume++; const k = this.nq(f).slice(0, 160); prof.as[k] = (prof.as[k] ?? 0) + 1; }
    const cx2 = cx.extend(f);
    return this.fireIHs(this.complete(this.saturate(cx2, cx2.facts.at(-1))), f);
  }

  /**
   * Induction hypotheses (IMPLIES h c) whose hypothesis was not decided when
   * they were added: once the context has grown (e.g. by the goal's own
   * hypotheses), try to discharge h, and add c.
   */
  fireIHs(cx, f) {
    if (!this.ihConcls?.size) return cx;
    // (not from inside the discharge of an induction hypothesis's hypothesis: every
    // split made there would try them all again, in every nested context)
    if (this._firing) return cx;
    cx = this.resimpIHs(cx, f);
    // the new fact is one of the goal's hypotheses, or literally a conjunct of an
    // induction hypothesis's hypothesis
    if (!this.goalHyps?.has(f) && !this.ihHypConj(cx, f)) return cx;
    // only hypotheses that share a function symbol with the new fact f
    const syms = (x, out = new Set()) => { if (x.k === 'a' && x.args.length) { out.add(x.t); x.args.forEach((y) => syms(y, out)); } return out; };
    const skip = new Set(['holds', 'not', 'IF', 'NOT', 'AND', 'EQUAL'].map((n) => this.env.termIds.get(n)));
    const fs = [...syms(f)].filter((x) => !skip.has(x));
    if (!fs.length) return cx;
    for (const fct of cx.facts) {
      if (!this.ihConcls.has(fct.concl)) continue;
      const t = fct.concl.args[0], tn = this.tname(t);
      if (tn !== 'IMPLIES' && !(tn === 'IF' && this.isT(t.args[2]))) continue;
      const [h, concl] = t.args;
      if (cx.find(this.c.app('holds', concl))) continue;
      const hs = syms(h);
      if (!fs.some((x) => hs.has(x))) continue;
      let hp;
      this._firing = true;
      try { hp = this.discharge(cx, h, {}, 0); } finally { this._firing = false; }
      if (!hp) continue;
      cx = cx.withFact(this.c.app('holds', concl), this.use(tn === 'IMPLIES' ? 'IMPLIES_mp' : 'IF_mp', [fct.pf, hp]));
      const fired = cx.facts.at(-1);
      cx = this.saturate(cx, fired);
      // and simplified in this context, so that its equation matches the goal's terms
      const rs = this.simp(cx, concl);
      if (rs && !cx.find(this.c.app('holds', rs.to))) {
        cx = cx.withFact(this.c.app('holds', rs.to), this.use('mpbid', [this.use('holdseqd', [rs.pf]), fired.pf]));
        cx = this.saturate(cx, cx.facts.at(-1));
      }
    }
    return cx;
  }

  /** Is t an equation, possibly under implications (IMPLIES h t) or (IF h t T)? */
  eqShaped(t) {
    const n = this.tname(t);
    if (n === 'EQUAL') return true;
    if (n === 'IMPLIES' || (n === 'IF' && this.isT(t.args[2]))) return this.eqShaped(t.args[1]);
    return false;
  }

  /** Is f (holds a) a conjunct of the hypothesis of an induction hypothesis (IMPLIES h c) in cx? */
  ihHypConj(cx, f) {
    if (this.tname(f) !== 'holds') return false;
    const a = f.args[0];
    const has = (h) => h === a || ((this.tname(h) === 'AND' || (this.tname(h) === 'IF' && this.isF(h.args[2]))) && (has(h.args[0]) || has(h.args[1])));
    // (IMPLIES h c), or (IF h c T), possibly nested in c
    const inHyps = (t) => (this.tname(t) === 'IMPLIES' || (this.tname(t) === 'IF' && this.isT(t.args[2]))) && (has(t.args[0]) || inHyps(t.args[1]));
    return cx.facts.some((x) => this.ihConcls.has(x.concl) && this.tname(x.concl) === 'holds' && inHyps(x.concl.args[0]));
  }

  /**
   * An induction hypothesis simplified before a case split (e.g. one with
   * (nfix j) in it, when the goal splits on (integerp j)) is simplified again
   * once that test is assumed: only hypotheses with an IF on exactly the
   * assumed atom, and not from inside such a re-simplification.
   */
  resimpIHs(cx, f) {
    if (this._resimp) return cx;
    const atom = this.tname(f) === 'holds' ? f.args[0] : this.tname(f) === 'not' && this.tname(f.args[0]) === 'holds' ? f.args[0].args[0] : null;
    if (!atom || atom.k !== 'a') return cx;
    const ifId = this.env.termIds.get('IF');
    // (an assumed equation between a variable and a term: also the hypotheses that
    // mention the variable, which the goal's terms no longer do)
    const eqVar = this.tname(f) === 'holds' && this.tname(atom) === 'EQUAL' ? atom.args.find((y, k) => y.k !== 'a' && !occursIn(y, atom.args[1 - k])) : null;
    const hasIf0 = (x) => (eqVar && occursIn(eqVar, x)) || (x.k === 'a' && ((x.t === ifId && x.args[0] === atom) || x.args.some(hasIf0)));
    // or the fact is about the atom's arguments (or terms they are CAR/CDR of), so
    // that a call in it may open now: (consp (cdr x)) for a fact about (cdr x)
    // (one CAR/CDR step from a compound term of the fact)
    const about = (a, x) => occursIn(a, x) || this.isConst(a) || ((this.tname(a) === 'CAR' || this.tname(a) === 'CDR') && a.args[0].k === 'a' && occursIn(a.args[0], x));
    const hasIf = (x) => hasIf0(x) || (this.L.resimpAbout !== false && atom.args.length > 0 && atom.args.every((a) => about(a, x)) && atom.args.some((a) => a.k === 'a'));
    this._resimp = true;
    try {
      for (const fct of [...cx.facts]) {
        if (!this.ihConcls.has(fct.concl) || this.tname(fct.concl) !== 'holds' || !hasIf(fct.concl)) continue;
        // a conditional equation keeps the IFs in its sides (so that it still rewrites)
        const u = fct.concl.args[0], cond = this.tname(u) === 'IMPLIES' || (this.tname(u) === 'IF' && this.isT(u.args[2]));
        const rs = this.simp(cx, u, this.L.ihNoLift && cond && this.eqShaped(u) ? { noLift: true } : {});
        if (!rs || rs.to === fct.concl.args[0]) continue;
        const nc = this.c.app('holds', rs.to);
        if (cx.find(nc)) continue;
        const npf = this.use('mpbid', [this.use('holdseqd', [rs.pf]), fct.pf]);
        cx = cx.withFact(nc, npf); // (not itself re-simplified later: the original is)
        cx = this.saturate(cx, cx.facts.at(-1));
        if (hasIf0(fct.concl) && this.tname(rs.to) === 'EQUAL' && !occursIn(rs.to.args[0], rs.to.args[1])) { const eqp = this.use('holds_EQUAL', [npf]); cx = cx.withFact(eqp.concl.args[1], eqp); }
      }
    } finally { this._resimp = false; }
    return cx;
  }

  /**
   * Ground completion of the context's equations (the closure congruence
   * closure would compute): each equation's sides are normalised by the other
   * equations, and a changed equation is added, so that e.g. `(len x) = 3`
   * and `x = y` also give `(len y) = 3`.
   */
  complete(cx) {
    const eqId = this.env.termIds.get('eq');
    const isEq = (x) => x.concl.k === 'a' && x.concl.t === eqId && x.concl.args[0].sort === this.obj;
    const occurs = (x, y) => x === y || (y.k === 'a' && y.args.some((z) => occurs(x, z)));
    const size = (t, n = 0) => (n > 400 ? n : t.k === 'a' ? t.args.reduce((m, a) => size(a, m), n + 1) : n + 1);
    for (let round = 0; round < 4; round++) {
      const E = cx.facts.filter(isEq);
      if (E.length < 2) return cx;
      const have = new Set(E.map((x) => x.concl));
      let added = false;
      for (const f of E) {
        const [l, r] = f.concl.args;
        const nl = this.eqNorm(cx.G, l, E, f);
        if (!nl) continue;
        const nr = this.eqNorm(cx.G, r, E, null);
        const L = nl.to, R = nr ? nr.to : r;
        if (L === R || this.L.samePoly?.(this, L, R)) continue;
        // G -> L = R
        let pf = this.use('eqtrd', [this.use('eqcomd', [nl.pf]), nr ? this.use('eqtrd', [f.pf, nr.pf]) : f.pf]);
        let lhs = L, rhs = R;
        // orient like saturate: not towards a constant, and never into a term containing the lhs
        const isConst = (x) => this.constStr(x) !== null;
        if ((isConst(L) && !isConst(R)) || occurs(L, R) || (!isConst(R) && !occurs(R, L) && size(R) > size(L) && R.k === 'a' && L.k === 'a')) {
          if (occurs(R, L)) continue;
          pf = this.use('eqcomd', [pf]); lhs = R; rhs = L;
        }
        // never rewrite a constant (two different constants: a contradictory case)
        if (isConst(lhs)) continue;
        const concl = this.c.app('eq', lhs, rhs);
        if (have.has(concl) || have.has(this.c.app('eq', rhs, lhs))) continue;
        have.add(concl);
        cx = cx.withFact(concl, pf);
        added = true;
      }
      if (!added) break;
    }
    return cx;
  }
  /** `G -> t = t'` rewriting t with the equations E (except `skip`) to a normal form; null if t is irreducible. */
  eqNorm(G, t, E, skip) {
    const byLhs = new Map();
    for (const x of E) if (x !== skip && !byLhs.has(x.concl.args[0])) byLhs.set(x.concl.args[0], x);
    let cur = null;
    for (let i = 0; i < 12; i++) {
      const at = cur ? cur.to : t;
      const r = this.congr(G, at, (y) => { const x = byLhs.get(y); return x ? { to: x.concl.args[1], pf: x.pf } : null; });
      if (!r) return cur;
      cur = cur ? { to: r.to, pf: this.use('eqtrd', [cur.pf, r.pf]) } : r;
    }
    return null; // not terminating: give up
  }
  /** Add consequences of a new fact: equations, and modus ponens with IMPLIES/IF facts. */
  saturate(cx, fact, depth = 0) {
    if (depth > 6) return cx;
    const c = this.c, f = fact.concl;
    const derived = [], structural = new Set();
    const holdsOf = (x) => (this.tname(x) === 'holds' ? x.args[0] : null);
    const notHoldsOf = (x) => (this.tname(x) === 'not' ? holdsOf(x.args[0]) : null);
    const t = holdsOf(f), nt = notHoldsOf(f);
    // facts about non-recursive definitions: also record the unfolded form
    const ut = t ?? nt;
    if (ut && this.L.openable.has(this.tname(ut))) {
      const u = this.env.unfold(c, ut);
      const tgt = t ? c.app('holds', u) : c.app('not', c.app('holds', u));
      derived.push(this.env.conv(c.app('im', cx.G, tgt), fact.pf));
    }
    if (t) {
      // a type recognizer as a fact: its definition too, so the types of the
      // parts follow once the shape is known ((p xs) and (consp xs) give (p (cdr xs)))
      if (this.looseOpen?.size && t.k === 'a') {
        const rf = this.fnOfMM0(this.tname(t));
        if (rf?.kind === 'rec' && this.looseOpen.has(rf.name) && rf.defThm) {
          const sub = {};
          rf.formals.forEach((x, i) => { sub[x] = t.args[i]; });
          const eqn = this.use(rf.defThm, [], sub);
          derived.push(this.use('mpbid', [this.use('holdseqd', [this.a1i(eqn, cx.G)]), fact.pf]));
        }
      }
      if (this.tname(t) === 'EQUAL') {
        const [a, b] = t.args;
        const eqp = this.use('holds_EQUAL', [fact.pf]);
        const isConst = (x) => this.constStr(x) !== null;
        const occurs = (x, y) => x === y || (y.k === 'a' && y.args.some((z) => occurs(x, z)));
        if (a !== b && !(isConst(a) && isConst(b))) {
          if (isConst(a) && !isConst(b)) { if (!occurs(b, a)) derived.push(this.use('eqcomd', [eqp])); }
          else if (!occurs(a, b)) derived.push(eqp); // left to right
          else if (!occurs(b, a)) derived.push(this.use('eqcomd', [eqp]));
        }
        // conses are equal exactly when their cars and their cdrs are
        if (this.tname(a) === 'CONS' && this.tname(b) === 'CONS' && this.env.hasThm('CAR_CONSe')) {
          for (const [acc, ax, i] of [['CAReqd', 'CAR_CONSe', 0], ['CDReqd', 'CDR_CONSe', 1]]) {
            const e1 = this.use(acc, [eqp]);
            const l = this.a1i(this.use(ax, [], { a: a.args[0], b: a.args[1] }), cx.G);
            const r = this.a1i(this.use(ax, [], { a: b.args[0], b: b.args[1] }), cx.G);
            if (a.args[i] !== b.args[i]) derived.push(this.use('eq_holds', [this.use('eqtr3d', [l, this.use('eqtrd', [e1, r])])]));
          }
        }
      }
      for (const g of cx.facts) {
        const u = holdsOf(g.concl);
        if (!u || u.args?.[0] !== t) continue;
        if (this.tname(u) === 'IMPLIES') derived.push(this.use('IMPLIES_mp', [g.pf, fact.pf]));
        if (this.tname(u) === 'IF') derived.push(this.use('IF_mp', [g.pf, fact.pf]));
      }
      const tn = this.tname(t);
      // (if a F T), i.e. (not a): a does not hold
      if (tn === 'IF' && this.isF(t.args[1]) && this.isT(t.args[2]))
        derived.push(this.env.conv(c.app('im', cx.G, c.app('not', c.app('holds', t.args[0]))), this.use('NOT_hd', [this.env.conv(c.app('im', cx.G, c.app('holds', c.app('NOT', t.args[0]))), fact.pf)])));
      // (if a nil b), i.e. (and (not a) b): a does not hold, and b does
      if (tn === 'IF' && this.L.andElim && this.isF(t.args[1]) && !this.isT(t.args[2]) && !this.isF(t.args[2])) {
        const [a, , b] = t.args, ha = c.app('holds', a), nha = c.app('not', ha);
        const G = cx.G, Ga = c.app('an', G, ha);
        // assuming a: the IF is nil, and nil does not hold
        const eq = this.use('IF_hd', [this.use('anr', [], { a: G, b: ha })], { b: this.F, c: b });
        const hN = this.use('mpbid', [this.use('holdseqd', [eq]), this.use('anwl', [fact.pf], { b: ha })]);
        const NN = c.app('eq', this.F, this.F);
        const notNN = this.env.conv(c.app('im', Ga, c.app('not', NN)), hN);
        const no = this.use('sylc', [this.use('absurd', [], { a: NN, b: nha }), notNN, this.a1i(this.use('eqid', [], { a: this.F }), Ga)]);
        const pNa = this.use('casesd', [this.use('exp', [no]), this.use('exp', [this.use('anr', [], { a: G, b: nha })])]);
        const pb = this.use('IF_nmp', [fact.pf, pNa]);
        derived.push(pNa, pb); structural.add(pNa); structural.add(pb);
      }
      // (if a b nil), i.e. (and a b): both a and b hold
      if (tn === 'IF' && this.L.andElim && this.isF(t.args[2])) {
        // (splitting a conjunction does not count toward the depth: a long AND chain
        // of hypotheses is taken apart completely)
        const l = this.use('IF_and_l', [fact.pf]), r = this.use('IF_and_r', [fact.pf]);
        derived.push(l, r); structural.add(l); structural.add(r);
      }
      if (tn === 'IMPLIES' || tn === 'IF') {
        const h = cx.find(c.app('holds', t.args[0]));
        if (h) derived.push(this.use(tn === 'IMPLIES' ? 'IMPLIES_mp' : 'IF_mp', [fact.pf, h]));
        const nh = tn === 'IF' && cx.find(c.app('not', c.app('holds', t.args[0])));
        if (nh) derived.push(this.use('IF_nmp', [fact.pf, nh]));
      }
    } else if (nt) {
      // (not a) does not hold: a holds
      if (this.tname(nt) === 'IF' && this.isF(nt.args[1]) && this.isT(nt.args[2]))
        derived.push(this.use('NOT_nhd', [this.env.conv(c.app('im', cx.G, c.app('not', c.app('holds', c.app('NOT', nt.args[0])))), fact.pf)]));
      for (const g of cx.facts) {
        const u = holdsOf(g.concl);
        if (u && this.tname(u) === 'IF' && u.args[0] === nt) derived.push(this.use('IF_nmp', [g.pf, fact.pf]));
      }
      // (IF a b T) does not hold: a holds and b does not; (IF a T c): neither a nor c
      if (this.tname(nt) === 'IF' && this.env.hasThm('IF_nh_c') && !this.isF(nt.args[1])) {
        const [a, b, cc] = nt.args;
        const holdsT = () => this.use('trud', [this.use('holds_eqT', [this.eqidd(c.app('tru'), this.T)])]);
        if (this.isT(cc)) {
          const ha = this.use('IF_nh_c', [holdsT(), fact.pf]);
          derived.push(ha, this.use('nhd_eq', [this.use('IF_hd', [ha], { b, c: cc }), fact.pf]));
        } else if (this.isT(b)) {
          const na = this.use('IF_nh_b', [holdsT(), fact.pf]);
          derived.push(na, this.use('nhd_eq', [this.use('IF_nhd', [na], { b, c: cc }), fact.pf]));
        }
      }
    }
    // facts the logic derives (e.g. ACL2: x = 0 from (<= x 0) and (<= 0 x))
    if (this.L.derive) derived.push(...this.L.derive(this, cx, f, fact.pf));
    for (const d of derived) {
      const dc = d.concl.args[1];
      if (cx.facts.some((x) => x.concl === dc)) continue;
      // do not add an equation whose reverse is already a rewrite
      if (this.tname(dc) === 'eq' && cx.facts.some((x) => this.tname(x.concl) === 'eq' && x.concl.args[0] === dc.args[1] && x.concl.args[1] === dc.args[0])) continue;
      cx = cx.withFact(dc, d);
      cx = this.saturate(cx, cx.facts.at(-1), structural.has(d) ? depth : depth + 1);
    }
    return cx;
  }

  /** Try to prove `G -> holds h` by facts or by simplification to T. */
  discharge(cx, h, opts, depth) {
    const f = cx.find(this.c.app('holds', h));
    if (f) return f;
    // (three levels: a rule's condition may need a rule whose condition needs another)
    if ((opts.discharge ?? 0) >= 3) return null;
    const o2 = { ...opts, discharge: (opts.discharge ?? 0) + 1, ...(this.designB ? { noUserRules: true } : {}) };
    const r = this.simp(cx, h, o2, depth + 1);
    if (r && this.isT(r.to)) return this.use('holds_eqT', [r.pf]);
    // simplified to a fact of the context, as (first-ge a ys) opens to the
    // hypothesis (if (consp ys) ...) it was assumed as
    if (r) { const k = this.knownHolds(cx, r.to); if (k) return this.use('mpbird', [this.use('holdseqd', [r.pf]), k]); }
    // a hypothesis is a propositional position: as the test of (IF h T NIL), an
    // IFF rule can rewrite it
    const h2 = r ? r.to : h;
    if (h2.k === 'a' && this.rulesFor(h2.t).some((x) => x.iff)) {
      const w = this.c.app('IF', h, this.T, this.F);
      const rw = this.simp(cx, w, o2, depth + 1);
      if (rw && this.isT(rw.to)) return this.use('IF_and_l', [this.use('holds_eqT', [rw.pf])]);
    }
    return null;
  }

  /** `G -> e(x) = e(t)` where G is `x = t` (for a variable x). */
  substEq(x, t, e) {
    const G = this.c.app('eq', x, t);
    const r = this.congr(G, e, (y) => (y === x ? { to: t, pf: this.use('id', [], { a: G }) } : null));
    return r ?? { to: e, pf: this.refl(G, e) };
  }

  // -------------------------------------------------------------------------
  // The simplifier: returns {to, pf: cx.G -> e = to} or null.

  /**
   * Memoized per context (whose facts never change) and options: a result is a
   * proof of `cx.G -> e = to`, whoever asks.
   */
  simp(cx, e, opts = {}, depth = 0) {
    if (e.k !== 'a') return this.simp1(cx, e, opts, depth);
    // a constant in normal form (a numeral, symbol, string, list of them) does not simplify
    if (this.isConst(e)) return null;
    let ok = optKeys.get(opts);
    if (ok === undefined) optKeys.set(opts, (ok = JSON.stringify(opts)));
    const byOpts = (cx._simp ??= new Map());
    let m = byOpts.get(ok);
    if (!m) byOpts.set(ok, (m = new Map()));
    if (m.has(e)) return m.get(e);
    const r = this.simp1(cx, e, opts, depth);
    m.set(e, r);
    return r;
  }

  simp1(cx, e, opts, depth) {
    // a best-effort proof (a type lemma) gives up after its budget of steps
    if (this.stepBudget != null && --this.stepBudget < 0) fail('the proof took too many steps');
    if (prof) { prof.simp1++; if (e.k === 'a') { const n = this.env.terms[e.t].name; prof.by[n] = (prof.by[n] ?? 0) + 1; } }
    if (depth > (process.env.DEEP ? +process.env.DEEP : 1960) && typeof process !== 'undefined' && process.env?.NQTHM_DEBUG) console.error('[deep]', depth, this.nq(e).slice(0, 200), 'facts:', cx.facts.filter((f) => this.tname(f.concl) === 'eq').map((f) => this.env.show(f.concl)).join(' ; '));
    if (depth > 2000) this.loopFail();
    if (e.k !== 'a') {
      // variables: rewrite with equality facts
      for (const f of cx.facts) if (this.tname(f.concl) === 'eq' && f.concl.args[0] === e) return { to: f.concl.args[1], pf: f.pf };
      // a variable that does not hold is the false constant
      const nh = e.sort === this.obj && cx.find(this.c.app('not', this.c.app('holds', e)));
      if (nh) return { to: this.F, pf: this.use('nhd_F', [nh]) };
      return null;
    }
    const name = this.env.terms[e.t].name;
    // rules applied before the arguments are rewritten (which could destroy their pattern)
    if (!opts.projOnly) for (const rn of this.L.preRules ?? []) {
      const thm = this.env.thms[this.env.thmId(rn)];
      const [lhs, rhs] = thm.concl.args;
      const subst = [];
      if (!matchE(lhs, e, subst)) continue;
      const to = this.c.inst(rhs, subst);
      const pf = this.a1i(this.use(rn, [], {}, this.c.app('eq', e, to)), cx.G);
      const r2 = this.simp(cx, to, opts, depth + 1);
      return { to: r2 ? r2.to : to, pf: this.eqtrd(pf, r2?.pf) };
    }
    let r = null;
    // (implies h c), (and a b): open them first, so that c (b) is simplified
    // assuming h (a), as the branch of an IF
    if (this.L.connFirst?.has(name) && !opts.projOnly && this.L.openable.has(name)) {
      const u = this.env.unfold(this.c, e);
      const pf = this.a1i(this.env.conv(this.c.app('eq', e, u), this.use('eqid', [], { a: u })), cx.G);
      const r2 = this.simp(cx, u, opts, depth + 1);
      return { to: r2 ? r2.to : u, pf: this.eqtrd(pf, r2?.pf) };
    }
    // :expand hints: the call as written in the hint is opened, whatever its tests
    if (this.expandSet?.has(e) && !opts.projOnly) {
      const fn = this.fnOfMM0(name);
      if (fn?.kind === 'rec') {
        const eqn = this.use(fn.defThm, [], Object.fromEntries(fn.formals.map((x, i) => [x, e.args[i]])));
        const body = eqn.concl.args[1];
        const r2 = this.simp(cx, body, opts, depth + 1);
        return { to: r2 ? r2.to : body, pf: this.eqtrd(this.a1i(eqn, cx.G), r2?.pf) };
      }
    }
    // a rule whose left side has a call of a non-recursive def in an argument
    // is tried before the arguments are rewritten, since rewriting opens that call
    if (this.rulesBeforeOpen && !opts.projOnly && name !== 'IF') {
      const outer = this.rulesFor(e.t).filter((rule) => rule.outer && !(rule.name && this.disabled.has(rule.name)));
      for (const rule of outer) {
        const r0 = this.applyRule(cx, e, rule, opts);
        if (r0) { const r2 = this.simp(cx, r0.to, opts, depth + 1); return { to: r2 ? r2.to : r0.to, pf: this.eqtrd(r0.pf, r2?.pf) }; }
      }
      // the arguments rewritten with those defs kept closed, then the rules again:
      // (decode (encode xs)) becomes (decode (push h (encode t))), where
      // decode-push applies, rather than push opened
      const keep = [...new Set(outer.flatMap((rule) => rule.outerDefs))].filter((n) => !opts.keep?.includes(n)).sort();
      if (keep.length) {
        const o2 = { ...opts, keep: [...(opts.keep ?? []), ...keep].sort() };
        const subs = e.args.map((a) => (a.sort === this.obj ? this.simp(cx, a, o2, depth + 1) : null));
        if (subs.some((x) => x)) {
          const e2 = this.c.app(e.t, ...e.args.map((a, i) => subs[i]?.to ?? a));
          const pa = this.use(`${name}eqd`, e.args.map((a, i) => subs[i]?.pf ?? this.refl(cx.G, a)));
          for (const rule of outer) {
            const r0 = this.applyRule(cx, e2, rule, opts);
            if (r0) { const r2 = this.simp(cx, r0.to, opts, depth + 1); return { to: r2 ? r2.to : r0.to, pf: this.eqtrd(this.eqtrd(pa, r0.pf), r2?.pf) }; }
          }
        }
      }
    }
    if (name === 'IF' && !opts.projOnly) r = this.simpIf(cx, e, opts, depth);
    else {
      const subs = e.args.map((a) => (a.sort === this.obj ? this.simp(cx, a, opts, depth + 1) : null));
      if (subs.some((x) => x)) {
        const hyps = e.args.map((a, i) => subs[i]?.pf ?? this.refl(cx.G, a));
        r = { to: this.c.app(e.t, ...e.args.map((a, i) => subs[i]?.to ?? a)), pf: this.use(`${name}eqd`, hyps) };
      }
    }
    const cur = r ? r.to : e;
    const budget0 = this.openBudget;
    const step = this.root(cx, cur, opts);
    if (!step) return r;
    let opts2 = opts;
    if (step.opened) {
      // limit nested openings of the same recursive function
      const ground = (x) => x.k === 'a' && x.args.every(ground);
      const cnt = (opts.open?.[step.opened] ?? 0) + 1;
      if (cnt > 3 && !ground(cur)) return r;
      opts2 = { ...opts, open: { ...opts.open, [step.opened]: cnt } };
    }
    // Canon's unfolding rule, checked cheaply first: a constructor test in the
    // opened body that guards a recursive call and that the context does not
    // decide (simplified without opening anything) rejects the opening before
    // the body is simplified, which would try to open the calls inside it
    if (step.opened && this.strictOpen && !this.looseOpen?.has(step.opened) && this.undecidedGuard(cx, step.to, this.fns.get(step.opened)?.mm0, opts)) { this.openBudget = budget0; return r; }
    const step2 = this.simp(cx, step.to, opts2, depth + 1);
    const res = { to: step2 ? step2.to : step.to, pf: this.eqtrd(this.eqtrd(r?.pf, step.pf), step2?.pf) };
    // Canon's rule: a def unfolds only when its match picks a single branch, so
    // not when an undecided constructor test still guards one of its own calls
    if (step.opened && this.strictOpen && !this.looseOpen?.has(step.opened) && this.matchOverCall(res.to, this.fns.get(step.opened)?.mm0)) { if (process.env.CANON_DEBUG) console.error("[no-open]", this.nq(cur).slice(0, 200), "=>", this.nq(res.to).slice(0, 400)); this.openBudget = budget0; return r; }
    // ground evaluation: a recursive call on constants, evaluated, is its own lemma
    // (f consts) = value, so that a long computation is a chain of small theorems
    // rather than one proof too big for the checker
    if (step.opened && this.groundLemmas && cx.G === this.groundLemmas.G && cur.args.every((a) => this.constStr(a) !== null) && this.constStr(res.to) !== null) {
      let k = this.groundLemmas.n;
      while (this.env.hasThm(`GROUND_${k}`)) k++;
      this.groundLemmas.n = k + 1;
      this.env.addThm(`GROUND_${k}`, this.c, this.use('trud', [res.pf]), { local: true });
      return { to: res.to, pf: this.a1i(this.use(`GROUND_${k}`), cx.G) };
    }
    return res;
  }

  simpIf(cx, e, opts, depth) {
    const [t, b, c2] = e.args;
    const G = cx.G;
    // decide the test from the facts before rewriting it
    const pos = this.knownHolds(cx, t), neg = cx.find(this.c.app('not', this.c.app('holds', t)));
    const then = (to, pf) => { const r2 = this.simp(cx, to, opts, depth + 1); return r2 ? { to: r2.to, pf: this.eqtrd(pf, r2.pf) } : { to, pf }; };
    if (pos) return then(b, this.use('IF_hd', [pos], { b, c: c2 }));
    if (neg) return then(c2, this.use('IF_nhd', [neg], { b, c: c2 }));
    const rt = this.simp(cx, t, opts, depth + 1);
    const t2 = rt ? rt.to : t;
    let pf0 = rt ? this.use('IFeqd', [rt.pf, this.refl(G, b), this.refl(G, c2)]) : null;
    const e1 = this.c.app('IF', t2, b, c2);
    if (this.isT(t2) || this.isF(t2)) return { to: e1, pf: pf0 }; // root rules finish it
    // a constructor term other than false is true
    if (this.shellOf(t2) && !this.isF(t2)) {
      const d = this.diff(t2, this.F);
      if (d) return then(b, this.eqtrd(pf0, this.use('IF_hd', [this.env.conv(this.c.app('im', G, this.c.app('holds', t2)), this.a1i(d, G))], { b, c: c2 })));
    }
    const pos2 = this.knownHolds(cx, t2), neg2 = cx.find(this.c.app('not', this.c.app('holds', t2)));
    if (pos2) return then(b, this.eqtrd(pf0, this.use('IF_hd', [pos2], { b, c: c2 })));
    if (neg2) return then(c2, this.eqtrd(pf0, this.use('IF_nhd', [neg2], { b, c: c2 })));
    // a propositional equivalence rule (IFF lhs rhs) rewrites the test
    const ir = this.iffStep(cx, t2, opts);
    if (ir) {
      const cong = this.use(this.iffCong(), [], { P: t2, Q: ir.to, B: b, C: c2 });
      const hyp = this.env.conv(this.c.app('im', G, this.c.app('holds', this.c.app('IFF', t2, ir.to))), ir.pf);
      const eq = this.use('holds_EQUAL', [this.use('IMPLIES_mp', [this.a1i(cong, G), hyp])]);
      return then(this.c.app('IF', ir.to, b, c2), this.eqtrd(pf0, eq));
    }
    // deciding a test only: do not split on an undecided one
    if (opts.noSplit) {
      // (the branches simplified without the test, so that an IF true or false in
      // every branch is seen: a branch equal to the test is the simplified test, and
      // the other branch is only simplified when the first came out decided)
      const decidedish = (x) => this.isT(x) || this.isF(x) || x === t2;
      const sb = b === t ? (rt ? { to: t2, pf: rt.pf } : null) : this.simp(cx, b, opts, depth + 1);
      const sc = decidedish(sb ? sb.to : b) ? this.simp(cx, c2, opts, depth + 1) : null;
      if (!rt && !sb && !sc) return null;
      const to = this.c.app('IF', t2, sb ? sb.to : b, sc ? sc.to : c2);
      return { to, pf: this.eqtrd(pf0, this.use('IFeqd', [this.refl(G, t2), sb ? sb.pf : this.refl(G, b), sc ? sc.pf : this.refl(G, c2)])) };
    }
    // rewrite the branches assuming the test
    const ht = this.c.app('holds', t2);
    let cxT = this.assume(cx, ht);
    const cxF = this.assume(cx, this.c.app('not', ht));
    // the test as written, when it was simplified: a hypothesis of the goal (or of an
    // induction hypothesis) is then a fact, and can fire an induction hypothesis
    if (rt && this.ihConcls?.size) {
      const h0 = this.c.app('holds', t);
      if (!cxT.find(h0) && (this.goalHyps?.has(h0) || this.ihHypConj(cxT, h0))) {
        const last = cxT.facts.find((x) => x.concl === ht);
        const eq = this.use('anwl', [rt.pf], { b: ht });
        cxT = this.fireIHs(cxT.withFact(h0, this.use('mpbird', [this.use('holdseqd', [eq]), last.pf])), h0);
      }
    }
    const rb = this.simp(cxT, b, opts, depth + 1), rc = this.simp(cxF, c2, opts, depth + 1);
    const b2 = rb ? rb.to : b, c3 = rc ? rc.to : c2;
    // an arithmetic test whose branch is impossible: the IF is its other branch
    if (b2 !== c3 && this.L.refute && this.isArith(t2)) {
      const dT = this.L.refute(this, cxT, this.c.app('EQUAL', b, c3));
      if (dT) {
        const pf1 = this.use('IF_cong', [this.use('holds_EQUAL', [dT]), rc ? rc.pf : this.refl(cxF.G, c2)]);
        return { to: c3, pf: this.eqtrd(pf0, this.eqtrd(pf1, this.a1i(this.use('IF_same', [], { a: t2, b: c3 }), G))) };
      }
      const dF = this.L.refute(this, cxF, this.c.app('EQUAL', c2, b2));
      if (dF) {
        const pf1 = this.use('IF_cong', [rb ? rb.pf : this.refl(cxT.G, b), this.use('holds_EQUAL', [dF])]);
        return { to: b2, pf: this.eqtrd(pf0, this.eqtrd(pf1, this.a1i(this.use('IF_same', [], { a: t2, b: b2 }), G))) };
      }
    }
    if (!rb && !rc) return rt ? { to: e1, pf: pf0 } : null;
    const pf1 = this.use('IF_cong', [rb ? rb.pf : this.refl(cxT.G, b), rc ? rc.pf : this.refl(cxF.G, c2)]);
    return { to: this.c.app('IF', t2, b2, c3), pf: this.eqtrd(pf0, pf1) };
  }

  /** `G -> holds (IMPLIES h c)` from `G /\ holds h -> holds c`. */
  impIntro(G, h, pc) {
    const c = this.c, cc = pc.concl.args[1].args[0];
    const hh = c.app('holds', h), X = c.app('IF', cc, this.T, this.F);
    const target = (H) => c.app('im', H, c.app('holds', c.app('IMPLIES', h, cc)));
    const G1 = c.app('an', G, hh), G2 = c.app('an', G, c.app('not', hh));
    const e1 = this.use('eqtrd', [this.use('IF_hd', [this.use('anr', [], { a: G, b: hh })], { b: X, c: this.T }), this.use('IF_hd', [pc], { b: this.T, c: this.F })]);
    const p1 = this.env.conv(target(G1), this.use('holds_eqT', [e1]));
    const e2 = this.use('IF_nhd', [this.use('anr', [], { a: G, b: c.app('not', hh) })], { b: X, c: this.T });
    const p2 = this.env.conv(target(G2), this.use('holds_eqT', [e2]));
    return this.use('casesda', [p1, p2]);
  }

  /** x has an IF on a constructor test (CONSP y, or y or (CAR y) EQUAL to a quoted symbol) with a call of mm0 in a branch. */
  /** An IF in x on a constructor test, guarding a call of mm0, whose test cx does not decide. */
  undecidedGuard(cx, x, mm0, opts) {
    if (!mm0 || x.k !== 'a') return false;
    const id = this.env.termIds.get(mm0);
    const calls = (y) => y.k === 'a' && (y.t === id || y.args.some(calls));
    const ctorTest = (t) => {
      const n = this.tname(t);
      if (n === 'NOT') return ctorTest(t.args[0]);
      return n === 'CONSP';
    };
    // the value of a test in cx: true, false, or null when undecided
    const value = (t) => {
      let u = t, neg = false;
      while (this.tname(u) === 'NOT') { u = u.args[0]; neg = !neg; }
      let v = null;
      if (this.knownHolds(cx, u)) v = true;
      else if (cx.find(this.c.app('not', this.c.app('holds', u)))) v = false;
      else {
        const a = u.args?.[0];
        if (a && this.tname(u) === 'CONSP' && this.tname(a) === 'CONS') v = true;
        else if (a && this.tname(u) === 'CONSP' && this.isF(a)) v = false;
        else {
          const r = this.simp(cx, u, { ...opts, noOpen: true });
          if (r && this.isT(r.to)) v = true;
          else if (r && this.isF(r.to)) v = false;
        }
      }
      return v === null ? null : v !== neg;
    };
    const go = (y) => {
      if (y.k !== 'a' || this.tname(y) !== 'IF') return false;
      const [t, b, c] = y.args;
      if (calls(t) || !ctorTest(t)) return false;
      const v = value(t);
      if (v === null) return calls(b) || calls(c);
      // a decided test: only the branch taken matters
      return go(v ? b : c);
    };
    return go(x);
  }

  matchOverCall(x, mm0) {
    if (!mm0 || x.k !== 'a') return false;
    const id = this.env.termIds.get(mm0);
    const calls = (y) => y.k === 'a' && (y.t === id || y.args.some(calls));
    const ctorTest = (t) => {
      const n = this.tname(t);
      if (n === 'NOT') return ctorTest(t.args[0]);
      if (n === 'CONSP') return true;
      return n === 'EQUAL' && t.args.some((a) => this.tname(a) === 'QUOTE' || (a.k === 'a' && this.constStr(a) !== null && this.tname(a) !== 'ZERO' && this.tname(a) !== 'ONE' && this.tname(a) !== 'BINARY_PLUS'));
    };
    // (a test of the call's own result, as push's match on (encode t) in the body
    // of encode, is no test of a variable: the opening was decided)
    const go = (y) => y.k === 'a' && ((this.tname(y) === 'IF' && ctorTest(y.args[0]) && !calls(y.args[0]) && (calls(y.args[1]) || calls(y.args[2]))) || y.args.some(go));
    return go(x);
  }

  /** A test that linear arithmetic can use: (< a b), (equal a b), or their negation. */
  isArith(t) {
    const n = this.tname(t);
    return n === 'LT' || n === 'EQUAL' || (n === 'NOT' && this.isArith(t.args[0]));
  }

  /**
   * A rule from a theorem (IFF lhs rhs) whose left side matches the test `t`
   * and whose hypotheses are relieved: {to, pf: G -> holds (IFF t to)}; or null.
   * Such a rule is only used where a term is a test (ACL2: where it occurs
   * propositionally), which here is the test of an IF.
   */
  iffStep(cx, t, opts) {
    if (t.k !== 'a' || opts.projOnly) return null;
    const env = this.env;
    for (const rule of this.rulesFor(t.t)) {
      if (!rule.iff || (rule.name && this.disabled.has(rule.name))) continue;
      if (opts.noUserRules && !rule.builtin && !this.typeRules?.has(rule.name)) continue;
      const subst0 = [];
      if (!matchE(rule.lhs, t, subst0)) continue;
      const thm = env.thms[env.thmId(rule.thm)];
      this.lawBinders(thm, subst0);
      for (const subst of this.freeBindings(rule, thm, subst0, cx)) {
      let p = this.a1i(this.use(rule.thm, [], {}, this.c.inst(thm.concl, subst)), cx.G), ok = true;
      for (const [hk, h] of rule.hyps.entries()) {
        const hi = this.c.inst(h, subst);
        const hp = this.discharge(cx, hi, opts, 0);
        if (!hp) { ok = false; this.noteUnfired(rule, rule.iff ? t : e, hi, hk); break; }
        const ante = p.concl.args[1].args[0].args[0];
        p = this.use('IMPLIES_mp', [p, env.conv(this.c.app('im', cx.G, this.c.app('holds', ante)), hp)]);
      }
      if (ok) return { to: this.c.inst(rule.rhs, subst), pf: p };
      }
    }
    return null;
  }

  /** matchE, where a CONS in the pattern also matches a term x with (consp x) a fact, as (cons (car x) (cdr x)). */
  matchCons(cx, tmpl, e, subst, depth = 0) {
    if ('v' in tmpl) { if (subst[tmpl.v]) return subst[tmpl.v] === e; subst[tmpl.v] = e; return true; }
    const tn = this.env.terms[tmpl.t]?.name;
    if (tn === 'CONS' && depth < 3 && !(e.k === 'a' && e.t === tmpl.t) && this.L.consRec && cx.find(this.c.app('holds', this.c.app(this.L.consRec, e)))) {
      return this.matchCons(cx, tmpl.args[0], this.c.app('CAR', e), subst, depth + 1) && this.matchCons(cx, tmpl.args[1], this.c.app('CDR', e), subst, depth + 1);
    }
    if (e.k !== 'a' || e.t !== tmpl.t) return false;
    for (let i = 0; i < tmpl.args.length; i++) if (!this.matchCons(cx, tmpl.args[i], e.args[i], subst, depth)) return false;
    return true;
  }

  /** A pattern with a call of a non-recursive def below its head. */
  hasDefCall(lhs) { return this.defCalls(lhs).length > 0; }

  /** The non-recursive defs called below the head of a pattern (their MM0 names). */
  defCalls(lhs) {
    const tn = (x) => ('t' in x ? this.env.terms[x.t].name : null);
    const out = new Set();
    const inner = (x) => { if (!('t' in x)) return; if (this.fnOfMM0(tn(x))?.kind === 'def') out.add(tn(x)); (x.args ?? []).forEach(inner); };
    if ('t' in lhs) (lhs.args ?? []).forEach(inner);
    return [...out];
  }

  /** One rewrite rule at the term e: {to, pf: cx.G -> e = to}, or null. */
  applyRule(cx, e, rule, opts) {
    const env = this.env, G = cx.G;
    if (rule.iff || (rule.name && this.disabled.has(rule.name))) return null;
    // (a type lemma of a def or a recognizer is part of the type system, not a user rule)
    if (opts.noUserRules && !rule.builtin && !this.typeRules?.has(rule.name)) return null;
    // ground arithmetic is evaluated, not reordered
    if (rule.builtin && isGround(e)) return null;
    const subst0 = [];
    if (!matchE(rule.lhs, e, subst0)) return null;
    const thm = env.thms[env.thmId(rule.thm)];
    this.lawBinders(thm, subst0);
    // variables of the hypotheses only are bound by matching facts
    for (const subst of this.freeBindings(rule, thm, subst0, cx)) {
      const inst = this.use(rule.thm, [], {}, this.c.inst(thm.concl, subst));
      let p = this.a1i(inst, G), ok = true;
      for (const [hk, h] of rule.hyps.entries()) {
        const hi = this.c.inst(h, subst);
        const hp = this.discharge(cx, hi, opts, 0);
        if (!hp) { ok = false; this.noteUnfired(rule, e, hi, hk); break; }
        // the lemma's hypothesis (with atom definitions) is convertible to the discharged one
        const ante = p.concl.args[1].args[0].args[0];
        p = this.use('IMPLIES_mp', [p, env.conv(this.c.app('im', G, this.c.app('holds', ante)), hp)]);
      }
      if (!ok) continue;
      if (rule.neg) {
        // (not p): p is false
        this.trace?.add(rule.name);
        this.noteRewrite(rule.name);
        const nh = this.use('NOT_hd', [env.conv(this.c.app('im', G, this.c.app('holds', this.c.app('NOT', e))), p)]);
        return { to: this.F, pf: this.use('nhd_F', [nh]) };
      }
      if (!rule.rhs) {
        const bp = this.boolProof(e);
        if (!bp) continue;
        this.trace?.add(rule.name);
        if (!rule.builtin) this.noteRewrite(rule.name);
        return { to: this.T, pf: this.use('hd_bool', [bp, env.conv(this.c.app('im', G, this.c.app('holds', e)), p)]) };
      }
      const to = this.c.inst(rule.rhs, subst);
      // ordered rewriting: a permutative rule (such as commutativity) only
      // rewrites to a smaller term
      if (rule.perm && termCmp(to, e) >= 0) continue;
      this.trace?.add(rule.name);
      if (!rule.builtin) this.noteRewrite(rule.name);
      return { to, pf: env.conv(this.c.app('im', G, this.c.app('eq', e, to)), this.use('holds_EQUAL', [p])) };
    }
    return null;
  }

  /**
   * The substitutions completing `subst` (from matching a rule's left side) for
   * the variables that occur only in its hypotheses, as ACL2 binds free
   * variables: a hypothesis with such a variable is matched against the facts
   * of the context, (p x b) against a fact (p x 3), and (not (p ..)) against a
   * negated one. At most `limit`; none when no fact matches.
   */
  freeBindings(rule, thm, subst, cx, limit = 6) {
    const n = thm.args.length;
    const unbound = (s) => { for (let i = 0; i < n; i++) if (s[i] === undefined) return true; return false; };
    if (!unbound(subst)) return [subst];
    if (this.designB) return [];
    const freeIn = (x, s) => ('v' in x ? s[x.v] === undefined : (x.args ?? []).some((a) => freeIn(a, s)));
    // (rule patterns have no k: the head by its term id)
    const tn = (x) => ('t' in x ? this.env.terms[x.t].name : null);
    const atoms = [];
    const conj = (x) => {
      const n = tn(x);
      if (n === 'AND' || (n === 'IF' && tn(x.args[2]) === this.L.F)) { conj(x.args[0]); conj(x.args[1]); } else atoms.push(x);
    };
    rule.hyps.forEach(conj);
    // the hypotheses that say something first: a type fact such as
    // (integerp a) would bind a free variable to any integer in sight
    const typeLike = (x) => { const n = tn(x) === 'NOT' ? tn(x.args[0]) : tn(x); return n === 'LT' || /^(INTEGERP|RATIONALP|ACL2_NUMBERP|BOOLEANP|STRINGP|SYMBOLP|CONSP|P-.*|P_.*)$/.test(n ?? ''); };
    // (they never bind: a type hypothesis only checks a value bound elsewhere)
    for (let i = atoms.length - 1; i >= 0; i--) if (typeLike(atoms[i])) atoms.splice(i, 1);
    const out = [];
    const go = (s, depth) => {
      if (out.length >= limit || depth > 3) return;
      if (!unbound(s)) { out.push(s); return; }
      for (const h of atoms) {
        if (!freeIn(h, s)) continue;
        const neg = tn(h) === 'NOT';
        const pat = neg ? h.args[0] : h;
        if (!('t' in pat) || ['AND', 'IF', 'IMPLIES', 'OR'].includes(tn(pat))) continue;
        const ms = [];
        for (const f of cx.facts) {
          let target = f.concl;
          if (neg) { if (this.tname(target) !== 'not' || this.tname(target.args[0]) !== 'holds') continue; target = target.args[0].args[0]; }
          else { if (this.tname(target) !== 'holds') continue; target = target.args[0]; }
          const s2 = s.slice();
          if (matchE(pat, target, s2)) ms.push(s2);
          else {
            // (cons a s) in the pattern against a term known to be a cons: its car and cdr
            const s3 = s.slice();
            if (this.matchCons(cx, pat, target, s3)) ms.push(s3);
          }
        }
        if (!ms.length) continue;
        for (const s2 of ms) go(s2, depth + 1);
        return;
      }
    };
    go(subst.slice(), 0);
    return out;
  }
  /** (IMPLIES (IFF P Q) (EQUAL (IF P B C) (IF Q B C))), proved when the first IFF rule is made. */
  iffCong() {
    const n = 'IFF_IF_CONGRUENCE';
    if (!this.env.hasThm(n)) {
      const saved = this.c;
      const laws = this.laws;
      this.laws = null; // a law-free lemma
      try { this.proveLemma('IFF-IF-CONGRUENCE', ['IMPLIES', ['IFF', 'P', 'Q'], ['EQUAL', ['IF', 'P', 'B', 'C'], ['IF', 'Q', 'B', 'C']]], [], { local: true, rule: false, depth: 1 }); } finally { this.c = saved; this.laws = laws; }
    }
    return n;
  }

  /** One rewrite step at the root of `e`: {to, pf: G -> e = to} or null. */
  /** Rules of a list whose left side has head term id t (or is a variable), in order. */
  static byHead(entries, lhsOf) {
    const m = new Map(), any = [];
    entries.forEach((x, i) => { const l = lhsOf(x); const k = 't' in l ? l.t : null; if (k === null) any.push([i, x]); else { if (!m.has(k)) m.set(k, []); m.get(k).push([i, x]); } });
    const out = new Map(), anyL = any.map((x) => x[1]);
    for (const [k, a] of m) out.set(k, (any.length ? [...a, ...any].sort((x, y) => x[0] - y[0]) : a).map((x) => x[1]));
    return (t) => out.get(t) ?? anyL;
  }
  shellFor(which, t) {
    this._shellIdx ??= {};
    const idx = (this._shellIdx[which] ??= Session.byHead(this.L[which].map((r) => {
      const thm = this.env.thms[this.env.thmId(this.L.thm?.[r] ?? r)];
      return { r, thm, lhs: thm.concl.args[0], rhs: thm.concl.args[1] };
    }), (x) => x.lhs));
    return idx(t);
  }
  rulesFor(t) {
    const n = this.rules.length, last = this.rules[n - 1];
    if (!this._ruleIdx || this._ruleIdx.n !== n || this._ruleIdx.last !== last) this._ruleIdx = { n, last, get: Session.byHead(this.rules, (r) => r.lhs) };
    const rs = this._ruleIdx.get(t);
    return this.thmLaw?.size ? rs.filter((r) => this.ruleOk(r)) : rs;
  }
  fnOfMM0(name) {
    if (!this._fnIdx || this._fnIdx.fns !== this.fns || this._fnIdx.size !== this.fns.size) {
      const m = new Map();
      for (const f of this.fns.values()) if (!m.has(f.mm0)) m.set(f.mm0, f);
      this._fnIdx = { fns: this.fns, size: this.fns.size, m };
    }
    return this._fnIdx.m.get(name);
  }

  root(cx, e, opts) {
    if (e.k !== 'a') return null;
    const G = cx.G, env = this.env;
    const name = env.terms[e.t].name;
    const eqTarget = (rhsTmpl, thm, subst) => this.c.app('eq', e, this.c.inst(rhsTmpl, subst));
    // 1. unconditional shell rules
    for (const { r, thm, lhs, rhs } of this.shellFor(opts.projOnly ? 'projRules' : 'shellRules', e.t)) {
      const subst = [];
      if (!matchE(lhs, e, subst)) continue;
      return { to: this.c.inst(rhs, subst), pf: this.a1i(this.use(r, [], {}, eqTarget(rhs, thm, subst)), G) };
    }
    if (opts.projOnly) return null;
    // 2. facts: recognizer values, equations (e.g. induction hypotheses)
    const skip = this.skipFact === e && opts.skipFact;
    const hold = !skip && cx.find(this.c.app('holds', e)), nhold = !skip && cx.find(this.c.app('not', this.c.app('holds', e)));
    if (hold && name !== this.L.T && name !== this.L.F) { const bp = this.boolProof(e); if (bp) return { to: this.T, pf: this.use('hd_bool', [bp, hold]) }; }
    if (nhold && name !== this.L.F) return { to: this.F, pf: this.use('nhd_F', [nhold]) };
    // (EQUAL a b) when the context decides (EQUAL b a)
    if (name === 'EQUAL' && e.args[0] !== e.args[1] && this.env.hasThm('EQUAL_symm')) {
      const [a, b] = e.args, rev = this.c.app('EQUAL', b, a);
      const nh = cx.find(this.c.app('not', this.c.app('holds', rev)));
      if (nh) return { to: this.F, pf: this.use('eqtrd', [this.a1i(this.use('EQUAL_symm', [], { a, b }), G), this.use('nhd_F', [nh])]) };
    }
    // (IF a T F) = a for boolean a
    if (name === 'IF' && this.isT(e.args[1]) && this.isF(e.args[2])) {
      const bp = this.boolProof(e.args[0]);
      if (bp) return { to: e.args[0], pf: this.a1i(this.use('IF_TF', [bp]), G) };
    }
    // (EQUAL b T) = b and (EQUAL b F) = (NOT b) for boolean b
    if (name === 'EQUAL' && (this.isT(e.args[1]) || this.isF(e.args[1])) && !this.isT(e.args[0]) && !this.isF(e.args[0])) {
      const bp = this.boolProof(e.args[0]);
      if (bp) { const p = this.use(this.isT(e.args[1]) ? 'EQUAL_T' : 'EQUAL_F', [bp]); return { to: p.concl.args[1], pf: this.a1i(p, G) }; }
    }
    // (EQUAL a F) when the context decides whether a holds
    if (name === 'EQUAL' && (this.isF(e.args[1]) || this.isF(e.args[0])) && !this.isF(e.args[0]) !== !this.isF(e.args[1])) {
      const fFirst = this.isF(e.args[0]), a = fFirst ? e.args[1] : e.args[0];
      const ha = cx.find(this.c.app('holds', a)), na = !ha && cx.find(this.c.app('not', this.c.app('holds', a)));
      if (ha) {
        const neA = this.env.conv(this.c.app('im', cx.G, this.c.app('ne', a, this.F)), ha);
        const ne = fFirst ? this.use('syl', [this.use('necom', [], { a, b: this.F }), neA]) : neA;
        return { to: this.F, pf: this.use('syl', [this.use('EQUAL_f', [], { a: e.args[0], b: e.args[1] }), ne]) };
      }
      if (na) {
        const eq = fFirst ? this.use('eqcomd', [this.use('nhd_F', [na])]) : this.use('nhd_F', [na]);
        return { to: this.T, pf: this.use('syl', [this.use('EQUAL_t', [], { a: e.args[0], b: e.args[1] }), eq]) };
      }
    }
    // (EQUAL a b) = F for distinct constructor terms
    if (name === 'EQUAL') {
      const d = this.diff(e.args[0], e.args[1]);
      if (d) return { to: this.F, pf: this.a1i(this.mp('EQUAL_f', d), G) };
    }
    { const x = this.L.root?.(this, cx, e, name, opts); if (x) return x; }
    // recognizers decided by a fact about another recognizer (shells are disjoint)
    const BL = this.L.boolLemma;
    if (BL[name]) {
      for (const R2 of Object.keys(BL)) {
        if (R2 === name || !this.L.disjoint(R2, name)) continue;
        const f = cx.find(this.c.app('holds', this.c.app(R2, e.args[0])));
        if (!f) continue;
        const own = this.use('hd_bool', [this.use(BL[R2], [], { a: e.args[0] }), f]);
        return { to: this.F, pf: this.use(`${R2}_${name}d`, [own]) };
      }
    }
    // recognizers on constructor terms
    if (BL[name] && this.shellOf(e.args[0]) && this.L.decides(this.shellOf(e.args[0]), name)) {
      const s = this.shellOf(e.args[0]);
      const p = s === name ? this.recTrue(name, e.args[0]) : this.recFalse(name, e.args[0]);
      return { to: p.concl.args[1], pf: this.a1i(p, G) };
    }
    // type prescriptions: (NUMBERP (F ..)) = T
    if (name === this.L.numRec && !this.shellOf(e.args[0])) {
      const np = this.numProof(e.args[0]);
      if (np) return { to: this.T, pf: this.a1i(np, G) };
    }
    // IF normalization
    if (!opts.noLift) { const l = this.liftIf(cx, e); if (l) return l; }
    // (CONS (CAR a) (CDR a)) = a when (LISTP a)
    if (name === 'CONS' && e.args[0].k === 'a' && env.terms[e.args[0].t].name === 'CAR' && e.args[1].k === 'a' && env.terms[e.args[1].t].name === 'CDR' && e.args[0].args[0] === e.args[1].args[0]) {
      const a = e.args[0].args[0], hl = cx.find(this.c.app('holds', this.c.app(this.L.consRec, a)));
      if (hl) return { to: a, pf: this.use('syl', [this.use('CONS_CAR_CDR', [], { a }), this.use('hd_bool', [this.use(this.L.boolLemma[this.L.consRec], [], { a }), hl])]) };
    }
    // (CONS p q) = a when (LISTP a), p is (CAR a) and q is (CDR a), directly or by
    // equations in the context (facts are oriented, so (CAR a) may have been
    // rewritten to p already)
    if (name === 'CONS') {
      const [p, q] = e.args;
      const eqTo = (acc, a, v) => {
        // G -> v = (acc a)
        const t2 = this.c.app(acc, a);
        if (v === t2) return this.refl(G, v);
        const fct = cx.facts.find((x) => this.tname(x.concl) === 'eq' && x.concl.args[0] === t2 && x.concl.args[1] === v);
        if (fct) return this.use('eqcomd', [fct.pf]);
        // (acc a) is false: it is F
        const nf = this.isF(v) && cx.find(this.c.app('not', this.c.app('holds', t2)));
        return nf ? this.use('eqcomd', [this.use('nhd_F', [nf])]) : null;
      };
      const cands = new Set();
      if (this.tname(p) === 'CAR') cands.add(p.args[0]);
      if (this.tname(q) === 'CDR') cands.add(q.args[0]);
      for (const x of cx.facts) {
        if (this.tname(x.concl) !== 'eq') continue;
        const [l, r] = x.concl.args;
        if ((this.tname(l) === 'CAR' && r === p) || (this.tname(l) === 'CDR' && r === q)) cands.add(l.args[0]);
      }
      for (const a of cands) {
        if (a === e) continue;
        const ep = eqTo('CAR', a, p), eq = ep && eqTo('CDR', a, q);
        const hl = eq && cx.find(this.c.app('holds', this.c.app(this.L.consRec, a)));
        if (!hl) continue;
        const back = this.use('CONSeqd', [ep, eq]);
        const elim = this.use('syl', [this.use('CONS_CAR_CDR', [], { a }), this.use('hd_bool', [this.use(this.L.boolLemma[this.L.consRec], [], { a }), hl])]);
        return { to: a, pf: this.use('eqtrd', [back, elim]) };
      }
    }
    { const f = !skip && cx.eqFact(e); if (f) return { to: f.concl.args[1], pf: f.pf }; }
    // 3. user rewrite lemmas
    for (const rule of this.rulesFor(e.t)) {
      const r = this.applyRule(cx, e, rule, opts);
      if (r) return r;
    }
    // 4. open non-recursive definitions
    const fn = this.fnOfMM0(name);
    // (a disabled definition still runs on constants, like ACL2's executable counterpart)
    const enabled = (f) => !this.disabled.has(f.name) || isGround(e);
    if (this.L.openable.has(name) || (fn?.kind === 'def' && enabled(fn) && !opts.keep?.includes(name))) {
      if (fn) this.trace?.add(fn.name);
      const u = env.unfold(this.c, e);
      return { to: u, pf: this.a1i(env.conv(this.c.app('eq', e, u), this.use('eqid', [], { a: u })), G) };
    }
    // 5. open recursive functions when the top test of the body is decided
    const prim = this.L.prims[name];
    // (a type recognizer opens even where openings are off: it is no Canon code)
    if (((fn?.kind === 'rec' && enabled(fn)) || prim) && (!opts.noOpen || this.looseOpen?.has(fn?.name)) && (this.openBudget ?? 1) > 0) {
      const f = fn?.kind === 'rec' ? fn : prim;
      const sub = {};
      f.formals.forEach((x, i) => { sub[x] = e.args[i]; });
      const eqn = this.use(f.defThm, [], sub);
      const body = eqn.concl.args[1];
      if (body.k === 'a' && env.terms[body.t].name === 'IF') {
        const t = body.args[0];
        const known = cx.find(this.c.app('holds', t)) || cx.find(this.c.app('not', this.c.app('holds', t)));
        let decided = !!known;
        if (!decided) {
          const rt = this.simp(cx, t, { ...opts, noOpen: true, noSplit: true });
          const tn = rt && rt.to.k === 'a' ? env.terms[rt.to.t].name : null;
          // (or an IF that is true, or false, in every branch, as (if a a t))
          const allT = (x) => this.isT(x) || (this.tname(x) === 'IF' && (x.args[1] === x.args[0] || allT(x.args[1])) && allT(x.args[2]));
          const allF = (x) => this.isF(x) || (this.tname(x) === 'IF' && allF(x.args[1]) && allF(x.args[2]));
          decided = tn === this.L.T || tn === this.L.F || !!(rt && (allT(rt.to) || allF(rt.to) || cx.find(this.c.app('holds', rt.to)) || cx.find(this.c.app('not', this.c.app('holds', rt.to)))));
        }
        if (!decided) return null;
      }
      if (this.openBudget !== undefined) this.openBudget--;
      this.trace?.add(f.name);
      return { to: body, pf: this.a1i(eqn, G), opened: f.name };
    }
    return null;
  }

  // -------------------------------------------------------------------------
  // DEFN

  /** Prove the congruence theorem `Feqd` for a new definition F (all args obj). */
  addEqd(mm0, n) {
    const env = this.env, obj = this.obj;
    const vs = [{ name: 'G', sort: this.wff }];
    for (let i = 1; i <= n; i++) vs.push({ name: `a${i}`, sort: obj }, { name: `b${i}`, sort: obj });
    const c = (this.c = new Ctx(env, vs));
    const G = c.vars[0], as = [], bs = [];
    for (let i = 0; i < n; i++) { as.push(c.vars[1 + 2 * i]); bs.push(c.vars[2 + 2 * i]); }
    as.forEach((a, i) => c.hyps.push({ k: 'hyp', i, concl: c.app('im', G, c.app('eq', a, bs[i])) }));
    const fa = c.app(mm0, ...as), fb = c.app(mm0, ...bs);
    const ua = env.unfold(c, fa);
    const r = this.congr(G, ua, (x) => { const i = as.indexOf(x); return i >= 0 ? { to: bs[i], pf: c.hyps[i] } : null; });
    const target = c.app('im', G, c.app('eq', fa, fb));
    env.addThm(`${mm0}eqd`, c, env.conv(target, r ? r.pf : this.refl(G, ua)), { local: true });
  }

  defn(name, formals, bodyS, hints = []) {
    if (this.fns.has(name) || this.L.builtin[name] || this.L.reserved?.has(name)) fail(`${name} is already defined`);
    const mm0 = this.freshName(mm0Name(name), 'term');
    if (this.env.hasTerm(mm0)) fail(`${name} clashes with an existing MM0 term`);
    const fvars = formals.map(mm0Name);
    const vars = new Set(formals);
    const self = { name, formals };
    const env = this.env, obj = this.obj, n = formals.length;
    const hasSelf = (x) => !!x.self || (x.args ?? []).some(hasSelf);
    // (AND a b) and (OR a b) are (IF a b NIL) and (IF a a b): unfold them when b
    // has a recursive call, so that a governs it
    const unfoldConn = (x) => {
      if (x.v || !x.args) return x.self ? { ...x, self: x.self.map(unfoldConn) } : x;
      const args = x.args.map(unfoldConn);
      if (x.app === 'AND' && hasSelf(args[1]) && !hasSelf(args[0])) return { app: 'IF', args: [args[0], args[1], this.L.falseCore()] };
      if (x.app === 'OR' && hasSelf(args[1]) && !hasSelf(args[0])) return { app: 'IF', args: [args[0], args[0], args[1]] };
      return { ...x, args };
    };
    // the body as written, or AND/OR-unfolded when the tests that justify the
    // recursive calls are under them (see below)
    const core0 = this.expand(bodyS, vars, self);
    let core = core0;
    if (!hasSelf(core)) {
      this.c = new Ctx(env, fvars.map((v) => ({ name: v, sort: obj })));
      const m = new Map(formals.map((f, i) => [f, this.c.vars[i]]));
      env.addDef(mm0, this.c, this.trans(core, m));
      this.addEqd(mm0, n);
      this.fns.set(name, { kind: 'def', name, mm0, formals: fvars });
      return `${name} defined (non-recursive).`;
    }
    // collect recursive calls with their governing tests
    let calls = [];
    const walk = (x, govs) => {
      // nested calls (in the arguments) come before the call that contains them
      if (x.self) { x.self.forEach((a) => walk(a, govs)); calls.push({ args: x.self, govs }); return; }
      if (x.app === 'IF') {
        // a test with a recursive call in it is governed by the outer tests, and
        // does not itself govern the branches (it cannot justify their calls)
        walk(x.args[0], govs);
        const selfTest = hasSelf(x.args[0]);
        walk(x.args[1], selfTest ? govs : [...govs, { test: x.args[0], pol: true }]);
        walk(x.args[2], selfTest ? govs : [...govs, { test: x.args[0], pol: false }]);
        return;
      }
      (x.args ?? []).forEach((a) => walk(a, govs));
    };
    walk(core, []);
    // find a measured argument: each call applies a shell accessor to it, guarded by a test
    const guardOf = (call, k) => {
      const a = call.args[k];
      const acc = this.L.accessor(a, formals[k]);
      if (!acc) return null;
      const [rec, pol, lemma, trans = []] = acc;
      let inner = a;
      while (inner.args[0].v !== formals[k]) inner = inner.args[0];
      const test = rec.app ? rec : { app: rec, args: [{ v: formals[k] }] };
      for (const g of call.govs) {
        if (key(g.test) === key(test) && g.pol === pol) return { acc: inner.app, lemma, trans, test, pol, viaNot: false };
        if (g.test.app === 'NOT' && key(g.test.args[0]) === key(test) && g.pol === !pol) return { acc: inner.app, lemma, trans, test, pol, viaNot: true };
      }
      return null;
    };
    const hint = (Array.isArray(hints) ? hints : []).find((h) => Array.isArray(h) && (h[0] === 'LESSP' || h[0] === 'ORD-LESSP'));
    if (hint || formals.every((_, k) => !calls.every((cl) => guardOf(cl, k)))) {
      const u = unfoldConn(core0);
      if (key(u) !== key(core0)) { core = u; calls = []; walk(core, []); }
    }
    let k = -1, guards = null, meas;
    if (hint) {
      const mc = this.expand(hint[1], vars);
      if (hasSelf(mc)) fail('the measure cannot mention the function being defined');
      meas = { rel: hint[0] === 'LESSP' ? 'LESSP' : 'ORD_LESSP', core: mc };
      this.proveMeasure(mm0, formals, meas, calls);
    } else {
      k = formals.findIndex((_, k) => calls.every((cl) => guardOf(cl, k)));
      if (k >= 0) {
        guards = calls.map((cl) => guardOf(cl, k));
        meas = { rel: 'COUNT', core: { app: this.L.count, args: [{ v: formals[k] }] } };
      } else if (this.L.ordLt && this.L.guessMeasure) {
        // as ACL2 does: try (acl2-count x) for each formal x in turn, e.g. for (zp n) recursion
        for (const f of formals) {
          const snap = this.env.snapshot();
          const m = { rel: 'ORD_LESSP', core: { app: this.L.count, args: [{ v: f }] } };
          try { this.proveMeasure(mm0, formals, m, calls); meas = m; break; }
          catch (e) { this.env.restore(snap); if (!(e instanceof ProverError)) throw e; }
        }
      }
      if (!meas) fail(`could not find a measure for ${name}: ${this.L.measureHelp}`);
    }
    {
      const mentions = (x, f) => x.v === f || (x.args ?? []).some((y) => mentions(y, f));
      for (const cl of calls) cl.args.forEach((a, i) => {
        if (hasSelf(a) && mentions(meas.core, formals[i])) fail(`nested recursion in ${name}: the measure must not depend on ${formals[i].toLowerCase()}, which is given a recursive call`);
      });
    }

    // def F_fn {.g: fun} {.x .v: obj}: fun = wfrec g x (\ v, COUNT (proj_k v)) body_g
    const fnName = `${mm0}_fn`;
    const c0 = (this.c = new Ctx(env));
    const g = c0.dummy(this.fun, 'g'), x = c0.dummy(obj, 'x'), v = c0.dummy(obj, 'v');
    const projVars = (xx) => new Map(formals.map((f, i) => [f, this.proj(xx, i, n)]));
    const bodyG = this.trans(core, projVars(x), (as) => c0.app('app', g, this.tuple(as)));
    const m0 = c0.app('lam', v, this.trans(meas.core, projVars(v)));
    env.addDef(fnName, c0, c0.app('wfrec', g, x, m0, bodyG));
    // def F (x1 .. xn): obj = F_fn @ tuple
    const c1 = (this.c = new Ctx(env, fvars.map((nm) => ({ name: nm, sort: obj }))));
    env.addDef(mm0, c1, c1.app('app', c1.app(fnName), this.tuple(c1.vars)));
    this.addEqd(mm0, n);

    // theorem F_fn_eq {x}: F_fn @ x = body_R(x)
    const c2 = (this.c = new Ctx(env, [{ name: 'x', sort: obj, bound: true }]));
    const X = c2.vars[0];
    const R = c2.app(fnName);
    const gd = c2.dummy(this.fun, 'g'), vd = c2.dummy(obj, 'v'), yd = c2.dummy(obj, 'y'), zd = c2.dummy(obj, 'z');
    const pv = projVars(X);
    const mBody = this.trans(meas.core, projVars(vd));
    const m = c2.app('lam', vd, mBody);
    const b = this.trans(core, pv, (as) => c2.app('app', gd, this.tuple(as)));
    const cR = this.trans(core, pv, (as) => c2.app('app', R, this.tuple(as)));
    const wf = c2.app('wfrec', gd, X, m, b);
    const trueG = c2.app('tru');
    const hR = env.conv(c2.app('feq', R, wf), this.use('feqid', [], { f: R }));
    const beta = (t) => { // m @ t = M(proj t)
      const s = this.substEq(vd, t, mBody);
      return this.use('lam_betai', [s.pf]);
    };
    const Mx = this.trans(meas.core, pv);
    const L = this.L;
    const numM = (e) => this.use('trud', [this.use('hd_bool', [this.use(L.boolLemma[L.numRec], [], { a: e }), this.a1i(this.use(meas.typeThm, [], {}, c2.app('holds', c2.app(L.numRec, e))), trueG)])]);
    const ordMx = meas.rel === 'COUNT' ? this.use('ORDINALP_COUNT', [], { a: this.proj(X, k, n) })
      : meas.rel === 'LESSP' ? this.use('ORDINALP_num', [numM(Mx)])
      : this.use(meas.typeThm, [], {}, c2.app('holds', c2.app(L.ordP, Mx)));
    const ordx = this.use('mpbir', [this.mp('holdseq', this.mp(`${L.ordP}eq`, beta(X))), ordMx]);
    const H = c2.app('al', yd, c2.app('eq', c2.app('app', gd, yd),
      c2.app('IF', c2.app(L.ordLt, c2.app('app', m, yd), c2.app('app', m, X)), c2.app('app', R, yd), c2.app(L.wfDefault))));
    // prove H -> b = c by walking the body
    let callIx = 0;
    const cx0 = new Context(this, H, [{ concl: H, pf: this.use('id', [], { a: H }) }]);
    const Rh = (as) => c2.app('app', R, this.tuple(as));
    // for a call with nested calls in its arguments: g @ (args with g) = g @ (args with R)
    const argsEq = (cx, x) => {
      const eqs = x.self.map((a) => prove2(cx, a));
      if (eqs.every((e) => !e)) return null;
      const es = x.self.map((a, i) => eqs[i] ?? this.refl(cx.G, this.trans(a, pv)));
      let e = es[es.length - 1];
      for (let i = es.length - 2; i >= 0; i--) e = this.use('CONSeqd', [es[i], e]);
      return this.use('appeq_r', [e], { f: gd });
    };
    const prove2 = (cx, x) => {
      if (!hasSelf(x)) return null;
      if (x.self && meas.rel !== 'COUNT') {
        const pre = argsEq(cx, x);
        const ci = callIx++;
        const t = this.tuple(x.self.map((a) => this.trans(a, pv, Rh)));
        // the termination lemma, instantiated, with its hypotheses discharged by the governing tests
        let p = this.a1i(this.use(meas.termThms[ci], [], this.subFor(meas.termThms[ci], Object.fromEntries(fvars.map((f, i) => [f, pv.get(formals[i])])))), cx.G);
        for (const gv of calls[ci].govs) {
          const tt = this.trans(gv.test, pv);
          const f = cx.find(gv.pol ? c2.app('holds', tt) : c2.app('not', c2.app('holds', tt)));
          if (!f) fail(`internal: governing test not found for a recursive call of ${name}`);
          p = this.use('IMPLIES_mp', [p, gv.pol ? f : this.use('NOT_holds', [this.use('nhd_F', [f])])]);
        }
        const [Ma, Mx2] = p.concl.args[1].args[0].args;
        if (meas.rel === 'LESSP') p = this.use('ord_lt_lessp', [numM(Ma), numM(Mx2), p]);
        const bt = beta(t);
        const sp = this.simp(new Context(this, cx.G), bt.concl.args[1], { projOnly: true });
        let h1 = this.eqtrd(this.a1i(bt, cx.G), sp?.pf);
        // the lemma states the measure at the call's arguments as written; meet it
        // at the same normal form (projections of the arguments may reduce further)
        if (h1.concl.args[1].args[1] !== Ma) {
          const sa = this.simp(new Context(this, cx.G), Ma, { projOnly: true });
          if (sa && sa.to === h1.concl.args[1].args[1]) h1 = this.use('eqtrd', [h1, this.use('eqcomd', [sa.pf])]);
        }
        const ord = this.use('mpbird', [this.use('holdseqd', [this.use(`${L.ordLt}eqd`, [h1, this.a1i(beta(X), cx.G)])]), p]);
        const inst = this.use('rsyl', [cx.find(H), this.use('rec_inst', [], { y: yd, g: gd, R, m, x: X, t })]);
        const res = this.eqtrd(inst, this.use('IF_hd', [ord], { b: c2.app('app', R, t), c: c2.app(L.wfDefault) }));
        return pre ? this.eqtrd(pre, res) : res;
      }
      if (x.self) {
        const pre = argsEq(cx, x);
        const gi = guards[callIx++];
        const t = this.tuple(x.self.map((a) => this.trans(a, pv, Rh)));
        const pk = this.proj(X, k, n);
        // guard fact
        const test = this.trans(gi.test, pv);
        let gpf;
        if (!gi.viaNot) gpf = cx.find(gi.pol ? c2.app('holds', test) : c2.app('not', c2.app('holds', test))) ?? (gi.pol ? this.knownHolds(cx, test) : null);
        else {
          const nt = c2.app('NOT', test);
          const f = cx.find(gi.pol ? c2.app('not', c2.app('holds', nt)) : c2.app('holds', nt));
          gpf = f && this.use(gi.pol ? 'NOT_nhd' : 'NOT_hd', [f]);
        }
        if (!gpf) fail(`internal: guard not found for a recursive call of ${name}`);
        let lt = this.use(gi.lemma, [gpf]);
        for (const t of gi.trans ?? []) lt = this.use(t, [lt]);
        // m @ t = COUNT (acc pk)
        const bt = beta(t);
        const sp = this.simp(new Context(this, cx.G), bt.concl.args[1], { projOnly: true });
        const h1 = this.eqtrd(this.a1i(bt, cx.G), sp?.pf);
        const h2 = this.a1i(beta(X), cx.G);
        const ord = this.use('ord_lt_count', [h1, h2, lt]);
        const inst = this.use('rsyl', [cx.find(H), this.use('rec_inst', [], { y: yd, g: gd, R, m, x: X, t })]);
        const res = this.eqtrd(inst, this.use('IF_hd', [ord], { b: c2.app('app', R, t), c: c2.app(L.wfDefault) }));
        return pre ? this.eqtrd(pre, res) : res;
      }
      if (x.app === 'IF' && hasSelf(x.args[0])) {
        // a test with recursive calls: rewritten like any argument, and not assumed
        const gf = (as) => c2.app('app', gd, this.tuple(as));
        const [pt, pb, pc] = x.args.map((a) => prove2(cx, a) ?? this.refl(cx.G, this.trans(a, pv, gf)));
        return this.use('IFeqd', [pt, pb, pc]);
      }
      if (x.app === 'IF') {
        const t = this.trans(x.args[0], pv), ht = c2.app('holds', t);
        const cxT = cx.extend(ht), cxF = cx.extend(c2.app('not', ht));
        const pb = prove2(cxT, x.args[1]) ?? this.refl(cxT.G, this.trans(x.args[1], pv, (as) => c2.app('app', gd, this.tuple(as))));
        const pc = prove2(cxF, x.args[2]) ?? this.refl(cxF.G, this.trans(x.args[2], pv, (as) => c2.app('app', gd, this.tuple(as))));
        return this.use('IF_cong', [pb, pc]);
      }
      const hyps = x.args.map((a) => prove2(cx, a) ?? this.refl(cx.G, this.trans(a, pv)));
      return this.use(`${x.app}eqd`, hyps);
    };
    const h2 = prove2(cx0, core);
    if (h2.concl.args[1].args[0] !== b || h2.concl.args[1].args[1] !== cR) fail('internal: body proof mismatch');
    const fnEq = this.use('wfrec_eq', [hR, ordx, h2], { g: gd, x: X, y: yd, z: zd });
    env.addThm(`${fnName}_eq`, c2, fnEq, { local: true });

    // theorem F_def (x1 .. xn): F x1 .. xn = body
    const c3 = (this.c = new Ctx(env, fvars.map((nm) => ({ name: nm, sort: obj }))));
    const xd = c3.dummy(obj, 'x');
    const tup = this.tuple(c3.vars);
    const eqx = this.use(`${fnName}_eq`, [], { x: xd });
    const sub = this.substEq(xd, tup, eqx.concl.args[1]);
    const inst = this.use('inst_fn', [eqx, sub.pf]);
    const sp = this.simp(new Context(this, c3.app('tru')), sub.to, { projOnly: true });
    const eq2 = sp ? this.use('trud', [this.eqtrd(this.a1i(inst, c3.app('tru')), sp.pf)]) : inst;
    const vm = new Map(formals.map((f, i) => [f, c3.vars[i]]));
    const user = this.trans(core, vm, (as) => c3.app(mm0, ...as));
    const fdef = env.conv(c3.app('eq', c3.app(mm0, ...c3.vars), user), eq2);
    const defThm = `${mm0}_def`;
    env.addThm(defThm, c3, fdef);
    // for induction: with an explicit measure, the argument that changes in every call (others fixed)
    // (or else the only formal the measure mentions: induction generalizes the others)
    const coreVars = (x, out = new Set()) => { if (x.v) out.add(x.v); for (const y of [...(x.args ?? []), ...(x.self ?? [])]) coreVars(y, out); return out; };
    let indArg = meas.rel === 'COUNT' ? k : formals.findIndex((f, j) => calls.every((cl) => cl.args.every((a, i) => i === j || a.v === formals[i])));
    if (indArg < 0 && meas.core) { const mv = [...coreVars(meas.core)].filter((x) => formals.includes(x)); if (mv.length === 1) indArg = formals.indexOf(mv[0]); }
    const toApp = (x) => x.self ? { app: mm0, args: x.self.map(toApp) } : x.args ? { ...x, args: x.args.map(toApp) } : x;
    calls = calls.map((cl) => ({ ...cl, args: cl.args.map(toApp) }));
    const fn = { kind: 'rec', name, mm0, formals: fvars, nqFormals: formals, k: indArg, calls, guards, defThm, core, meas };
    this.fns.set(name, fn);
    const ty = this.inferType(fn);
    const mstr = meas.rel === 'COUNT' ? `(${L.countName} ${formals[k]})`
      : L.numRec ? `${meas.rel === 'LESSP' ? '(LESSP' : '(ORD-LESSP'} ${this.coreStr(meas.core)})` : this.coreStr(meas.core);
    return `${name} defined; measure ${mstr}, termination proved${ty ? `; returns a ${ty === 'num' ? 'number' : 'boolean'}` : ''}.`;
  }

  /** Print a core form in Nqthm syntax. */
  coreStr(x) {
    if (x.v) return x.v;
    if (x.self) return `(SELF ${x.self.map((a) => this.coreStr(a)).join(' ')})`;
    const fn = this.fnOf(x.app);
    const nm = fn ? fn.name : this.L.surfaceName?.[x.app] ?? x.app.replace(/_/g, '-');
    return x.args.length ? `(${nm} ${x.args.map((a) => this.coreStr(a)).join(' ')})` : `(${nm})`;
  }

  /**
   * For a DEFN with an explicit measure: prove that the measure is a number
   * (LESSP) or an ordinal (ORD-LESSP), and that each recursive call decreases it
   * under its governing tests. These are Nqthm's measure conjectures.
   */
  proveMeasure(mm0, formals, meas, calls) {
    const used = (x, acc = new Set()) => { if (x.v) acc.add(x.v); else (x.args ?? []).forEach((a) => used(a, acc)); return acc; };
    const attempt = (nm, core, what) => {
      const fv = formals.filter((f) => used(core).has(f));
      try { this.proveCore(nm, nm, core, fv, [], { local: true }); }
      catch (e) { if (e instanceof ProverError) fail(`could not prove the measure conjecture (${what}) ${this.coreStr(core)}:\n${e.message}`); throw e; }
      return nm;
    };
    meas.typeThm = attempt(`${mm0}_MEASURE`, { app: meas.rel === 'LESSP' ? this.L.numRec : this.L.ordP, args: [meas.core] }, 'type');
    const subst = (x, m) => (x.v ? m.get(x.v) ?? x : { app: x.app, args: x.args.map((a) => subst(a, m)) });
    meas.termThms = calls.map((cl, i) => {
      const am = new Map(formals.map((f, j) => [f, cl.args[j]]));
      let core = { app: meas.rel === 'LESSP' ? this.L.lt : this.L.ordLt, args: [subst(meas.core, am), meas.core] };
      for (let j = cl.govs.length - 1; j >= 0; j--) {
        const g = cl.govs[j];
        core = { app: 'IMPLIES', args: [g.pol ? g.test : { app: 'NOT', args: [g.test] }, core] };
      }
      return attempt(`${mm0}_TERM${i + 1}`, core, `call ${i + 1}`);
    });
  }

  typeOfCore(x, selfTy) {
    if (x.v) return 'any';
    if (x.self) return selfTy;
    const n = x.app;
    const lt = this.L.typeOf(n);
    if (lt) return lt;
    // AND/OR return one of their arguments (always T or F in Nqthm, where typeOf decides them)
    if (n === 'AND') return this.typeOfCore(x.args[1], selfTy) === 'bool' ? 'bool' : 'any';
    if (n === 'OR') return x.args.every((a) => this.typeOfCore(a, selfTy) === 'bool') ? 'bool' : 'any';
    if (n === 'IF') { const a = this.typeOfCore(x.args[1], selfTy), b = this.typeOfCore(x.args[2], selfTy); return a === b ? a : 'any'; }
    return this.fnOf(n)?.type ?? 'any';
  }

  /** Guess and prove a type prescription (number or boolean) for a recursive function. */
  inferType(fn) {
    for (const ty of ['num', 'bool']) {
      if (this.typeOfCore(fn.core, ty) !== ty) continue;
      const call = { app: fn.mm0, args: fn.nqFormals.map((v) => ({ v })) };
      const eq = (k) => ({ app: 'EQUAL', args: [call, { app: k, args: [] }] });
      const stmt = ty === 'num' ? { app: this.L.numRec ?? 'ACL2_NUMBERP', args: [call] } : { app: 'OR', args: [eq(this.L.T), eq(this.L.F)] };
      const thm = `${fn.mm0}_TYPE`;
      const budget = this.stepBudget;
      this.stepBudget = Math.min(budget ?? Infinity, TYPE_BUDGET);
      try { this.proveCore(thm, thm, stmt, fn.nqFormals, [], { local: true }); } catch (e) { if (e instanceof ProverError) continue; throw e; } finally { this.stepBudget = budget; }
      if (ty === 'num' && !this.L.numRec) {
        // ACL2: a type prescription, used as the rewrite rule (acl2-numberp (f ..)) -> T
        const th = this.env.thms[this.env.thmId(thm)];
        this.rules.push({ thm, lhs: th.concl.args[0], rhs: null, hyps: [] });
        Object.assign(fn, { type: 'num', numThm: thm });
        return ty;
      }
      if (ty === 'num') { Object.assign(fn, { type: 'num', typeThm: thm }); return ty; }
      // turn (OR (EQUAL f T) (EQUAL f F)) into the wff  f = T \/ f = F
      const c = (this.c = new Ctx(this.env, fn.formals.map((v) => ({ name: v, sort: this.obj }))));
      const T = c.app('tru');
      const inst = this.use(thm, [], Object.fromEntries(fn.formals.map((x, i) => [x, c.vars[i]])));
      const pf = this.use('trud', [this.use('holds_bool', [this.a1i(inst, T)])]);
      this.env.addThm(`${fn.mm0}_bool`, c, pf, { local: true });
      Object.assign(fn, { type: 'bool', boolThm: `${fn.mm0}_bool` });
      return ty;
    }
    return null;
  }

  // -------------------------------------------------------------------------
  // Evaluation of ground terms (the read-eval-print loop)

  /**
   * Evaluate a term without free variables to a constant, by simplification.
   * The result is recorded as a local theorem `(EQUAL term value)`, so that
   * evaluation is checked by the verifier like everything else.
   * Returns the value in surface syntax.
   */
  evaluate(s) {
    s = this.macroexpandAll(s);
    const fv = this.freeVars(s);
    if (fv.length) fail(`global variables, such as ${fv.map((v) => v.toLowerCase()).join(', ')}, are not allowed at the top level`);
    const core = this.expand(s, new Set());
    const c = (this.c = new Ctx(this.env));
    const e = this.trans(core, new Map());
    const T = c.app('tru');
    this.openBudget = 100000;
    this.groundLemmas = { G: T, n: 1 };
    let r;
    try { r = this.simp(new Context(this, T), e); } finally { this.groundLemmas = null; }
    const v = r ? r.to : e;
    const str = this.constStr(v);
    if (str === null) fail(`could not evaluate to a constant; simplified to ${this.nq(v)}`);
    const pf = this.use('trud', [this.use('eq_holds', [r ? r.pf : this.eqidd(T, e)])]);
    let k = 1;
    while (this.env.hasThm(`EVAL_${k}`)) k++;
    this.env.addThm(`EVAL_${k}`, c, pf, { local: true });
    return /^'/.test(str) ? str.slice(1) : str;
  }

  // -------------------------------------------------------------------------
  // PROVE-LEMMA

  proveLemma(name, termS, hints = [], { local = false, depth = 0, rule = true } = {}) {
    const thmName = this.freshName(mm0Name(name), 'thm');
    if (this.env.hasThm(thmName)) fail(`${name} already exists`);
    termS = this.macroexpandAll(termS);
    const fv = this.freeVars(termS);
    // variables that only the :use hints mention are variables of the theorem too
    for (const h of hints) if (Array.isArray(h) && h[0] === 'USE' && Array.isArray(h[1])) {
      for (const sp of h[1]) if (Array.isArray(sp) && sp[0] === ':LAW') for (const t of sp.slice(2)) for (const v of this.freeVars(this.macroexpandAll(t))) if (!fv.includes(v)) fv.push(v);
    }
    const core = this.expand(termS, new Set(fv));
    if (depth === 0 && !local) { this.unfired = { by: new Map(), n: 0 }; this.lastFailure = null; this.rewrites = 0; this.recentRules = []; this.lastLoop = null; }
    try {
      return this.proveCore(name, thmName, core, fv, hints, { local, depth, rule });
    } catch (e) {
      // two rules that undo each other can exhaust the JS stack before the depth limit of simp1
      if (e instanceof RangeError) { if (process.env.CANON_DEBUG) console.error('[range]', e.stack.split('\n').slice(0, 40).join('\n')); this.loopFail(); }
      throw e;
    }
  }

  /** Prove `holds term` (a core form over the variables `fv`) as theorem `thmName`. */
  proveCore(name, thmName, core, fv, hints, { local = false, depth = 0, rule = true } = {}) {
    const laws = this.laws ?? [];
    const lawVars = laws.flatMap((l) => l.vars);
    const c = (this.c = new Ctx(this.env, [...fv.map((v) => ({ name: mm0Name(v), sort: this.obj })), ...lawVars.map((v) => ({ name: mm0Name(v), sort: this.obj, bound: true }))]));
    const vm = new Map(fv.map((v, i) => [v, c.vars[i]]));
    if (laws.length) {
      // each law, A. a .. (holds body), is a hypothesis of the theorem
      const lm = new Map([...vm, ...lawVars.map((v, i) => [v, c.vars[fv.length + i]])]);
      for (const l of laws) {
        const t = this.trans(this.expand(this.macroexpandAll(l.body), new Set([...fv, ...l.vars])), lm);
        const concl = l.vars.reduceRight((acc, v) => c.app('al', lm.get(v), acc), c.app('holds', t));
        c.hyps.push({ k: 'hyp', i: c.hyps.length, concl });
      }
      c.law = { key: this.lawKey, hyps: c.hyps, sub: Object.fromEntries(lawVars.map((v) => [mm0Name(v), lm.get(v)])), vars: lawVars.map((v) => lm.get(v)) };
      (this.thmLaw ??= new Map()).set(thmName, this.lawKey);
    }
    const p = this.trans(core, vm);
    const goal = c.app('holds', p);
    const steps = [];
    this.thmBase = thmName;
    if (!depth) this.ihConcls = new Set();
    // :use: the instances of earlier theorems become hypotheses of the goal
    const insts = this.useInstances(hints, fv, vm);
    // :expand: calls of recursive functions to open
    for (const h of hints) if (Array.isArray(h) && h[0] === 'EXPAND') {
      const terms = Array.isArray(h[1]) && h[1].length && typeof h[1][0] !== 'string' ? h[1] : [h[1]];
      for (const t of terms) {
        if (Array.isArray(t) && (t[0] === ':FREE' || t[0] === ':LAMBDAS')) fail(`:expand: ${showS(t[0]).toLowerCase()} is not supported; give the calls to open`);
        const tS = this.macroexpandAll(t);
        for (const v of this.freeVars(tS)) if (!vm.has(v)) fail(`:expand: ${v.toLowerCase()} is not a variable of the theorem`);
        const e = this.trans(this.expand(tS, new Set(fv)), vm);
        if (this.fnOfMM0(this.tname(e))?.kind !== 'rec') fail(`:expand: ${showS(t).toLowerCase()} is not a call of a recursive function`);
        (this.expandSet ??= new Set()).add(e);
      }
    }
    // :cases (t1 ..): each goal is split on each term (also in the cases of an induction)
    const savedCases = [this.caseTermsAll, this.caseTermsCur];
    const ch = hints.find((h) => Array.isArray(h) && h[0] === 'CASES');
    this.caseTermsAll = ch ? (Array.isArray(ch[1]) ? ch[1] : []).map((t) => this.trans(this.expand(this.macroexpandAll(t), new Set(fv)), vm)) : null;
    this.caseTermsCur = this.caseTermsAll;
    try {
      return this.proveCore1(name, thmName, c, goal, p, vm, fv, insts, steps, hints, { local, depth, rule });
    } finally { [this.caseTermsAll, this.caseTermsCur] = savedCases; }
  }

  proveCore1(name, thmName, c, goal, p, vm, fv, insts, steps, hints, { local, depth, rule }) {
    // 1. try simplification alone (with the :use instances as hypotheses)
    const T = c.app('tru');
    let pf = this.withInsts(T, p, insts.map((b) => b()), (q) => this.proveBySimp(new Context(this, T), q, steps));
    if (pf) pf = this.use('trud', [pf]);
    else {
      // 2. induction: the instances are hypotheses of each case's goal, not of
      // the induction predicate (they are instantiated at the case's variables)
      const hint = hints.find((h) => Array.isArray(h) && h[0] === 'INDUCT');
      if (hints.some((h) => Array.isArray(h) && h[0] === 'DO-NOT-INDUCT')) fail(`simplification did not finish the proof, and induction is not allowed (:do-not-induct). ${this.checkpoints([{ hyps: [], goal: this.lastStuck }])}`);
      const saved = this.instsAll;
      this.instsAll = insts;
      try { pf = this.induct(p, vm, hint, steps, depth); } finally { this.instsAll = saved; }
    }
    if (insts.length) steps.unshift(`using ${insts.length === 1 ? 'an instance' : `${insts.length} instances`} of earlier theorems`);
    if (pf.concl !== goal) fail('internal: proved the wrong statement');
    this.env.addThm(thmName, c, pf, { local });
    if (!local) (this.thmOf ??= new Map()).set(name, { thm: thmName, fv: fv.map(mm0Name) });
    // (<= 0 (f v1 .. vn)) over distinct variables: a fact for linear arithmetic
    if (!local && !c.law) {
      const th = this.env.thms[this.env.thmId(thmName)];
      const t = th.concl.args[0];
      const tn = (x) => ('t' in x ? this.env.terms[x.t].name : null);
      if (tn(t) === 'NOT' && tn(t.args[0]) === 'LT' && tn(t.args[0].args[1]) === 'ZERO') {
        const call = t.args[0].args[0];
        if ('t' in call && call.args.length && call.args.every((a) => 'v' in a) && new Set(call.args.map((a) => a.v)).size === call.args.length)
          (this.nonnegRules ??= new Map()).set(tn(call), { thm: thmName, vars: call.args.map((a) => th.varNames[a.v]) });
      }
      // (implies h .. (< a b)) or (.. (not (< a b))): a fact for linear
      // arithmetic about each instance of its trigger, a side that is a call
      // mentioning every variable of the theorem, once its hypotheses are
      // relieved (ACL2's :linear rules)
      const lhyps = [];
      let u = t;
      while (tn(u) === 'IMPLIES') { lhyps.push(u.args[0]); u = u.args[1]; }
      const strict = tn(u) === 'LT', ineq = strict ? u : tn(u) === 'NOT' && tn(u.args[0]) === 'LT' ? u.args[0] : null;
      if (ineq) {
        const vs = (x, acc = new Set()) => { if ('v' in x) acc.add(x.v); else (x.args ?? []).forEach((a) => vs(a, acc)); return acc; };
        const all = vs(ineq);
        for (const side of ineq.args) {
          if (!('t' in side) || !side.args.length || vs(side).size !== all.size || this.isConst(side)) continue;
          const head = tn(side);
          if (head === 'ZERO' || head === 'BINARY_PLUS') continue;
          const list = (this.linearRules ??= new Map()).get(head) ?? [];
          list.push({ thm: thmName, name, trigger: side, nargs: th.args.length, strict, lhs: ineq.args[0], rhs: ineq.args[1], hyps: lhyps });
          this.linearRules.set(head, list);
        }
      }
    }
    // register as a (conditional) rewrite rule: (IMPLIES h1 (IMPLIES h2 .. (EQUAL l r)))
    if (!local && rule) {
      const thm = this.env.thms[this.env.thmId(thmName)];
      let t = thm.concl.args[0];
      const hyps = [];
      const tn = (x) => ('t' in x ? this.env.terms[x.t].name : null);
      while (tn(t) === 'IMPLIES') { hyps.push(t.args[0]); t = t.args[1]; }
      // patterns are matched with literal atoms expanded (the simplifier opens them)
      const X = (n) => this.expandAtoms(n);
      if (tn(t) === 'EQUAL' && 't' in t.args[0]) { const lhs = X(t.args[0]), rhs = X(t.args[1]); this.rules.push({ thm: thmName, name, lhs, rhs, hyps: hyps.map(X), perm: isVariant(lhs, rhs), outer: this.hasDefCall(lhs), outerDefs: this.defCalls(lhs) }); }
      else if (tn(t) === 'IFF' && 't' in t.args[0]) { this.rules.push({ thm: thmName, name, lhs: X(t.args[0]), rhs: X(t.args[1]), hyps: hyps.map(X), iff: true }); this.iffCong(); }
      else if ('t' in t && tn(t) !== this.L.T) this.rules.push({ thm: thmName, name, lhs: X(t), rhs: null, hyps: hyps.map(X), outer: this.hasDefCall(X(t)), outerDefs: this.defCalls(X(t)) }); // p -> T for boolean p
      // (not p): also p -> NIL, for p a call that is not an equation or comparison of variables
      if (tn(t) === 'NOT' && 't' in t.args[0]) {
        const q = t.args[0];
        const allVars = q.args.every((a) => 'v' in a);
        if (q.args.length && !(allVars && ['EQUAL', 'LT'].includes(tn(q)))) this.rules.push({ thm: thmName, name, lhs: X(q), rhs: null, neg: true, hyps: hyps.map(X), outer: this.hasDefCall(X(q)), outerDefs: this.defCalls(X(q)) });
      }
    }
    return `${name} proved${steps.length ? ' (' + steps.join('; ') + ')' : ''}.`;
  }

  /** A rule matched the term `e` and its hypothesis `h` was not relieved: kept for the failure report. */
  noteUnfired(rule, e, h, k = 0) {
    if (!rule.name || rule.builtin || !this.unfired || this.unfired.n >= 2000) return;
    let m = this.unfired.by.get(rule);
    if (!m) this.unfired.by.set(rule, (m = new Map()));
    // of the attempts at e, the one that relieved the most hypotheses: the
    // hypothesis it stopped at is the one that is missing
    if (!m.has(e)) { m.set(e, h); (this.unfiredAt ??= new Map()).set(h, k); this.unfired.n++; }
    else if (k > (this.unfiredAt?.get(m.get(e)) ?? 0)) { m.set(e, h); this.unfiredAt.set(h, k); }
  }

  /**
   * A stuck goal as checkpoints, like ACL2's: the simplified goal is a tree of
   * IFs with T at the leaves that are proved; each other leaf is printed as a
   * clause (IMPLIES (AND tests ..) leaf), under the hypotheses `hyps` of its
   * case (strings).
   */
  /**
   * The stuck goal t (a tree of IFs) with each leaf that `prove` closes, as a
   * clause under its tests, replaced by T. At most `limit` leaves are tried.
   */
  refineStuck(t, prove, limit = 8) {
    const c = this.c;
    let tried = 0;
    const go = (t, tests) => {
      if (this.isT(t)) return t;
      if (this.tname(t) === 'IF' && tests.length < 40) {
        const [a, b, e] = t.args;
        const b2 = go(b, [...tests, a]), e2 = go(e, [...tests, c.app('NOT', a)]);
        return b2 === b && e2 === e ? t : c.app('IF', a, b2, e2);
      }
      if (tried++ >= limit) return t;
      const q = tests.reduceRight((acc, h) => c.app('IMPLIES', h, acc), t);
      const st = this.lastStuck;
      let ok = null;
      try { ok = prove(q); } catch (err) { if (!(err instanceof ProverError)) throw err; }
      this.lastStuck = st;
      return ok ? c.app(this.L.T) : t;
    };
    const r = go(t, []);
    return r;
  }

  checkpoints(items, limit = 8) {
    const out = [], detail = [];
    let more = 0;
    const walk = (t, hyps) => {
      if (this.isT(t)) return;
      if (this.tname(t) === 'IF' && hyps.length < 40) {
        const [a, b, c] = t.args, sa = this.nq(a);
        const neg = this.tname(a) === 'NOT' ? this.nq(a.args[0]) : `(NOT ${sa})`;
        walk(b, [...hyps, sa]);
        walk(c, [...hyps, neg]);
        return;
      }
      if (out.length >= limit) { more++; return; }
      // a long conclusion (EQUAL a b) is printed with its sides on separate lines
      const concl = (ind) => {
        const g = this.isF(t) ? 'NIL' : this.nq(t);
        if (g.length <= 64 || t.k !== 'a' || t.args.length !== 2) return g;
        const head = g.slice(1, g.indexOf(' '));
        return `(${head} ${this.nq(t.args[0])}\n${' '.repeat(ind + head.length + 2)}${this.nq(t.args[1])})`;
      };
      detail.push({ hyps: hyps.map((h) => h.toLowerCase()), concl: concl(0).toLowerCase() });
      out.push(!hyps.length ? concl(5) : `(IMPLIES ${hyps.length > 1 ? `(AND ${hyps.join('\n                ')})` : hyps[0]}\n           ${concl(11)})`);
    };
    for (const { hyps, goal } of items) walk(goal, hyps);
    // rules that matched a term still in the checkpoints, and did not fire
    const flat = (x) => x.replace(/\s+/g, ' ');
    const left = flat(out.join(' '));
    const unfired = [], seen = new Set();
    for (const [rule, m] of this.unfired?.by ?? []) {
      if (this.disabled.has(rule.name)) continue;
      for (const [e, h] of m) {
        if (unfired.length >= 4) break;
        const needs = this.nq(h), key = `${rule.name} ${needs}`;
        if (seen.has(key) || !left.includes(flat(this.nq(e)))) continue;
        seen.add(key);
        unfired.push({ rule: rule.name.toLowerCase(), needs: needs.toLowerCase() });
      }
    }
    this.lastFailure = { checkpoints: detail, more, unfired };
    const note = unfired.length ? `\nRules that matched there and did not fire (a hypothesis was not relieved):\n${unfired.map((u) => `  ${u.rule} needs ${u.needs}`).join('\n')}` : '';
    return `${out.length + more === 1 ? 'Checkpoint' : `${out.length + more} checkpoints`} (what is left after simplification):\n${out.map((x, i) => `  ${i + 1}. ${x}`).join('\n')}${more ? `\n  ... and ${more} more` : ''}${note}`;
  }

  /**
   * A proved, enabled, unconditional theorem (R (f v1 .. vn)) for a recognizer
   * R (an MM0 name such as INTEGERP) and the function of the call t: it is
   * used as a type prescription for f, as ACL2 uses such a rule in its type
   * reasoning. Found in the rewrite rules (so undo needs no extra state).
   */
  typeRule(R, t) {
    if (t.k !== 'a') return null;
    const rules = this.rules;
    let tc = this._typeRules;
    if (!tc || tc.n !== rules.length || tc.last !== rules.at(-1)) {
      tc = this._typeRules = { n: rules.length, last: rules.at(-1), map: new Map() };
      for (const r of rules) {
        const l = r.lhs;
        if (r.rhs !== null || r.hyps.length || !('t' in l) || l.args.length !== 1 || !('t' in l.args[0])) continue;
        const vs = l.args[0].args;
        if (!vs.every((x) => 'v' in x) || new Set(vs.map((x) => x.v)).size !== vs.length) continue;
        const k = l.t + ':' + l.args[0].t;
        if (!tc.map.has(k)) tc.map.set(k, r);
      }
    }
    const r = tc.map.get(this.env.termIds.get(R) + ':' + t.t);
    return r && !(r.name && this.disabled.has(r.name)) ? r : null;
  }

  /** Restrict a substitution (by variable name) to the variables of theorem `name`. */
  subFor(name, sub) {
    const thm = this.env.thms[this.env.thmId(name)];
    return Object.fromEntries(Object.entries(sub).filter(([k]) => thm.varNames.slice(0, thm.args.length).includes(k)));
  }

  /** `NUMBERP e = T` for an instance e of the (numeric) measure of fn. */
  numMeas(fn, e) {
    const T = this.c.app('tru');
    const inst = this.use(fn.meas.typeThm, [], {}, this.c.app('holds', this.c.app(this.L.numRec, e)));
    return this.use('trud', [this.use('hd_bool', [this.use(this.L.boolLemma[this.L.numRec], [], { a: e }), this.a1i(inst, T)])]);
  }

  indFn(name) {
    const fn = this.fnOf(name);
    return fn?.kind === 'rec' && fn.k >= 0 ? fn : this.L.primInd[name] ?? null;
  }

  /** Prove a case of an induction: by simplification, else push it out as a subgoal. */
  proveCase(cx, p, steps, depth) {
    let pf = this.proveBySimp(cx, p, steps);
    if (pf) return pf;
    const stuck = this.lastStuck;
    // as when ACL2 clausifies an induction hypothesis (IMPLIES h c): split on a
    // conjunct of h that is not decided
    if (this.L.ihSplit) { pf = this.ihSplit(cx, p, steps, 2, stuck); if (pf) return pf; this.lastStuck = stuck; }
    if (depth >= 2 || this.noPush) return null;
    try {
      return this.pushSubgoal(cx, p, steps, depth);
    } catch (e) {
      if (!(e instanceof ProverError)) throw e;
      if (typeof process !== 'undefined' && process.env?.NQTHM_DEBUG) console.error('[subgoal failed] ' + e.message);
      this.lastStuck = stuck;
      return null;
    }
  }

  /**
   * The :use hints: (:instance name (v term) ..) or name; closed proofs of the
   * instances (holds ...). Variables not given keep their names (they must be
   * variables of the goal).
   */
  useInstances(hints, fv, vm) {
    const out = [];
    for (const h of hints) {
      if (!Array.isArray(h) || h[0] !== 'USE') continue;
      let specs = h[1];
      if (!Array.isArray(specs) || specs[0] === ':INSTANCE' || specs[0] === 'INSTANCE') specs = [specs];
      for (const sp of specs) {
        if (Array.isArray(sp) && sp[0] === ':LAW') {
          const law = this.c.law, k = Number(sp[1]?.num ?? sp[1]);
          const hyp = law?.hyps[k];
          if (!hyp) fail(`:use: no interface law ${k}`);
          const ts = sp.slice(2).map((t) => this.trans(this.expand(this.macroexpandAll(t), new Set(fv)), vm));
          out.push((m = (x) => x) => {
            let cur = hyp;
            for (const tt of ts) {
              if (this.tname(cur.concl) !== 'al') fail(':use: too many arguments for an interface law');
              const [x, body] = cur.concl.args;
              cur = this.use('ax_mp', [this.use('eale', [this.substEq(x, m(tt), body).pf]), cur]);
            }
            return cur;
          });
          continue;
        }
        const inst = Array.isArray(sp) && (sp[0] === ':INSTANCE' || sp[0] === 'INSTANCE');
        const name = inst ? sp[1] : sp;
        const th = typeof name === 'string' && this.thmOf?.get(name);
        if (!th) fail(`:use: ${showS(name).toLowerCase()} is not a theorem`);
        const subst = {};
        for (const pr of inst ? sp.slice(2) : []) {
          if (!Array.isArray(pr) || pr.length !== 2 || typeof pr[0] !== 'string') fail(`:use: bad substitution ${showS(pr)}`);
          const core = this.expand(this.macroexpandAll(pr[1]), new Set(fv));
          subst[mm0Name(pr[0])] = this.trans(core, vm);
        }
        for (const v of th.fv) if (!(v in subst)) {
          const g = [...vm.keys()].find((x) => mm0Name(x) === v);
          if (!g) fail(`:use: give a value for ${v.toLowerCase()} in the instance of ${name.toLowerCase()}`);
          subst[v] = vm.get(g);
        }
        out.push((m = (x) => x) => this.use(th.thm, [], Object.fromEntries(Object.entries(subst).map(([k, v]) => [k, m(v)]))));
      }
    }
    return out;
  }

  /**
   * `G -> holds goal` by proving the goal with the instances `insts` (closed
   * proofs of `holds i`) as hypotheses, placed inside the goal's own leading
   * hypotheses (so that their conditions are decided knowing those):
   * prove(IMPLIES h1 .. (IMPLIES i1 .. c)) gives it; or null.
   */
  withInsts(G, goal, insts, prove) {
    if (!insts.length) return prove(goal);
    const c = this.c, hs = [];
    let C = goal;
    while (this.tname(C) === 'IMPLIES') { hs.push(C.args[0]); C = C.args[1]; }
    const inner = insts.reduceRight((acc, ip) => c.app('IMPLIES', ip.concl.args[0], acc), C);
    const q = hs.reduceRight((acc, h) => c.app('IMPLIES', h, acc), inner);
    const pq = prove(q);
    if (!pq) return null;
    const rebuild = (G1, r, k) => {
      if (k === hs.length) { for (const ip of insts) r = this.use('IMPLIES_mp', [r, this.a1i(ip, G1)]); return r; }
      const hh = c.app('holds', hs[k]);
      const r2 = this.use('IMPLIES_mp', [this.use('anwl', [r], { b: hh }), this.use('anr', [], { a: G1, b: hh })]);
      return this.impIntro(G1, hs[k], rebuild(c.app('an', G1, hh), r2, k + 1));
    };
    return rebuild(G, pq, 0);
  }

  /** Prove `G -> holds p` by cases on an undecided hypothesis conjunct of an induction hypothesis; or null. */
  ihSplit(cx, p, steps, budget, stuck = null) {
    if (budget <= 0 || !this.ihConcls?.size) return null;
    const c = this.c, atoms = [], seen = new Set();
    const conj = (h) => {
      const n = this.tname(h);
      if (n === 'AND' || (n === 'IF' && this.isF(h.args[2]))) { conj(h.args[0]); conj(h.args[1]); return; }
      if (n === 'NOT') return conj(h.args[0]);
      if (n === 'IF' && this.isF(h.args[1]) && this.isT(h.args[2])) return conj(h.args[0]);
      if (h.k !== 'a' || seen.has(h)) return;
      seen.add(h);
      if (!cx.find(c.app('holds', h)) && !cx.find(c.app('not', c.app('holds', h)))) atoms.push(h);
    };
    // hypotheses of (IMPLIES h c), (IF h c T) and (IF h T c) (that is, c unless h), nested
    const hyps = (t, d = 0) => {
      const n = this.tname(t);
      if (d > 6) return;
      if (n === 'IMPLIES' || (n === 'IF' && this.isT(t.args[2]))) { conj(t.args[0]); hyps(t.args[1], d + 1); }
      else if (n === 'IF' && this.isT(t.args[1])) { conj(t.args[0]); hyps(t.args[2], d + 1); }
    };
    for (const f of cx.facts) if (this.ihConcls.has(f.concl) && this.tname(f.concl) === 'holds') hyps(f.concl.args[0]);
    // only atoms about the goal: one of their (non-variable) arguments occurs in p
    const sub = new Set(), walk = (x) => { if (x.k === 'a' && !sub.has(x)) { sub.add(x); x.args.forEach(walk); } };
    walk(p);
    if (stuck) walk(stuck);
    const rel = atoms.filter((a) => a.args.some((x) => x.k === 'a' && x.args.length && sub.has(x)));
    for (const a of rel.slice(0, 3)) {
      const ha = c.app('holds', a);
      const cT = this.assume(cx, ha), cF = this.assume(cx, c.app('not', ha));
      const pT = this.proveBySimp(cT, p, steps) ?? this.ihSplit(cT, p, steps, budget - 1, this.lastStuck);
      if (!pT) continue;
      const pF = this.proveBySimp(cF, p, steps) ?? this.ihSplit(cF, p, steps, budget - 1, this.lastStuck);
      if (!pF) continue;
      return this.use('casesd', [this.use('exp', [pT]), this.use('exp', [pF])]);
    }
    return null;
  }

  /** Expression -> core form, naming variables/dummies with `names` (a Map). */
  toCore(e, names, gen) {
    const g = gen.find((x) => x.term === e);
    if (g) return { v: g.name };
    if (e.k !== 'a') return { v: names.get(e) };
    return { app: this.env.terms[e.t].name, args: e.args.map((a) => this.toCore(a, names, gen)) };
  }

  /**
   * Prove `G -> holds p` by proving the simplified goal, with the case
   * hypotheses, as a separate lemma (after generalizing a subterm that blocks
   * induction), then instantiating it.
   */
  pushSubgoal(cx, p, steps, depth) {
    const c = this.c;
    const r = this.simp(cx, p);
    const q = r ? r.to : p;
    // the case hypotheses that are Nqthm literals
    const lits = [];
    const walk = (G) => {
      if (this.tname(G) === 'an') { walk(G.args[0]); walk(G.args[1]); return; }
      const f = cx.find(G);
      if (!f) return;
      if (this.tname(G) === 'holds') lits.push({ term: G.args[0], pf: f });
      else if (this.tname(G) === 'not' && this.tname(G.args[0]) === 'holds')
        lits.push({ term: c.app('NOT', G.args[0].args[0]), pf: this.use('NOT_holds', [this.use('nhd_F', [f])]) });
    };
    walk(cx.G);
    // generalize the first non-variable measured argument of a recursive call, if
    // no recursive call is on a variable
    const calls = [], blocked = [];
    const scan = (e) => {
      if (e.k !== 'a') return;
      const fn = this.indFn(this.tname(e));
      if (fn) (e.args[fn.k].k !== 'a' ? calls : blocked).push(e.args[fn.k]);
      e.args.forEach(scan);
    };
    scan(q);
    const gen = [];
    if (!calls.length) {
      const t = blocked.find((a) => this.shellOf(a) === null);
      if (t) gen.push({ term: t, name: 'G' + (this.genCount = (this.genCount ?? 0) + 1), num: this.numProof(t) });
    }
    // name the variables
    const names = new Map(), used = new Set();
    const vars = [];
    const nameVars = (e) => {
      if (gen.some((g) => g.term === e)) return;
      if (e.k !== 'a') {
        if (!names.has(e)) { let n = e.name.replace(/[^A-Za-z0-9_]/g, '') || 'V'; while (used.has(n)) n += '1'; used.add(n); names.set(e, n); vars.push(n); }
        return;
      }
      e.args.forEach(nameVars);
    };
    gen.forEach((g) => used.add(g.name));
    nameVars(q);
    const qVars = new Set(vars);
    // keep the hypotheses whose variables all occur in the goal
    const keep = lits.filter((l) => {
      const before = vars.length;
      const ok = (() => { const s = []; const f = (e) => { if (gen.some((g) => g.term === e)) return; if (e.k !== 'a') s.push(e); else e.args.forEach(f); }; f(l.term); return s.every((x) => names.has(x)); })();
      return ok && vars.length === before;
    });
    let core = this.toCore(q, names, gen);
    for (const g of gen) if (g.num) core = { app: 'IMPLIES', args: [{ app: this.L.numRec, args: [{ v: g.name }] }, core] };
    for (let i = keep.length - 1; i >= 0; i--) core = { app: 'IMPLIES', args: [this.toCore(keep[i].term, names, gen), core] };
    const fv = [...qVars, ...gen.map((g) => g.name)];
    // prove it as a local lemma
    const sub = `${this.thmBase}_sub${(this.subCount = (this.subCount ?? 0) + 1)}`;
    const saved = { c: this.c, base: this.thmBase };
    let msg;
    try { msg = this.proveCore(sub, sub, core, fv, [], { local: true, depth: depth + 1 }); } finally { this.c = saved.c; this.thmBase = saved.base; }
    steps.push(`subgoal ${gen.length ? `generalizing ${this.nq(gen[0].term)} to ${gen[0].name}, ` : ''}${msg.replace(/^\S+ proved ?/, '').replace(/[().]/g, '') || 'by simplification'}`);
    // instantiate it back
    const back = new Map([...names].map(([e, n]) => [n, e]));
    gen.forEach((g) => back.set(g.name, g.term));
    const target = c.app('holds', this.trans(core, back));
    let pf = this.a1i(this.use(sub, [], {}, target), cx.G);
    for (const l of keep) pf = this.use('IMPLIES_mp', [pf, l.pf]);
    for (const g of gen) if (g.num) pf = this.use('IMPLIES_mp', [pf, this.use('holds_eqT', [this.a1i(g.num, cx.G)])]);
    return r ? this.use('mpbird', [this.use('holdseqd', [r.pf]), pf]) : pf;
  }

  /** A proof of `G -> holds t` for facts known without rewriting: hypotheses, and
   *  the well-foundedness facts `(LESSP (COUNT (CDR x)) (COUNT x))` etc. */
  knownHolds(cx, t) {
    const f = cx.find(this.c.app('holds', t));
    if (f) return f;
    const L = this.L;
    const k = L.knownHolds?.(this, cx, t);
    if (k) return k;
    if (this.tname(t) === L.lt && this.tname(t.args[0]) === L.count && this.tname(t.args[1]) === L.count) {
      const acc = t.args[0].args[0], a = t.args[1].args[0];
      const an = this.tname(acc);
      if (L.accessors[an] && acc.args[0] === a) {
        const [rec, pol, lemma] = L.accessors[an];
        const r = this.c.app('holds', this.c.app(rec, a));
        const g = cx.find(pol ? r : this.c.app('not', r));
        if (g) return this.use(lemma, [g]);
      }
    }
    return null;
  }

  /** Rebuild a closed expression (from another declaration context) in the current one. */
  reexpr(e) {
    if (e.k !== 'a') fail('internal: reexpr of a non-closed expression');
    return this.c.app(e.t, ...e.args.map((x) => this.reexpr(x)));
  }

  /**
   * A closed fact proved once and reused: if the local theorem `name` does
   * not exist yet, build its proof (in a fresh context with no variables) and
   * add it. Returns an instance of it in the current context.
   */
  lemmaOnce(name, build) {
    if (!this.env.hasThm(name)) {
      const saved = this.c;
      const c = (this.c = new Ctx(this.env));
      try { this.env.addThm(name, c, build(), { local: true }); } finally { this.c = saved; }
    }
    return this.use(name);
  }

  /** Simplify a closed term: {to, pf: e = to} (no hypotheses), or null. */
  simpClosed(e) {
    const T = this.c.app('tru');
    const saved = this.openBudget;
    this.openBudget = 100000;
    try {
      const r = this.simp(new Context(this, T), e);
      return r ? { to: r.to, pf: this.use('trud', [r.pf]) } : null;
    } finally { this.openBudget = saved; }
  }

  /** Prove `G -> holds p` by simplification; returns null if p does not simplify to T. */
  proveBySimp(cx, p, steps) {
    // a :cases hint: prove (IF t p p) instead, which the simplifier splits on t, and get p by IF_same
    const terms = this.caseTermsCur;
    if (terms?.length && this.env.hasThm('IF_same')) {
      const c = this.c;
      let q = p, eq = null;
      for (const t of terms) {
        const e = this.a1i(this.use('IF_same', [], { a: t, b: q }), cx.G);
        q = c.app('IF', t, q, q);
        eq = eq ? this.use('eqtrd', [e, eq]) : e;
      }
      this.caseTermsCur = null;
      let pq;
      try { pq = this.proveBySimp(cx, q, steps); } finally { this.caseTermsCur = terms; }
      return pq && this.use('mpbird', [this.use('holdseqd', [this.use('eqcomd', [eq])]), pq]);
    }
    this.openBudget = 400; // bound the number of openings of recursive functions
    const r = this.simp(cx, p);
    const to = r ? r.to : p;
    if (this.isT(to)) return r ? this.use('holds_eqT', [r.pf]) : this.a1i(this.use('holds_TRUE'), cx.G);
    const f = this.knownHolds(cx, to) ?? this.L.refute?.(this, cx, to) ?? this.refuteByHyps(cx, to) ?? this.proveTreeByHyps(cx, to);
    if (f) return r ? this.use('mpbird', [this.use('holdseqd', [r.pf]), f]) : f;
    if (process.env.CANON_DEBUG) console.error("[leaf]", this.nq(to), "||", cx.facts.map((x) => this.nq(x.concl)).join(" ; ").slice(0, +(process.env.LEAFN ?? 600)));
    this.lastStuck = to;
    return null;
  }

  /**
   * `G -> holds p` when a hypothesis of the context, rewritten without using
   * itself, contradicts itself: a fact (not (holds X)) where X rewrites to T, or
   * (holds X) where X rewrites to NIL. As ACL2 rewrites each literal of a clause
   * assuming the others, this lets a rule fire on a hypothesis whose conditions
   * are hypotheses after it. Only facts about a call that an enabled rule can
   * rewrite are tried.
   */
  refuteByHyps(cx, p) {
    if (this.designB || this.skipFact || !this.rules.length) return null;
    const c = this.c;
    const candidate = (k) => {
      const neg = this.tname(k) === 'not' && this.tname(k.args[0]) === 'holds';
      if (!neg && this.tname(k) !== 'holds') return false;
      const X = neg ? k.args[0].args[0] : k.args[0];
      return X.k === 'a' && this.rulesFor(X.t).some((r) => !r.iff && !(r.name && this.disabled.has(r.name)));
    };
    if (!cx.facts.some((f) => candidate(f.concl))) return null;
    const direct = this.refuteByHyps1(cx, p);
    if (direct || this.isF(p) || this.isT(p)) return direct;
    // with the goal's negation assumed too, as a clause's literals are: a
    // contradiction there proves p
    const np = c.app('not', c.app('holds', p));
    const cx2 = this.assume(cx, np);
    const q = this.refuteByHyps1(cx2, p);
    if (!q) return null;
    const hp = c.app('holds', p);
    return this.use('casesd', [this.a1i(this.use('id', [], { a: hp }), cx.G), this.use('exp', [q])]);
  }

  refuteByHyps1(cx, p) {
    const c = this.c;
    let tried = 0;
    for (const f of cx.facts) {
      const k = f.concl;
      const neg = this.tname(k) === 'not' && this.tname(k.args[0]) === 'holds';
      if (!neg && this.tname(k) !== 'holds') continue;
      const X = neg ? k.args[0].args[0] : k.args[0];
      if (X.k !== 'a' || !this.rulesFor(X.t).some((r) => !r.iff && !(r.name && this.disabled.has(r.name)))) continue;
      if (++tried > 8) break;
      this.skipFact = X;
      let r;
      try { r = this.simp(cx, X, { skipFact: ++this.skipCount }, 0); } finally { this.skipFact = null; }
      if (!r) continue;
      const A = c.app('holds', X), B = c.app('holds', p);
      if (neg && this.isT(r.to)) return this.use('sylc', [this.use('absurd', [], { a: A, b: B }), f.pf, this.use('holds_eqT', [r.pf])]);
      if (!neg && this.isF(r.to)) {
        const nA = this.env.conv(c.app('im', cx.G, c.app('not', A)), this.use('syl', [this.use('notnot1', [], { a: c.app('eq', X, this.F) }), r.pf]));
        return this.use('sylc', [this.use('absurd', [], { a: A, b: B }), nA, f.pf]);
      }
    }
    return null;
  }

  /**
   * `G -> holds t` for t a tree of IFs whose leaves are T or closed by
   * refuteByHyps in their case (the tests on the path assumed); or null. Only
   * tried when a test of the tree is a call that an enabled rule can rewrite.
   */
  proveTreeByHyps(cx, t) {
    if (this.designB || this.skipFact || this.tname(t) !== 'IF') return null;
    const tests = [];
    let leaves = 0;
    const scan = (x) => { if (this.tname(x) === 'IF') { tests.push(x.args[0]); scan(x.args[1]); scan(x.args[2]); } else leaves++; };
    scan(t);
    if (leaves > 16) return null;
    const ruled = (x) => x.k === 'a' && this.rulesFor(x.t).some((r) => !r.iff && !(r.name && this.disabled.has(r.name)));
    if (!tests.some(ruled)) return null;
    const go = (cx, x) => {
      if (this.isT(x)) return this.a1i(this.use('holds_TRUE'), cx.G);
      if (this.tname(x) !== 'IF') return this.knownHolds(cx, x) ?? this.refuteByHyps(cx, x);
      const [a, b, c] = x.args, ha = this.c.app('holds', a), na = this.c.app('not', ha);
      const cxT = this.assume(cx, ha);
      const pb = go(cxT, b);
      if (!pb) return null;
      const cxF = this.assume(cx, na);
      const pc = go(cxF, c);
      if (!pc) return null;
      const eT = this.use('IF_hd', [cxT.find(ha)], { b, c }), eF = this.use('IF_nhd', [cxF.find(na)], { b, c });
      const hT = this.use('mpbird', [this.use('holdseqd', [eT]), pb]), hF = this.use('mpbird', [this.use('holdseqd', [eF]), pc]);
      return this.use('casesd', [this.use('exp', [hT]), this.use('exp', [hF])]);
    };
    return go(cx, t);
  }

  induct(p, vm, hint, steps, depth = 0) {
    const c = this.c, env = this.env;
    // choose the induction: from the hint or the first recursive call on a variable
    let call = null;
    const findCalls = (e, out) => {
      if (e.k !== 'a') return out;
      const fn = this.indFn(env.terms[e.t].name);
      if (fn && e.args[fn.k].k === 'v') out.push({ fn, e });
      e.args.forEach((a) => findCalls(a, out));
      return out;
    };
    if (hint) {
      const h = this.trans(this.expand(hint[1], new Set(vm.keys())), vm);
      call = findCalls(h, [])[0];
      if (!call) fail(`bad induction hint ${showS(hint)}`);
    } else {
      // as ACL2 does, prefer a call whose changing arguments are distinct variables
      // (the induction can then generalize them); otherwise the first call
      const cands = findCalls(p, []);
      const unflawed = ({ fn, e }) => {
        if (!fn.calls || !fn.nqFormals) return true;
        const changing = fn.nqFormals.map((f, i) => i).filter((i) => fn.calls.some((cl) => cl.args[i]?.v !== fn.nqFormals[i]));
        const vs = changing.map((i) => e.args[i]);
        return vs.every((x) => x.k === 'v') && new Set(vs).size === vs.length;
      };
      // and of those inducting on the same variable, the one that changes the most
      // arguments (it subsumes the others, as when ACL2 merges induction schemes)
      const changes = ({ fn }) => fn.calls && fn.nqFormals ? fn.nqFormals.filter((f, i) => fn.calls.some((cl) => cl.args[i]?.v !== f)).length : 0;
      const ok = cands.filter(unflawed);
      call = ok[0] ?? cands[0];
      for (const x of ok) if (x.e.args[x.fn.k] === call.e.args[call.fn.k] && changes(x) > changes(call)) call = x;
    }
    if (!call) fail(`simplification did not finish the proof, and there is no recursive call to induct on. ${this.checkpoints([{ hyps: [], goal: this.lastStuck }])}`);
    const { fn, e: callE } = call;
    const v = callE.args[fn.k];
    // other arguments that change in the recursive calls (e.g. an accumulator or
    // a machine state) are generalized: the induction predicate is
    // P(x) = A. s1 .. sn (holds p), so that the hypotheses can be instantiated
    // with the arguments of each call
    const occ = (x, y) => x === y || (y.k === 'a' && y.args.some((z) => occ(x, z)));
    const coreHas = (x, f) => x.v === f || (x.args ?? []).some((y) => coreHas(y, f)) || (x.self ?? []).some((y) => coreHas(y, f));
    const gens = [];
    fn.nqFormals.forEach((f, i) => {
      const u = callE.args[i];
      if (i === fn.k || u.k !== 'v' || u === v || gens.some((g) => g.u === u)) return;
      if (callE.args.some((a, j) => j !== i && occ(u, a))) return;
      if (fn.calls.every((cl) => cl.args[i]?.v === f)) return;
      if (fn.meas?.core && coreHas(fn.meas.core, f)) return;
      gens.push({ u, i, S: c.dummy(this.obj, u.name), T: c.dummy(this.obj, u.name + '0') });
    });
    steps.push(`induction on ${v.name} as in ${fn.name}${gens.length ? `, generalizing ${gens.map((g) => g.u.name).join(', ')}` : ''}`);
    const X = c.dummy(this.obj, v.name), Y = c.dummy(this.obj, v.name + '1');
    // S: the generic values in the cases; T: the binders of the predicate
    const pG = gens.reduce((q, g) => this.substEq(g.u, g.S, q).to, p);
    const pT = gens.reduce((q, g) => this.substEq(g.u, g.T, q).to, p);
    const pAt = (t) => this.substEq(v, t, pG).to;
    const pX = pAt(X), pY = pAt(Y);
    const F = (t) => gens.reduceRight((acc, g) => c.app('al', g.T, acc), c.app('holds', this.substEq(v, t, pT).to));
    const ha = gens.length ? this.substEq(X, v, F(X)).pf : this.use('holdseqd', [this.substEq(X, v, pX).pf]);
    const hy = gens.length ? this.substEq(X, Y, F(X)).pf : this.use('holdseqd', [this.substEq(X, Y, pX).pf]);
    // the measure: COUNT, or the function's explicit measure as a function of the induction variable
    const explicit = fn.meas && fn.meas.rel !== 'COUNT';
    let mF = null, betaM = null, hm = null;
    if (explicit) {
      if (callE.args.some((a, i) => i !== fn.k && this.substEq(v, X, a).to !== a)) fail(`induction as in ${fn.name}: the other arguments must not mention ${v.name}`);
      const w = c.dummy(this.obj, 'w');
      const mBody = this.trans(fn.meas.core, new Map(fn.nqFormals.map((f, i) => [f, i === fn.k ? w : callE.args[i]])));
      mF = c.app('lam', w, mBody);
      betaM = (t) => this.use('lam_betai', [this.substEq(w, t, mBody).pf]);
      const MX = this.substEq(w, X, mBody).to;
      const ordMX = fn.meas.rel === 'LESSP' ? this.use('ORDINALP_num', [this.numMeas(fn, MX)]) : this.use(fn.meas.typeThm, [], {}, c.app('holds', c.app(this.L.ordP, MX)));
      hm = this.use('mpbir', [this.mp('holdseq', this.mp(`${this.L.ordP}eq`, betaM(X))), ordMX]);
    }
    const LG = this.L;
    const L = (t) => explicit ? c.app('holds', c.app(LG.ordLt, c.app('app', mF, t), c.app('app', mF, X)))
      : c.app('holds', c.app(LG.lt, c.app(LG.count, t), c.app(LG.count, X)));
    const IH = c.app('al', Y, c.app('im', L(Y), F(Y)));
    const cx0 = new Context(this, IH, [{ concl: IH, pf: this.use('id', [], { a: IH }) }]);
    // the :use instances, at the case's variables; each leaf goal gets them as hypotheses
    const atX = (t) => gens.reduce((q, g) => this.substEq(g.u, g.S, q).to, this.substEq(v, X, t).to);
    const builders = this.instsAll ?? [];
    this.instsAll = null; // (not for subgoals)
    let instsX = null;
    const W = (cx, prove) => this.withInsts(cx.G, pX, (instsX ??= builders.map((b) => b(atX))), prove);
    if (this.caseTermsAll) this.caseTermsCur = this.caseTermsAll.map((t) => gens.reduce((q, g) => this.substEq(g.u, g.S, q).to, this.substEq(v, X, t).to));
    // the formals of fn, instantiated by the call (with v := X)
    const fm = new Map(fn.nqFormals.map((f, i) => [f, gens.find((g) => g.i === i)?.S ?? this.substEq(v, X, callE.args[i]).to]));
    const stuck = [];
    // The cases: split on the governing tests of the recursive calls, in order; in
    // each case, an induction hypothesis for each call whose tests all hold there.
    const split = (cx, path, shown = []) => {
      const stuckHere = () => { stuck.push({ hyps: shown, goal: this.lastStuck }); return null; };
      const live = fn.calls.map((cl, j) => [cl, j]).filter(([cl]) => cl.govs.every((g) => !path.has(key(g.test)) || path.get(key(g.test)) === g.pol));
      const next = live.flatMap(([cl]) => cl.govs).find((g) => !path.has(key(g.test)));
      if (!next) {
        if (!live.length) return W(cx, (g) => this.proveCase(cx, g, steps, depth)) ?? stuckHere();
        // add induction hypotheses for each recursive call of this case
        let cx2 = cx;
        const ihList = [];
        live.forEach(([cl, j]) => {
          let lt, a;
          if (explicit) {
            a = this.trans(cl.args[fn.k], fm);
            let p = this.a1i(this.use(fn.meas.termThms[j], [], this.subFor(fn.meas.termThms[j], Object.fromEntries(fn.formals.map((f, i) => [f, fm.get(fn.nqFormals[i])])))), cx2.G);
            for (const gv of cl.govs) {
              const tt = this.trans(gv.test, fm);
              const f = cx2.find(gv.pol ? c.app('holds', tt) : c.app('not', c.app('holds', tt)));
              p = this.use('IMPLIES_mp', [p, gv.pol ? f : this.use('NOT_holds', [this.use('nhd_F', [f])])]);
            }
            const [Ma, Mb] = p.concl.args[1].args[0].args;
            if (fn.meas.rel === 'LESSP') p = this.use('ord_lt_lessp', [this.numMeas(fn, Ma), this.numMeas(fn, Mb), p]);
            lt = this.use('mpbird', [this.use('holdseqd', [this.use(`${LG.ordLt}eqd`, [this.a1i(betaM(a), cx2.G), this.a1i(betaM(X), cx2.G)])]), p]);
          } else {
          const gi = fn.guards[j];
          const test = this.trans(gi.test, fm);
          let gpf;
          if (!gi.viaNot) gpf = cx2.find(gi.pol ? c.app('holds', test) : c.app('not', c.app('holds', test))) ?? (gi.pol ? this.knownHolds(cx2, test) : null);
          else {
            const nt = c.app('NOT', test);
            const f = cx2.find(gi.pol ? c.app('not', c.app('holds', nt)) : c.app('holds', nt));
            gpf = f && this.use(gi.pol ? 'NOT_nhd' : 'NOT_hd', [f]);
          }
          lt = this.use(gi.lemma, [gpf]);
          for (const t of gi.trans ?? []) lt = this.use(t, [lt]);
          a = lt.concl.args[1].args[0].args[0].args[0]; // the smaller argument (COUNT a)
          }
          const s = this.substEq(Y, a, c.app('im', L(Y), F(Y)));
          let ih = this.use('mpd', [lt, this.use('rsyl', [cx2.find(IH), this.use('eale', [s.pf])])]);
          for (const g of gens) {
            const body = ih.concl.args[1].args[1];
            ih = this.use('rsyl', [ih, this.use('eale', [this.substEq(g.T, this.trans(cl.args[g.i], fm), body).pf])]);
          }
          ihList.push(ih);
          // as a fact, and as an equation if it is (EQUAL l r)
          const pa = ih.concl.args[1].args[0];
          const rs = this.simp(cx2, pa);
          // a conditional one also simplified without lifting IFs out of its equation (which
          // keeps it usable as a rewrite)
          const rn = this.L.ihNoLift && this.tname(pa) === 'IMPLIES' && !this.eqShaped(rs ? rs.to : pa) ? this.simp(cx2, pa, { noLift: true }) : null;
          cx2 = cx2.withFact(ih.concl.args[1], ih);
          (this.ihConcls ??= new Set()).add(ih.concl.args[1]);
          cx2 = this.saturate(cx2, cx2.facts.at(-1));
          if (rs) { cx2 = cx2.withFact(this.c.app('holds', rs.to), this.use('mpbid', [this.use('holdseqd', [rs.pf]), ih])); this.ihConcls.add(this.c.app('holds', rs.to)); cx2 = this.saturate(cx2, cx2.facts.at(-1)); }
          if (rn && rn.to !== rs?.to && this.eqShaped(rn.to) && !cx2.find(this.c.app('holds', rn.to))) { cx2 = cx2.withFact(this.c.app('holds', rn.to), this.use('mpbid', [this.use('holdseqd', [rn.pf]), ih])); this.ihConcls.add(this.c.app('holds', rn.to)); cx2 = this.saturate(cx2, cx2.facts.at(-1)); }
          // (as a rewrite from left to right, so not when the right side contains the left:
          // saturate has added it the other way round)
          if (pa.k === 'a' && env.terms[pa.t].name === 'EQUAL' && !occursIn(pa.args[0], pa.args[1])) {
            const eqp = this.use('holds_EQUAL', [ih]);
            cx2 = cx2.withFact(eqp.concl.args[1], eqp);
          }
        });
        // the goal's hypotheses: assuming one of them may discharge an induction hypothesis
        this.goalHyps = new Set();
        const conj = (x) => { const n = this.tname(x); if (n === 'AND' || (n === 'IF' && this.isF(x.args[2]))) { conj(x.args[0]); conj(x.args[1]); } else this.goalHyps.add(c.app('holds', x)); };
        for (let g = pX; this.tname(g) === 'IMPLIES'; g = g.args[1]) conj(g.args[0]);
        if (typeof process !== 'undefined' && process.env?.NQTHM_DEBUG) console.error('[leaf facts]', cx2.facts.map((f) => this.env.show(f.concl)).join(' // '));
        // plain simplification first; then (cheaper than the case splits and
        // subgoals of proveCase) the induction hypotheses as hypotheses of the goal
        // (NQTHM_PROF=1: where the time of each leaf goes)
        const t0 = Date.now();
        const stage = (what, ok) => { if (PROF) console.error('[leaf]', what, ok ? 'ok' : 'fail', Date.now() - t0, 'ms'); };
        if (PROF) { prof = { simp1: 0, assume: 0, by: {}, as: {} }; console.error('[leaf] case', [...path].map(([k, v]) => (v ? '' : '!') + k.slice(0, 60)).join(' ')); }
        let pf = null;
        const asHyps = () => W(cx, (goalX) => {
          // as ACL2 does: the induction hypotheses as hypotheses of the goal,
          // (IMPLIES ih1 (IMPLIES ih2 .. p)), simplified together with it
          const st0 = this.lastStuck;
          const q = ihList.reduceRight((acc, ih) => c.app('IMPLIES', ih.concl.args[1].args[0], acc), goalX);
          const qp = this.proveBySimp(cx, q, steps);
          if (!qp) this.lastStuck = st0;
          stage('ihAsHyps', qp);
          return qp ? ihList.reduce((p, ih) => this.use('IMPLIES_mp', [p, ih]), qp) : null;
        });
        const first = this.L.ihAsHyps && ihList.length && IHFIRST;
        if (first) pf = asHyps();
        if (!pf) {
          pf = W(cx2, (g) => this.proveBySimp(cx2, g, steps));
          stage('simp', pf);
          if (PROF && !pf) console.error('[stuck]', this.nq(this.lastStuck), '\n[facts]', cx2.facts.map((x) => this.nq(x.concl)).filter((x) => x.length < 600).join('\n   '));
        }
        if (!pf && !first && this.L.ihAsHyps && ihList.length) pf = asHyps();
        if (!pf) { pf = W(cx2, (g) => this.proveCase(cx2, g, steps, depth)); stage('proveCase', pf); }
        if (PROF) {
          const top = (o, n) => Object.entries(o).sort((x, y) => y[1] - x[1]).slice(0, n);
          console.error('[prof] simp1', prof.simp1, 'assume', prof.assume, top(prof.by, 15).map(([k, v]) => k + ':' + v).join(' '));
          console.error(top(prof.as, 12).map(([k, v]) => '   ' + v + '  ' + k).join('\n'));
          prof = null;
        }
        if (!pf) {
          // report only the leaves of the stuck goal that fail on their own: a
          // leaf that the induction hypotheses close by itself is not where the
          // proof is stuck
          if (depth === 0 && this.lastStuck) {
            const st = this.lastStuck;
            const alone = (q) => this.proveBySimp(cx2, q, steps) ?? (ihList.length ? this.proveBySimp(cx, ihList.reduceRight((acc, ih) => c.app('IMPLIES', ih.concl.args[1].args[0], acc), q), steps) : null);
            this.lastStuck = this.refineStuck(st, alone);
          }
          return stuckHere();
        }
        return pf;
      }
      const kt = key(next.test);
      const tt = this.trans(next.test, fm), ht = c.app('holds', tt);
      // also assume the simplified test (e.g. with a type's kind function opened)
      const rt = this.L.simpTests ? this.simp(cx, tt) : null;
      const withSimp = (cx1, pol) => {
        if (!rt || rt.to === tt) return cx1;
        const last = cx1.facts.find((x) => x.concl === (pol ? ht : c.app('not', ht)));
        const eq = this.use('anwl', [rt.pf], { b: pol ? ht : c.app('not', ht) }); // into the extended context
        const pf = pol ? this.use('mpbid', [this.use('holdseqd', [eq]), last.pf]) : this.use('nhd_eq', [eq, last.pf]);
        const f2 = pol ? c.app('holds', rt.to) : c.app('not', c.app('holds', rt.to));
        if (cx1.find(f2)) return cx1;
        const cx2 = cx1.withFact(f2, pf);
        return this.complete(this.saturate(cx2, cx2.facts.at(-1)));
      };
      const pT = split(withSimp(this.assume(cx, ht), true), new Map([...path, [kt, true]]), [...shown, this.nq(tt)]);
      const pF = split(withSimp(this.assume(cx, c.app('not', ht)), false), new Map([...path, [kt, false]]), [...shown, this.tname(tt) === 'NOT' ? this.nq(tt.args[0]) : `(NOT ${this.nq(tt)})`]);
      if (!pT || !pF) return null;
      return this.use('casesd', [this.use('exp', [pT]), this.use('exp', [pF])]);
    };
    const h = split(cx0, new Map());
    if (!h) {
      fail(`induction on ${this.nq(callE)} did not finish the proof. ${this.checkpoints(stuck)}`);
    }
    let hh = h;
    if (gens.length) {
      // IH -> A. S1 .. Sn (holds p), then rename the binders to T1 .. Tn
      for (const g of [...gens].reverse()) hh = this.use('iald', [hh], { x: g.S });
      const Q = hh.concl.args[1];
      let imp = this.use('id', [], { a: Q });
      for (const g of gens) imp = this.use('rsyl', [imp, this.use('eale', [this.substEq(g.S, g.T, imp.concl.args[1].args[1]).pf])]);
      for (const g of [...gens].reverse()) imp = this.use('iald', [imp], { x: g.T });
      hh = this.use('syl', [imp, hh]);
    }
    let res = explicit ? this.use('meas_ind', [hm, ha, hy, hh], { m: mF }) : this.use('count_ind', [ha, hy, hh]);
    for (const g of gens) res = this.use('ax_mp', [this.use('eale', [this.substEq(g.T, g.u, res.concl.args[1]).pf]), res]);
    return res;
  }

}

/**
 * The linear facts that proved inequalities give about the atom x, in the
 * context with assumptions G: [{x, y, kind: 'lt' | 'le', pf}], where 'lt' is
 * (< x y) and 'le' is (not (< x y)), the form linear arithmetic collects.
 */
Session.prototype.linearFacts = function (x, cx) {
  const out = [];
  if (x.k !== 'a' || this._inLinearRule) return out;
  for (const r of this.linearRules?.get(this.env.terms[x.t].name) ?? []) {
    if (r.name && this.disabled.has(r.name)) continue;
    const subst = [];
    if (!matchE(r.trigger, x, subst) || subst.filter(Boolean).length < r.nargs) continue;
    const th = this.env.thms[this.env.thmId(r.thm)];
    let p = this.a1i(this.use(r.thm, [], {}, this.c.inst(th.concl, subst)), cx.G), ok = true;
    this._inLinearRule = true; // (relieving a hypothesis does not use linear rules again)
    try {
      for (const h of r.hyps) {
        const hp = this.discharge(cx, this.c.inst(h, subst), {}, 0);
        if (!hp) { if (process.env.CANON_DEBUG) console.error('[linear-hyp-fail]', r.name, this.nq(this.c.inst(h, subst))); ok = false; break; }
        const ante = p.concl.args[1].args[0].args[0];
        p = this.use('IMPLIES_mp', [p, this.env.conv(this.c.app('im', cx.G, this.c.app('holds', ante)), hp)]);
      }
    } finally { this._inLinearRule = false; }
    if (!ok) continue;
    const pf = p;
    out.push({ x: this.c.inst(r.lhs, subst), y: this.c.inst(r.rhs, subst), kind: r.strict ? 'lt' : 'le', pf: () => pf });
  }
  return out;
};

/** match against templates whose variables are theorem arguments (no dummies) */
function matchE(tmpl, e, subst) {
  if ('v' in tmpl) { if (subst[tmpl.v]) return subst[tmpl.v] === e; subst[tmpl.v] = e; return true; }
  if (e.k !== 'a' || e.t !== tmpl.t) return false;
  for (let i = 0; i < tmpl.args.length; i++) if (!matchE(tmpl.args[i], e.args[i], subst)) return false;
  return true;
}

/** Keyword arguments `:k v ...` as a Map (keys upcased, without the colon). */
function keywords(list, what) {
  const m = new Map();
  for (let i = 0; i < list.length; i += 2) {
    const k = list[i];
    if (typeof k !== 'string' || !k.startsWith(':')) fail(`${what}: expected a keyword, got ${showS(k)}`);
    if (i + 1 >= list.length) fail(`${what}: missing value for ${k}`);
    m.set(k.slice(1), list[i + 1]);
  }
  return m;
}
const isNil = (x) => x === 'NIL' || (Array.isArray(x) && x.length === 0);

/** `:rule-classes` (defthm) or the lemma-types list (prove-lemma): is it a rewrite rule? */
function rewriteRule(rc) {
  if (rc === undefined) return true;
  if (isNil(rc)) return false;
  const items = Array.isArray(rc) ? rc : [rc];
  for (const it of items) {
    const n = Array.isArray(it) ? it[0] : it;
    if (n !== 'REWRITE' && n !== ':REWRITE') fail(`unsupported rule class ${showS(it)} (only rewrite is supported)`);
  }
  return true;
}

/** `:hints (("Goal" :induct term :use .. :in-theory .. :do-not-induct t))` -> the internal hint list. */
function goalHints(h) {
  const out = [];
  if (isNil(h)) return out;
  if (!Array.isArray(h)) fail('bad :hints');
  for (const g of h) {
    if (!Array.isArray(g) || !(g[0]?.str !== undefined)) fail(`bad hint ${showS(g)}: expected ("Goal" :induct ...)`);
    if (g[0].str.toLowerCase() !== 'goal') fail(`hints for subgoal ${JSON.stringify(g[0].str)} are not supported; use "Goal"`);
    for (const [k, v] of keywords(g.slice(1), 'hint')) {
      if (k === 'INDUCT') out.push(['INDUCT', v]);
      else if (k === 'USE') out.push(['USE', v]);
      else if (k === 'IN-THEORY') out.push(['IN-THEORY', v]);
      else if (k === 'DO-NOT-INDUCT') { if (!isNil(v)) out.push(['DO-NOT-INDUCT']); }
      else if (k === 'EXPAND') out.push(['EXPAND', v]);
      else if (k === 'CASES') out.push(['CASES', v]);
      else fail(`unsupported hint :${k.toLowerCase()} (supported: :induct, :use, :in-theory, :expand, :cases, :do-not-induct)`);
    }
  }
  return out;
}

/** (in-theory (disable n ..)), (in-theory (enable n ..)), (in-theory (e/d (n ..) (m ..))): names of rules or functions, or runes such as (:definition f). */
function theorySpec(session, spec) {
  const names = (xs) => (xs === 'NIL' ? [] : Array.isArray(xs) ? xs : [xs]).map((x) => {
    const n = Array.isArray(x) ? x[1] : x;
    if (typeof n !== 'string') fail(`in-theory: bad name ${showS(x)}`);
    if (!session.fns.has(n) && !session.rules.some((r) => r.name === n)) fail(`in-theory: ${n.toLowerCase()} is not a function or rule`);
    return n;
  });
  let en = [], dis = [];
  if (Array.isArray(spec) && spec[0] === 'DISABLE') dis = names(spec.slice(1));
  else if (Array.isArray(spec) && spec[0] === 'ENABLE') en = names(spec.slice(1));
  else if (Array.isArray(spec) && spec[0] === 'E/D') { en = names(spec[1] ?? []); dis = names(spec[2] ?? []); }
  else fail('in-theory: supported theories are (disable ...), (enable ...) and (e/d (...) (...))');
  return { en, dis };
}

function inTheoryEvent(session, ev) {
  const { en, dis } = theorySpec(session, ev[1]);
  for (const n of en) session.disabled.delete(n);
  for (const n of dis) session.disabled.add(n);
  const parts = [];
  if (en.length) parts.push(`enabled ${en.join(', ')}`);
  if (dis.length) parts.push(`disabled ${dis.join(', ')}`);
  return `theory: ${parts.join('; ') || 'unchanged'}.`;
}

function defunEvent(session, ev) {
  const [, name, formals0, ...rest] = ev;
  const formals = formals0 === 'NIL' ? [] : formals0; // (defun f () body)
  if (typeof name !== 'string' || !Array.isArray(formals) || rest.length === 0) fail('defun: expected (defun name (args) [doc] [declare ...] body)');
  const body = rest.at(-1);
  let measure = null, doc = null;
  let program = false;
  const finish = (msg) => {
    const fn = session.fns.get(name);
    if (fn) { if (doc) fn.doc = doc; fn.evalDef = { formals, body: fromSexp(body) }; }
    return msg;
  };
  for (const x of rest.slice(0, -1)) {
    if (x?.str !== undefined) { doc = x.str; continue; } // docstring
    if (!Array.isArray(x) || x[0] !== 'DECLARE') fail(`defun ${name.toLowerCase()}: unexpected ${showS(x)} before the body`);
    for (const d of x.slice(1)) {
      if (!Array.isArray(d)) fail(`bad declaration ${showS(d)}`);
      if (d[0] === 'XARGS') {
        for (const [k, v] of keywords(d.slice(1), 'xargs')) {
          if (k === 'MEASURE') measure = v;
          else if (k === 'MODE' && v === ':PROGRAM') program = true;
          else if (k === 'MODE' && v === ':LOGIC') continue;
          else if (['GUARD', 'VERIFY-GUARDS', 'MODE', 'GUARD-HINTS'].includes(k)) session.warn(`ignored :${k.toLowerCase()} (${session.L.guardNote})`);
          else fail(`unsupported xargs :${k.toLowerCase()} (supported: :measure)`);
        }
      } else if (!['IGNORE', 'IGNORABLE', 'IRRELEVANT', 'TYPE'].includes(d[0])) fail(`unsupported declaration ${showS(d)}`);
    }
  }
  if (program) {
    // program mode: not part of the logic; only run by the macro evaluator
    if (session.fns.has(name) || session.progFns.has(name) || session.macros.has(name)) fail(`${name} is already defined`);
    session.progFns.set(name, { formals, body: fromSexp(body) });
    return `${name} defined (program mode: usable by macros, not in the logic).`;
  }
  if (!measure) return finish(session.defn(name, formals, body, []));
  if (!session.L.numRec) return finish(session.defn(name, formals, body, [['ORD-LESSP', measure]]));
  // an ACL2 measure is an ordinal; try it as a natural number first (LESSP), then as an ordinal
  const snap = session.snapshot();
  try { return finish(session.defn(name, formals, body, [['LESSP', measure]])); } catch (e) {
    if (!(e instanceof ProverError)) throw e;
    session.restore(snap);
    try { return finish(session.defn(name, formals, body, [['ORD-LESSP', measure]])); } catch (e2) {
      if (!(e2 instanceof ProverError)) throw e2;
      fail(`${e.message}\n(also tried the measure as an ordinal: ${e2.message.split('\n')[0]})`);
    }
  }
}

function defthmEvent(session, ev) {
  const [, name, term, ...rest] = ev;
  if (typeof name !== 'string' || term === undefined) fail('defthm: expected (defthm name term [:rule-classes ..] [:hints ..])');
  const kw = keywords(rest, 'defthm');
  const hints = [];
  let rule = true;
  for (const [k, v] of kw) {
    if (k === 'RULE-CLASSES') rule = rewriteRule(v);
    else if (k === 'HINTS') hints.push(...goalHints(v));
    else if (k === 'INDUCT') hints.push(['INDUCT', v]);
    else if (k === 'DOC') continue;
    else fail(`unsupported defthm keyword :${k.toLowerCase()} (supported: :rule-classes, :hints, :induct)`);
  }
  // :in-theory hints: the theory for this proof only
  const saved = new Set(session.disabled);
  try {
    for (const h of hints) if (h[0] === 'IN-THEORY') {
      const { en, dis } = theorySpec(session, h[1]);
      for (const n of en) session.disabled.delete(n);
      for (const n of dis) session.disabled.add(n);
    }
    return session.proveLemma(name, term, hints, { rule });
  } finally { session.disabled = saved; session.expandSet = null; }
}

const EVENTS = new Set(['DEFN', 'DEFUN', 'PROVE-LEMMA', 'DEFTHM', 'IN-THEORY', 'DEFMACRO', 'DEFCONST', 'PROGN', 'TABLE', 'MAKE-EVENT', 'INCLUDE-BOOK', 'IN-PACKAGE', 'LOCAL', 'DEFXDOC', 'DEFSECTION']);

/** (include-book "name" [:dir :system]): run the book's events (once). */
function includeBookEvent(session, ev, depth) {
  const name = ev[1]?.str;
  if (name === undefined) fail('include-book: expected a book name string');
  const key = name.replace(/\.lisp$/, '');
  if (session.included.has(key)) return `book ${key} is already included (redundant).`;
  const src = session.bookCache.get(key);
  if (src === undefined) fail(`include-book: book ${key} was not loaded (internal: preloadBooks not called)`);
  if (src === null) fail(`include-book: there is no book ${key} (available books are in cannon-lisp/books)`);
  session.included.add(key);
  const msgs = [];
  for (const form of readAll(src)) {
    try { runForm(session, form, msgs, depth + 1); } catch (e) {
      if (e instanceof ProverError) fail(`in book ${key}, event ${showS(form).slice(0, 80)}:\n${e.message}`);
      throw e;
    }
  }
  return `included book ${key} (${msgs.filter((m) => !m.startsWith('warning')).length} events).`;
}

/** (table name key value): key and value are evaluated, as in ACL2. */
function tableEvent(session, ev) {
  const [, name, key, val] = ev;
  if (typeof name !== 'string' || key === undefined || val === undefined) fail('table: expected (table name key value)');
  const E = session.evaluator();
  const k = E.eval(fromSexp(key)), v = E.eval(fromSexp(val));
  if (!session.tables.has(name)) session.tables.set(name, new Map());
  session.tables.get(name).set(JSON.stringify(toSexp(k)), [k, v]);
  return `table ${name} updated.`;
}

/** (make-event form): run form (with state) to compute the event to submit. */
function makeEventForm(session, ev) {
  const E = session.evaluator();
  const r = E.eval(fromSexp(ev[1]), new Map([['STATE', STATE]]));
  // (mv erp event state) / (value event), or an event form directly
  if (r instanceof Cons && r.cdr instanceof Cons && r.cdr.cdr instanceof Cons && r.cdr.cdr.car === STATE) {
    if (r.car !== 'NIL') fail(`make-event: error ${toSexp(r.car)}`);
    return toSexp(r.cdr.car);
  }
  return toSexp(r);
}

/** (defmacro name lambda-list [doc] [(declare ...)] body...) */
function defmacroEvent(session, ev) {
  const [, name, params, ...rest] = ev;
  if (typeof name !== 'string' || !Array.isArray(params) || !rest.length) fail('defmacro: expected (defmacro name (args) body)');
  if (EVENTS.has(name) || session.L.builtin[name] || session.L.reserved?.has(name) || session.fns.has(name) ||
      ['IF', 'QUOTE', 'LET', 'LET*', 'COND', 'CASE', 'AND', 'OR', 'LIST', 'LIST*', 'QUASIQUOTE'].includes(name))
    fail(`${name} is already defined`);
  const body = rest.filter((x, i) => !(x?.str !== undefined && i < rest.length - 1) && !(Array.isArray(x) && x[0] === 'DECLARE'));
  session.macros.set(name, { name, params: fromSexp(params), body: body.map(fromSexp) });
  return `${name} defined (macro).`;
}

/** (defconst *name* term): the value is computed by the macro evaluator. */
function defconstEvent(session, ev) {
  const [, name, term] = ev;
  if (typeof name !== 'string' || !/^\*.+\*$/.test(name) || term === undefined) fail('defconst: expected (defconst *name* term)');
  if (session.consts.has(name)) fail(`${name} is already defined`);
  session.consts.set(name, toSexp(session.evaluator().eval(fromSexp(term))));
  return `${name} defined (constant).`;
}

/** Lowercase Lisp output, except inside strings, characters and |symbols|. */
export function lowerLisp(s) {
  return s.replace(/"(?:[^"\\]|\\.)*"|#\\\S+|\|[^|]*\||[^"#|]+|./g, (m) => (/^["|]|^#\\/.test(m) ? m : m.toLowerCase()));
}

/** Process a sequence of events given as text. Warnings go to session.lastWarnings. */
export function runEvents(session, text) {
  const out = [];
  session.lastWarnings = [];
  for (const ev of readAll(text)) runForm(session, ev, out, 0);
  return out;
}

/** Process one top-level form: an event, a macro call, a progn, or a term to evaluate. */
function runForm(session, ev, out, depth) {
  if (depth > 100) fail('macro expansion does not terminate');
  // macros expanding into events (possibly a progn of events)
  if (Array.isArray(ev) && session.macros.has(ev[0])) return runForm(session, session.macroexpand1(ev), out, depth + 1);
  if (Array.isArray(ev) && ev[0] === 'PROGN') {
    // all or nothing, as in ACL2
    const snap = session.snapshot(), n = out.length;
    let cur;
    try { for (const sub of ev.slice(1)) { cur = sub; runForm(session, sub, out, depth + 1); } } catch (e) {
      session.restore(snap); out.length = n;
      // name the failing event of a (macro-generated) progn, once
      if (e instanceof ProverError && !e.inProgn) {
        const what = Array.isArray(cur) ? `(${String(cur[0]).toLowerCase()} ${typeof cur[1] === 'string' ? cur[1].toLowerCase() : '…'} …)` : String(cur);
        e.message = `in ${what}: ${e.message}`; e.inProgn = true;
      }
      throw e;
    }
    return;
  }
  if (Array.isArray(ev) && ev[0] === 'MAKE-EVENT') return runForm(session, makeEventForm(session, ev), out, depth + 1);
  if (Array.isArray(ev) && ev[0] === 'LOCAL') return runForm(session, ev[1], out, depth + 1);
  session.warnings = [];
  let msg;
  try {
    // anything other than an event is a term to evaluate, as at the ACL2 prompt
    if (!Array.isArray(ev) || !EVENTS.has(ev[0])) { out.push(lowerLisp(session.evaluate(ev))); return; }
    switch (ev[0]) {
      case 'DEFMACRO': msg = defmacroEvent(session, ev); break;
      case 'DEFCONST': msg = defconstEvent(session, ev); break;
      case 'TABLE': msg = tableEvent(session, ev); break;
      case 'INCLUDE-BOOK': msg = includeBookEvent(session, ev, depth); break;
      case 'IN-PACKAGE': msg = `(in-package is accepted; there is one package for user symbols)`; break;
      case 'DEFXDOC': case 'DEFSECTION': msg = `(${ev[0].toLowerCase()} ignored)`; break;
      case 'DEFN': {
        const [, name, formals, body, hints = []] = ev;
        if (!Array.isArray(formals)) fail('defn: bad formals');
        msg = session.defn(name, formals, body, hints);
        break;
      }
      case 'DEFUN': msg = defunEvent(session, ev); break;
      case 'PROVE-LEMMA': {
        const [, name, types = [], term, hints = []] = ev;
        msg = session.proveLemma(name, term, hints, { rule: rewriteRule(types) });
        break;
      }
      case 'DEFTHM': msg = defthmEvent(session, ev); break;
      case 'IN-THEORY': msg = inTheoryEvent(session, ev); break;
      default: fail(`unsupported event ${ev[0].toLowerCase()}`);
    }
  } catch (e) {
    // keep the warnings with the error: they often explain it
    if (e instanceof ProverError && session.warnings.length) {
      session.lastWarnings.push(...session.warnings);
      throw new ProverError(e.message + session.warnings.map((w) => `\nwarning: ${w.message}`).join(''));
    }
    throw e;
  }
  out.push(msg.toLowerCase());
  session.lastWarnings.push(...session.warnings);
  for (const w of session.warnings) out.push(`warning: ${w.message}`);
}
