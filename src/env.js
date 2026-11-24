// The logical environment: terms and theorems (base theory + session),
// hash-consed expressions, a small proof kernel, proof emission to MMB
// proof streams, and printing of new statements as .mm0 text.

import { readCmd, Bytes, PROOF, UNIFY, STMT } from './mmb.js';

// ---------------------------------------------------------------------------
// Templates: statements of terms/theorems, decoded from unify streams.
// Template nodes: {v: i} (argument i), {d: n, sort} (n-th dummy of a def),
// {t: termId, args: [...]}.

export function decodeUnify(bytes, nargs, termArity, dummySorts) {
  let p = 0;
  const heap = [];
  for (let i = 0; i < nargs; i++) heap.push({ v: i });
  let nd = 0;
  const expr = () => {
    const c = readCmd(bytes, p);
    p = c.next;
    switch (c.cmd) {
      case UNIFY.REF: return heap[c.data];
      case UNIFY.TERM: case UNIFY.TERM_SAVE: {
        const node = { t: c.data, args: [] };
        if (c.cmd === UNIFY.TERM_SAVE) heap.push(node);
        const n = termArity(c.data);
        for (let k = 0; k < n; k++) node.args.push(expr());
        return node;
      }
      case UNIFY.DUMMY: {
        const node = { d: nd++, sort: c.data };
        if (dummySorts) dummySorts.push(c.data);
        heap.push(node);
        return node;
      }
      default: throw new Error(`bad unify command ${c.cmd}`);
    }
  };
  const concl = expr();
  const hyps = [];
  for (;;) {
    const c = readCmd(bytes, p);
    p = c.next;
    if (c.cmd === 0) break;
    if (c.cmd !== UNIFY.HYP) throw new Error('bad unify stream');
    hyps.push(expr());
  }
  hyps.reverse();
  return { concl, hyps };
}

// ---------------------------------------------------------------------------
// Expressions, hash-consed within a declaration context. Pointer equality is
// structural equality, which is what the MMB proof checker needs.

export class Ctx {
  /** vars: [{name, sort, bound}] — the declaration's own variables. */
  constructor(env, vars = [], hyps = []) {
    this.env = env;
    this.table = new Map(); // term id -> trie over the argument objects -> expression
    this.count = 0;
    this.vars = vars.map((v, i) => ({ k: 'v', i, name: v.name, sort: v.sort, bound: !!v.bound, id: `v${i}` }));
    this.dummies = [];
    this.hyps = []; // proofs of the declaration's hypotheses
    for (const h of hyps) this.hyps.push({ k: 'hyp', i: this.hyps.length, concl: h });
  }
  var(name) {
    const v = this.vars.find((x) => x.name === name);
    if (!v) throw new Error(`unknown variable ${name}`);
    return v;
  }
  dummy(sort, name) {
    const d = { k: 'd', sort, bound: true, name: name ?? `_${this.dummies.length}`, id: `d${this.dummies.length}` };
    this.dummies.push(d);
    return d;
  }
  /** Build `(t args...)`; `t` is a term name or id. */
  app(t, ...args) { return this.appA(typeof t === 'number' ? t : this.env.termId(t), args); }
  /** The same for a term id and an array of arguments (the hot path: terms are hash-consed here). */
  appA(id, args) {
    const term = this.env.terms[id], n = args.length, targs = term.args;
    if (n !== targs.length) throw new Error(`${term.name}: expected ${targs.length} args, got ${n}`);
    for (let i = 0; i < n; i++) {
      const a = args[i], ta = targs[i];
      if (a.sort !== ta.sort) throw new Error(`${term.name}: arg ${i + 1} has wrong sort`);
      if (ta.bound && !a.bound) throw new Error(`${term.name}: arg ${i + 1} must be a bound variable`);
    }
    let node = this.table.get(id);
    if (!node) this.table.set(id, (node = new Map()));
    for (let i = 0; i < n - 1; i++) {
      let next = node.get(args[i]);
      if (!next) node.set(args[i], (next = new Map()));
      node = next;
    }
    const last = n ? args[n - 1] : null;
    let e = node.get(last);
    if (!e) {
      e = { k: 'a', t: id, args, sort: term.ret.sort, bound: false, id: `a${this.count++}` };
      node.set(last, e);
    }
    return e;
  }
  /** Instantiate a template with a substitution (and dummy instantiation). */
  inst(tmpl, subst, dsubst = []) {
    const go = (n) => {
      if ('v' in n) { const e = subst[n.v]; if (!e) throw new Error('unbound template variable'); return e; }
      if ('d' in n) { const e = dsubst[n.d]; if (!e) throw new Error('unbound dummy'); return e; }
      const as = n.args, out = new Array(as.length);
      for (let i = 0; i < as.length; i++) out[i] = go(as[i]);
      return this.appA(typeof n.t === 'number' ? n.t : this.env.termId(n.t), out);
    };
    return go(tmpl);
  }
}

/** First-order matching of a template against an expression. */
export function match(tmpl, e, subst, dsubst) {
  if ('v' in tmpl) {
    if (subst[tmpl.v]) return subst[tmpl.v] === e;
    subst[tmpl.v] = e;
    return true;
  }
  if ('d' in tmpl) {
    if (!dsubst) return false;
    if (dsubst[tmpl.d]) return dsubst[tmpl.d] === e;
    if (!e.bound || e.sort !== tmpl.sort) return false;
    dsubst[tmpl.d] = e;
    return true;
  }
  if (e.k !== 'a' || e.t !== tmpl.t) return false;
  for (let i = 0; i < tmpl.args.length; i++) if (!match(tmpl.args[i], e.args[i], subst, dsubst)) return false;
  return true;
}

// ---------------------------------------------------------------------------

export class Env {
  /** Build from a parsed base MMB (readMMB output, with names). */
  constructor(base) {
    if (!base.names) throw new Error('base MMB needs a debugging index (names)');
    this.base = base;
    this.sorts = base.sorts;
    this.sortNames = base.names.sorts;
    this.terms = [];
    this.thms = [];
    this.termIds = new Map();
    this.thmIds = new Map();
    this.newStmts = []; // {kind, proofBytes, mm0}
    base.terms.forEach((t, i) => this._addTermRaw({ ...t, name: base.names.terms[i], varNames: base.varNames?.terms[i] }));
    base.thms.forEach((t, i) => this._addThmRaw({ ...t, name: base.names.thms[i], varNames: base.varNames?.thms[i] }));
  }
  /** The theory only grows, so a snapshot is a set of lengths. */
  snapshot() { return { terms: this.terms.length, thms: this.thms.length, stmts: this.newStmts.length }; }
  restore(s) {
    for (const t of this.terms.splice(s.terms)) this.termIds.delete(t.name);
    for (const t of this.thms.splice(s.thms)) this.thmIds.delete(t.name);
    this.newStmts.length = s.stmts;
  }

  sortId(name) { const i = this.sortNames.indexOf(name); if (i < 0) throw new Error(`unknown sort ${name}`); return i; }
  termId(name) { const i = this.termIds.get(name); if (i === undefined) throw new Error(`unknown term ${name}`); return i; }
  thmId(name) { const i = this.thmIds.get(name); if (i === undefined) throw new Error(`unknown theorem ${name}`); return i; }
  hasTerm(name) { return this.termIds.has(name); }
  hasThm(name) { return this.thmIds.has(name); }

  _addTermRaw(t) {
    const id = this.terms.length;
    const term = { ...t, id };
    this.terms.push(term);
    if (t.isDef) {
      term.dummySorts = [];
      term.body = decodeUnify(t.unify, t.args.length, (j) => this.terms[j].args.length, term.dummySorts).concl;
    }
    this.termIds.set(t.name, id);
    return id;
  }
  _addThmRaw(t) {
    const id = this.thms.length;
    const thm = { ...t, id, ...decodeUnify(t.unify, t.args.length, (j) => this.terms[j].args.length) };
    this.thms.push(thm);
    this.thmIds.set(t.name, id);
    return id;
  }

  // -------------------------------------------------------------------------
  // The kernel: applying theorems.

  /**
   * Apply theorem `name`. `hyps` are proofs of its hypotheses (in order),
   * `sub` gives explicit values for variables by name, and `target` (optional)
   * is the expected conclusion. Unassigned bound variables get fresh dummies.
   */
  use(ctx, name, hyps = [], sub = {}, target = null) {
    const thm = this.thms[this.thmId(name)];
    if (hyps.length !== thm.hyps.length) throw new Error(`${name}: expected ${thm.hyps.length} hypotheses, got ${hyps.length}`);
    const subst = new Array(thm.args.length);
    for (const [k, v] of Object.entries(sub)) {
      const i = thm.varNames ? thm.varNames.indexOf(k) : -1;
      if (i < 0 || i >= thm.args.length) throw new Error(`${name}: no variable ${k}`);
      subst[i] = v;
    }
    const fail = (what, tmpl, e) => {
      throw new Error(`${name}: ${what} does not match\n  pattern: ${this.showTmpl(tmpl, thm)}\n  actual:  ${this.show(e)}`);
    };
    if (target && !match(thm.concl, target, subst)) fail('conclusion', thm.concl, target);
    thm.hyps.forEach((h, i) => { if (!match(h, hyps[i].concl, subst)) fail(`hypothesis ${i + 1}`, h, hyps[i].concl); });
    thm.args.forEach((a, i) => {
      if (subst[i]) return;
      if (a.bound) subst[i] = ctx.dummy(a.sort);
      else throw new Error(`${name}: cannot determine variable ${thm.varNames?.[i] ?? i}`);
    });
    const concl = ctx.inst(thm.concl, subst);
    return { k: 'thm', id: thm.id, subst, hyps, concl };
  }

  /**
   * Apply an implication-form theorem `A1 -> ... -> An -> C` (with no hypotheses)
   * to proofs of A1..An, via modus ponens.
   */
  useMP(ctx, name, args, sub = {}) {
    const thm = this.thms[this.thmId(name)];
    const im = this.termId('im');
    // match antecedents against the argument conclusions
    const subst = new Array(thm.args.length);
    for (const [k, v] of Object.entries(sub)) subst[thm.varNames.indexOf(k)] = v;
    let t = thm.concl;
    for (const a of args) {
      if (!t.t === im || t.t !== im) throw new Error(`${name}: too many arguments`);
      if (!match(t.args[0], a.concl, subst)) throw new Error(`${name}: argument does not match\n  pattern: ${this.showTmpl(t.args[0], thm)}\n  actual:  ${this.show(a.concl)}`);
      t = t.args[1];
    }
    const s2 = {};
    thm.varNames.slice(0, thm.args.length).forEach((n, i) => { if (subst[i]) s2[n] = subst[i]; });
    let p = this.use(ctx, name, [], s2);
    for (const a of args) p = this.use(ctx, 'ax_mp', [p, a]);
    return p;
  }

  /** A proof of `target` from a proof of a definitionally equal expression. */
  conv(target, p) {
    return p.concl === target ? p : { k: 'conv', concl: target, p };
  }

  /** Unfold a definition application one step: returns the body instance. */
  unfold(ctx, e, like = null) {
    const term = this.terms[e.t];
    if (!term.isDef) throw new Error(`${term.name} is not a definition`);
    const dsubst = [];
    if (like) match(term.body, like, e.args.slice(), dsubst);
    term.dummySorts.forEach((s, i) => { if (!dsubst[i]) dsubst[i] = ctx.dummy(s); });
    return ctx.inst(term.body, e.args, dsubst);
  }

  // -------------------------------------------------------------------------
  // Printing

  show(e, top = true) {
    if (e.k === 'v' || e.k === 'd') return e.name;
    const t = this.terms[e.t];
    if (e.args.length === 0) return t.name;
    const s = `${t.name} ${e.args.map((a) => this.show(a, false)).join(' ')}`;
    return top ? s : `(${s})`;
  }
  showTmpl(n, decl, top = true) {
    if ('v' in n) return decl.varNames?.[n.v] ?? `v${n.v}`;
    if ('d' in n) return `.d${n.d}`;
    const t = this.terms[n.t];
    if (n.args.length === 0) return t.name;
    const s = `${t.name} ${n.args.map((a) => this.showTmpl(a, decl, false)).join(' ')}`;
    return top ? s : `(${s})`;
  }

  // -------------------------------------------------------------------------
  // Emission of proof streams

  /**
   * Emit the proof stream body of a theorem (hypotheses, proof, END)
   * or of a definition value. Every distinct expression is built once and
   * saved to the heap, so repeated occurrences are pointer-equal.
   */
  emit(ctx, root, isDef = false) {
    const w = new Bytes();
    const heap = new Map();
    let next = 0;
    for (const v of ctx.vars) heap.set(v, next++);
    const expr = (e) => {
      const h = heap.get(e);
      if (h !== undefined) return w.cmd(PROOF.REF, h);
      if (e.k === 'd') { w.cmd(PROOF.DUMMY, e.sort); heap.set(e, next++); return; }
      if (e.k === 'v') throw new Error('variable not on heap');
      for (const a of e.args) expr(a);
      w.cmd(PROOF.TERM_SAVE, e.t);
      heap.set(e, next++);
    };
    const conv = (a, b) => {
      // obligation a =?= b is on top of the stack
      if (a === b) return w.cmd(PROOF.REFL);
      const ta = a.k === 'a' ? this.terms[a.t] : null, tb = b.k === 'a' ? this.terms[b.t] : null;
      if (ta && tb && a.t === b.t && a.args.every((x, i) => convertible(this, x, b.args[i]))) {
        w.cmd(PROOF.CONG);
        a.args.forEach((x, i) => conv(x, b.args[i]));
        return;
      }
      if (ta?.isDef) {
        const u = this.unfold(ctx, a, b);
        expr(u);
        w.cmd(PROOF.UNFOLD);
        return conv(u, b);
      }
      if (tb?.isDef) { w.cmd(PROOF.SYMM); return conv(b, a); }
      throw new Error(`not convertible:\n  ${this.show(a)}\n  ${this.show(b)}`);
    };
    const proof = (p) => {
      const h = heap.get(p);
      if (h !== undefined) return w.cmd(PROOF.REF, h);
      switch (p.k) {
        case 'thm':
          for (const q of p.hyps) proof(q);
          for (const s of p.subst) expr(s);
          expr(p.concl);
          w.cmd(PROOF.THM_SAVE, p.id);
          heap.set(p, next++);
          return;
        case 'conv':
          expr(p.concl);
          proof(p.p);
          w.cmd(PROOF.CONV);
          conv(p.concl, p.p.concl);
          return;
        default: throw new Error(`cannot emit proof of kind ${p.k}`);
      }
    };
    if (isDef) expr(root);
    else {
      for (const h of ctx.hyps) { expr(h.concl); w.cmd(PROOF.HYP); heap.set(h, next++); }
      proof(root);
    }
    w.u8(0);
    return w.result();
  }

  // -------------------------------------------------------------------------
  // Adding declarations

  _encodeTmpl(w, tmpl, dummies) {
    const go = (n) => {
      if ('v' in n) return w.cmd(UNIFY.REF, n.v);
      if ('d' in n) {
        if (dummies.has(n.d)) return w.cmd(UNIFY.REF, dummies.get(n.d));
        w.cmd(UNIFY.DUMMY, n.sort);
        dummies.set(n.d, dummies.next++);
        return;
      }
      w.cmd(UNIFY.TERM, n.t);
      n.args.forEach(go);
    };
    go(tmpl);
  }
  /** Turn an expression of `ctx` into a template over ctx.vars (+ dummies). */
  _toTmpl(ctx, e) {
    const dmap = new Map();
    const go = (x) => {
      if (x.k === 'v') return { v: x.i };
      if (x.k === 'd') {
        if (!dmap.has(x)) dmap.set(x, { d: dmap.size, sort: x.sort });
        return dmap.get(x);
      }
      return { t: x.t, args: x.args.map(go) };
    };
    return { tmpl: go(e), dummies: [...dmap.keys()] };
  }
  _args(ctx) {
    let bi = 0;
    return ctx.vars.map((v) => {
      if (v.bound) { const b = bi++; return { sort: v.sort, bound: true, depsLo: b < 32 ? (1 << b) >>> 0 : 0, depsHi: b >= 32 ? 1 << (b - 32) : 0 }; }
      return { sort: v.sort, bound: false, depsLo: 0, depsHi: 0 }; // regular vars: no dependencies (v1)
    });
  }

  /** Add `def name (vars): sort = value` where value is built in `ctx`. */
  addDef(name, ctx, value, { local = false } = {}) {
    if (this.hasTerm(name)) throw new Error(`${name} is already defined`);
    const { tmpl, dummies } = this._toTmpl(ctx, value);
    const u = new Bytes();
    const dm = new Map(); dm.next = ctx.vars.length;
    this._encodeTmpl(u, tmpl, dm);
    u.u8(0);
    const args = this._args(ctx);
    const ret = { sort: value.sort, bound: false, depsLo: 0, depsHi: 0 };
    const proofBody = this.emit(ctx, value, true);
    const id = this._addTermRaw({ name, args, ret, isDef: true, unify: u.result(), varNames: ctx.vars.map((v) => v.name) });
    const mm0 = local ? null : `def ${name}${this._binders(ctx, dummies)}: ${this.sortNames[value.sort]} =\n  $ ${this._showMM0(value)} $;`;
    this.newStmts.push({ cmd: local ? STMT.LOCAL_DEF : STMT.DEF, body: proofBody, mm0 });
    return id;
  }

  /** Add `term name (a1 .. an: sort): sort` with no definition. */
  addTerm(name, n, sort) {
    if (this.hasTerm(name)) throw new Error(`${name} is already defined`);
    const args = Array.from({ length: n }, () => ({ sort, bound: false, depsLo: 0, depsHi: 0 }));
    const id = this._addTermRaw({ name, args, ret: { sort, bound: false, depsLo: 0, depsHi: 0 }, isDef: false });
    const s = this.sortNames[sort];
    const binders = n ? ` (${Array.from({ length: n }, (_, i) => `a${i + 1}`).join(' ')}: ${s})` : '';
    this.newStmts.push({ cmd: STMT.TERM, body: new Uint8Array(0), mm0: `term ${name}${binders}: ${s};` });
    return id;
  }

  /** Add `theorem name (vars) (hyps): concl` with proof `pf` built in `ctx`. */
  addThm(name, ctx, pf, { local = false } = {}) {
    if (this.hasThm(name)) throw new Error(`${name} already exists`);
    const u = new Bytes();
    const enc = (e) => { const { tmpl, dummies } = this._toTmpl(ctx, e); if (dummies.length) throw new Error('statement has dummy variables'); const m = new Map(); m.next = ctx.vars.length; this._encodeTmpl(u, tmpl, m); };
    enc(pf.concl);
    for (let i = ctx.hyps.length - 1; i >= 0; i--) { u.cmd(UNIFY.HYP); enc(ctx.hyps[i].concl); }
    u.u8(0);
    const args = this._args(ctx);
    const proofBody = this.emit(ctx, pf);
    const id = this._addThmRaw({ name, args, unify: u.result(), varNames: ctx.vars.map((v) => v.name) });
    let mm0 = null;
    if (!local) {
      const hyps = ctx.hyps.map((h, i) => ` (h${i + 1}: $ ${this._showMM0(h.concl)} $)`).join('');
      mm0 = `theorem ${name}${this._binders(ctx, [])}${hyps}:\n  $ ${this._showMM0(pf.concl)} $;`;
    }
    this.newStmts.push({ cmd: local ? STMT.LOCAL_THM : STMT.THM, body: proofBody, mm0 });
    return id;
  }

  _binders(ctx, dummies) {
    const bs = ctx.vars.map((v) => (v.bound ? `{${v.name}: ${this.sortNames[v.sort]}}` : `(${v.name}: ${this.sortNames[v.sort]})`));
    dummies.forEach((d, i) => { d.name = `.${d.name.replace(/^[._]+/, '') || 'd'}${i}`; bs.push(`{${d.name}: ${this.sortNames[d.sort]}}`); });
    return bs.length ? ' ' + bs.join(' ') : '';
  }
  _showMM0(e, top = true) {
    if (e.k === 'v') return e.name;
    if (e.k === 'd') return e.name.replace(/^\./, '');
    const t = this.terms[e.t];
    if (e.args.length === 0) return t.name;
    const s = `${t.name} ${e.args.map((a) => this._showMM0(a, false)).join(' ')}`;
    return top ? s : `(${s})`;
  }

  /** The session as an MMB description (for writeMMB) and .mm0 text. */
  session(baseMM0Text) {
    const w = new Bytes();
    w.bytes(this.base.proof);
    for (const s of this.newStmts) {
      // statement command with a 4-byte relative pointer to the next statement
      const len = 5 + s.body.length;
      w.u8(s.cmd | 0xc0); w.u32(len);
      w.bytes(s.body);
    }
    const strip = ({ id, name, varNames, body, hyps, concl, dummySorts, ...rest }) => rest;
    const file = { sorts: this.sorts, terms: this.terms.map(strip), thms: this.thms.map(strip), proof: w.result() };
    const mm0 = baseMM0Text + '\n' + this.newStmts.filter((s) => s.mm0).map((s) => s.mm0).join('\n\n') + '\n';
    return { file, mm0 };
  }
}

/** Are two expressions convertible by unfolding definitions? (approximate check used to choose Cong) */
function convertible(env, a, b) {
  if (a === b) return true;
  if (a.k === 'a' && b.k === 'a') {
    if (a.t === b.t) return a.args.every((x, i) => convertible(env, x, b.args[i]));
    return env.terms[a.t].isDef || env.terms[b.t].isDef;
  }
  if (a.k === 'a') return env.terms[a.t].isDef;
  if (b.k === 'a') return env.terms[b.t].isDef;
  return false;
}
