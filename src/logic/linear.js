// Linear arithmetic for the ACL2 logic, producing proofs.
//
// A goal (< x y) (or its negation) is proved by contradiction: assume it fails,
// collect the context facts (< a b), (not (< a b)), a = b and (<= 0
// (acl2-count u)), and search for a Farkas combination of them by
// Fourier-Motzkin elimination (in JS, unverified). The combination is then
// replayed in MM0 with the lemmas of the `linear` library section:
//
//   * every fact becomes (< N 0) or (not (< N 0)), where N is the normal form
//     of (+ (+ a (- b)) 0) (lin_s, lin_w, lin_eq);
//   * the strict facts are added (lin_ss), the weak ones subtracted (lin_sn),
//     each as often as its multiplier says;
//   * the sum normalises to 0, giving (< 0 0) (lin_close, lin_contra).
//
// When no combination exists over the rationals, a strict fact (< x y) between
// integers is tightened to (<= (+ x 1) y), i.e. (not (< (+ y (- x)) 1)), by
// INTEGERP_discrete, and the search is repeated.
//
// A normal form is 0 or (+ s N) with s an atom x or (- x), sorted by atom,
// with x and (- x) never both present; numerals are sums of 1 (ONE is an atom
// like any other, whose coefficient is the constant). `ins` proves
// `(+ t N) = N'` for any term t and normal form N, using only identities that
// hold for all objects (FIX takes care of non-numbers).

const LIMIT = 400; // maximum number of constraints during elimination

const keyOf = (t) => {
  const n = +t.id.slice(1);
  return t.id[0] === 'v' ? n : t.id[0] === 'a' ? 1e7 + n : 2e7 + n;
};

class Linear {
  constructor(s) {
    this.s = s;
    this.c = s.c;
    this.ZERO = s.c.app('ZERO');
    this.ONE = s.c.app('ONE');
  }
  plus(a, b) { return this.c.app('BINARY_PLUS', a, b); }
  neg(a) { return this.c.app('UNARY_MINUS', a); }
  eqid(a) { return this.s.use('eqid', [], { a }); }
  eqtr(p, q) { return this.s.mp('eqtr', p, q); }
  plusEq(p, q) { return this.s.mp('BINARY_PLUSeq', p, q); }
  numP(N) {
    return this.s.tname(N) === 'ZERO' ? this.s.use('num_0') : this.s.use('ACL2_NUMBERP_PLUS', [], { a: N.args[0], b: N.args[1] });
  }

  /** The polynomial of t, as Map key -> {atom, c}, mirroring `ins`. */
  poly(t, sign = 1, m = new Map()) {
    const s = this.s, n = s.tname(t);
    if (n === 'BINARY_PLUS') { this.poly(t.args[0], sign, m); this.poly(t.args[1], sign, m); return m; }
    if (n === 'ZERO') return m;
    if (n === 'FIX') return this.poly(t.args[0], sign, m);
    if (n === 'UNARY_MINUS') {
      const u = t.args[0], k = s.tname(u);
      if (k === 'BINARY_PLUS' || k === 'ZERO') return this.poly(u, -sign, m);
      if (k === 'UNARY_MINUS') return this.poly(u.args[0], sign, m);
      return this.addAtom(u, -sign, m);
    }
    return this.addAtom(t, sign, m);
  }
  addAtom(x, c, m) {
    x = this.prod(x)?.to ?? x;
    const k = keyOf(x), r = m.get(k);
    if (r) r.c += c; else m.set(k, { atom: x, c });
    return m;
  }

  /** `(+ t N) = N'` (a closed proof) for a normal form N. */
  ins(t, N) {
    const s = this.s, n = s.tname(t);
    if (n === 'BINARY_PLUS') {
      const [u, v] = t.args;
      const r1 = this.ins(v, N), r2 = this.ins(u, r1.to);
      const pf = this.eqtr(s.use('PLUS_assoce', [], { a: u, b: v, c: N }), this.eqtr(this.plusEq(this.eqid(u), r1.pf), r2.pf));
      return { to: r2.to, pf };
    }
    if (n === 'ZERO') return { to: N, pf: s.use('lin_zero', [this.numP(N)]) };
    if (n === 'FIX') {
      const w = t.args[0], r = this.ins(w, N);
      return { to: r.to, pf: this.eqtr(s.use('PLUS_FIXl', [], { a: w, b: N }), r.pf) };
    }
    if (n === 'UNARY_MINUS') {
      const u = t.args[0], k = s.tname(u);
      let step = null;
      if (k === 'BINARY_PLUS') step = s.use('neg_sum', [], { p: u.args[0], d: u.args[1] });
      else if (k === 'UNARY_MINUS') step = s.use('neg_neg_fix', [], { a: u.args[0] });
      else if (k === 'ZERO') step = s.use('neg_0');
      if (step) {
        const t2 = step.concl.args[1], r = this.ins(t2, N);
        return { to: r.to, pf: this.eqtr(this.plusEq(step, this.eqid(N)), r.pf) };
      }
      const p = this.prod(u);
      if (p) {
        const t2 = this.neg(p.to), r = this.insAtom(t2, p.to, true, N);
        return { to: r.to, pf: this.eqtr(this.plusEq(this.s.mp('UNARY_MINUSeq', p.pf), this.eqid(N)), r.pf) };
      }
      return this.insAtom(t, u, true, N);
    }
    const p = this.prod(t);
    if (p) {
      const r = this.insAtom(p.to, p.to, false, N);
      return { to: r.to, pf: this.eqtr(this.plusEq(p.pf, this.eqid(N)), r.pf) };
    }
    return this.insAtom(t, t, false, N);
  }

  /** A product with its factors sorted: {to, pf: t = to} (closed), or null if t is not a product or already sorted. */
  prod(t) {
    if (this.s.tname(t) !== 'BINARY_STAR') return null;
    const cache = (this.prodCache ??= new Map());
    if (cache.has(t)) return cache.get(t);
    const [u, v] = t.args;
    const rv = this.prod(v), P = rv ? rv.to : v;
    const r = this.insT(u, P);
    let res = null;
    if (r.to !== t) res = { to: r.to, pf: rv ? this.eqtr(this.s.mp('BINARY_STAReq', this.eqid(u), rv.pf), r.pf) : r.pf };
    cache.set(t, res);
    return res;
  }
  /** `(* t P) = P'` for a sorted product P. */
  insT(t, P) {
    const s = this.s;
    if (s.tname(t) !== 'BINARY_STAR') return this.insF(t, P);
    const [a, b] = t.args;
    const r1 = this.insT(b, P), r2 = this.insT(a, r1.to);
    const pf = this.eqtr(s.use('STAR_assoce', [], { a, b, c: P }), this.eqtr(s.mp('BINARY_STAReq', this.eqid(a), r1.pf), r2.pf));
    return { to: r2.to, pf };
  }
  insF(f, P) {
    const s = this.s, here = this.c.app('BINARY_STAR', f, P);
    const refl = { to: here, pf: this.eqid(here) };
    if (s.tname(P) !== 'BINARY_STAR') {
      if (keyOf(f) <= keyOf(P)) return refl;
      return { to: this.c.app('BINARY_STAR', P, f), pf: s.use('STAR_comme', [], { a: f, b: P }) };
    }
    const [q, P1] = P.args;
    if (keyOf(f) <= keyOf(q)) return refl;
    const r = this.insF(f, P1);
    const swap = s.use('STAR_swap', [], { a: f, b: q, c: P1 });
    return { to: this.c.app('BINARY_STAR', q, r.to), pf: this.eqtr(swap, s.mp('BINARY_STAReq', this.eqid(q), r.pf)) };
  }
  /** Insert the signed atom sig (x, or (- x) when neg) into N. */
  insAtom(sig, x, neg, N) {
    const s = this.s, here = this.plus(sig, N);
    const refl = { to: here, pf: this.eqid(here) };
    if (s.tname(N) === 'ZERO') return refl;
    const [s1, N1] = N.args;
    const neg1 = s.tname(s1) === 'UNARY_MINUS' && !['BINARY_PLUS', 'UNARY_MINUS', 'ZERO'].includes(s.tname(s1.args[0]));
    const x1 = neg1 ? s1.args[0] : s1;
    const k = keyOf(x), k1 = keyOf(x1);
    if (k < k1 || (k === k1 && neg === neg1)) return refl;
    if (k === k1) return { to: N1, pf: s.use(neg ? 'lin_cancel2' : 'lin_cancel', [this.numP(N1)], { a: x }) };
    const r = this.insAtom(sig, x, neg, N1);
    const swap = s.use('PLUS_swap', [], { a: sig, b: s1, c: N1 });
    return { to: this.plus(s1, r.to), pf: this.eqtr(swap, this.plusEq(this.eqid(s1), r.pf)) };
  }
}

/** Fourier-Motzkin: constraints {co: Map key -> n, c, strict, comb: Map fact -> n}, each meaning `sum co.x + c < 0` (strict) or `<= 0`. */
function refute(cons) {
  const bad = (q) => q.co.size === 0 && (q.c > 0 || (q.c === 0 && q.strict));
  for (;;) {
    const hit = cons.find(bad);
    if (hit) return hit;
    // pick the variable with the fewest pairs
    const vars = new Map();
    for (const q of cons) for (const [k, n] of q.co) {
      const v = vars.get(k) ?? { pos: 0, neg: 0 };
      if (n > 0) v.pos++; else v.neg++;
      vars.set(k, v);
    }
    if (!vars.size) return null;
    let best = null, cost = Infinity;
    for (const [k, v] of vars) if (v.pos * v.neg - v.pos - v.neg < cost) { cost = v.pos * v.neg - v.pos - v.neg; best = k; }
    const P = cons.filter((q) => q.co.get(best) > 0), N = cons.filter((q) => q.co.get(best) < 0);
    const next = cons.filter((q) => !q.co.has(best));
    for (const p of P) for (const q of N) {
      const a = p.co.get(best), b = -q.co.get(best);
      const r = combine(p, b, q, a);
      if (r.co.size || bad(r)) next.push(r);
    }
    if (next.length > LIMIT) return null;
    cons = next;
  }
}
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
function combine(p, a, q, b) {
  const co = new Map();
  for (const [k, n] of p.co) co.set(k, n * a);
  for (const [k, n] of q.co) { const m = (co.get(k) ?? 0) + n * b; if (m) co.set(k, m); else co.delete(k); }
  const comb = new Map();
  for (const [f, n] of p.comb) comb.set(f, n * a);
  for (const [f, n] of q.comb) comb.set(f, (comb.get(f) ?? 0) + n * b);
  let g = 0;
  for (const n of comb.values()) g = gcd(g, n);
  const r = { co, c: p.c * a + q.c * b, strict: p.strict || q.strict, comb };
  if (g > 1) {
    for (const [k, n] of co) co.set(k, n / g);
    for (const [f, n] of comb) comb.set(f, n / g);
    r.c /= g;
  }
  return r;
}

/**
 * Prove `G -> e = T` (want true) or `G -> e = NIL` (want false) for e = (LT x y),
 * by linear arithmetic from the facts of cx; or null.
 */
export function linear(s, cx, e, want, opts = {}) {
  const c = s.c, L = new Linear(s);
  const tn = (t) => s.tname(t);
  const isLT = (t) => tn(t) === 'LT';
  const isNotLT = (t) => tn(t) === 'NOT' && isLT(t.args[0]);
  const goal = want ? e : c.app('NOT', e);
  const cx2 = cx.extend(c.app('not', c.app('holds', goal)));
  // candidate facts: {x, y, kind: 'lt' | 'le' (not (< x y)) | 'eq', pf()}
  const cands = [];
  for (const f of cx2.facts) {
    const k = f.concl;
    if (tn(k) === 'holds') {
      const t = k.args[0];
      if (isLT(t)) cands.push({ x: t.args[0], y: t.args[1], kind: 'lt', pf: () => f.pf });
      else if (isNotLT(t)) cands.push({ x: t.args[0].args[0], y: t.args[0].args[1], kind: 'le', pf: () => f.pf });
    } else if (tn(k) === 'not' && tn(k.args[0]) === 'holds') {
      const t = k.args[0].args[0];
      if (isLT(t)) cands.push({ x: t.args[0], y: t.args[1], kind: 'le', pf: () => s.use('nhd_NOT', [f.pf]) });
      else if (isNotLT(t)) cands.push({ x: t.args[0].args[0], y: t.args[0].args[1], kind: 'lt', pf: () => s.use('NOT_nhd', [f.pf]) });
    } else if (tn(k) === 'eq' && k.args[0].sort === s.obj) {
      const [x, y] = k.args;
      cands.push({ x, y, kind: 'eq', pf: () => f.pf });
      cands.push({ x: y, y: x, kind: 'eq', pf: () => s.use('eqcomd', [f.pf]) });
    }
  }
  for (const q of cands) {
    const m = L.poly(q.y, -1, L.poly(q.x));
    q.m = m;
    q.keys = [...m].filter(([, r]) => r.c && r.atom !== L.ONE).map(([k]) => k);
  }
  // keep the facts connected to the goal (the assumption, the last one added)
  const goalFacts = cands.filter((q) => q.x === e.args[0] && q.y === e.args[1] && q.kind !== 'eq');
  const rel = new Set(goalFacts.flatMap((q) => q.keys));
  const used = new Set(goalFacts);
  for (let changed = true; changed;) {
    changed = false;
    for (const q of cands) if (!used.has(q) && q.keys.some((k) => rel.has(k))) { used.add(q); for (const k of q.keys) rel.add(k); changed = true; }
  }
  const facts = cands.filter((q) => used.has(q));
  // (<= 0 (acl2-count u)) and (<= 0 (len u)) for the count and length atoms
  const seen = new Set();
  const nonneg = (q) => {
    for (const r of q.m.values()) {
      const n = tn(r.atom);
      const user = s.nonnegRules?.get(n);
      if ((n !== 'ACL2_COUNT' && !user && !(n === 'LEN' && s.env.hasThm('LEN_nonneg'))) || seen.has(r.atom)) continue;
      seen.add(r.atom);
      const x = r.atom, y = L.ZERO;
      // a proved theorem (<= 0 (f v1 .. vn)) is a linear fact about each call of f
      const pf = user ? () => s.a1i(s.use(user.thm, [], Object.fromEntries(user.vars.map((v, i) => [v, x.args[i]]))), cx2.G)
        : n === 'LEN' ? () => s.use('NOT_holds', [s.a1i(s.use('LEN_nonneg', [], { a: x.args[0] }), cx2.G)])
        : () => s.a1i(s.use('ACL2_COUNT_nonneg', [], { a: x.args[0] }), cx2.G);
      facts.push({ x, y, kind: 'le', m: L.poly(y, -1, L.poly(x)), pf });
    }
  };
  for (const q of [...facts]) nonneg(q);
  addLinearFacts(s, cx2, L, facts);
  if (facts.length < 1) return null;
  return search(s, cx2, L, facts, goal, e, want)
    ?? (opts.noInt ? null : search(s, cx2, L, [...facts, ...tighten(s, cx2, L, facts)], goal, e, want));
}

/** Integer tightening: for (< x y) with x and y integers, the fact (not (< (+ y (- x)) 1)). */
function tighten(s, cx, L, facts) {
  if (!s.env.hasThm('INTEGERP_discrete')) return [];
  const c = s.c, out = [];
  for (const q of facts) {
    if (q.kind !== 'lt' || q.one) continue;
    const ix = intProof(s, cx, q.x), iy = ix && intProof(s, cx, q.y);
    if (!iy) continue;
    const d = L.plus(q.y, L.neg(q.x));
    const id = intProof(s, cx, d);
    // (< 0 d), by linear arithmetic from (< x y) alone
    const only = new cx.constructor(s, cx.G, [{ concl: c.app('holds', c.app('LT', q.x, q.y)), pf: q.pf() }]);
    const pos = id && linear(s, only, c.app('LT', L.ZERO, d), true, { noInt: true });
    if (!pos) continue;
    const pf = s.use('IMPLIES_mp', [s.a1i(s.use('INTEGERP_discrete', [], { a: d }), cx.G), s.use('AND_i', [id, s.use('holds_eqT', [pos])])]);
    const x = d, y = L.ONE;
    out.push({ x, y, kind: 'le', m: L.poly(y, -1, L.poly(x)), pf: () => pf });
  }
  return out;
}

/** The Fourier-Motzkin search and the replay of its certificate (G -> e = T, or e = NIL); or null. */
function search(s, cx2, L, facts0, goal, e, want) {
  // the constant fact (< -1 0)
  const facts = [...facts0, { one: true, kind: 'lt', m: new Map([[keyOf(L.ONE), { atom: L.ONE, c: -1 }]]) }];
  if (facts.length < 2) return null;
  const oneKey = keyOf(L.ONE);
  const cons = facts.map((q, i) => {
    const sg = q.kind === 'lt' ? 1 : -1; // weak facts N >= 0 enter as -N <= 0
    const co = new Map();
    let cc = 0;
    for (const [k, r] of q.m) if (r.c) { if (k === oneKey) cc = sg * r.c; else co.set(k, sg * r.c); }
    return { co, c: cc, strict: q.kind === 'lt', comb: new Map([[i, 1]]) };
  });
  const cert = refute(cons);
  if (!cert) return null;
  // the proof: G /\ ~goal -> holds (LT 0 0)
  const comb = new Map(cert.comb);
  const oneIdx = facts.length - 1;
  if (cert.c > 0) comb.set(oneIdx, (comb.get(oneIdx) ?? 0) + cert.c);
  const proofOf = (q) => {
    if (q.one) return s.use('lin_one', [], { G: cx2.G });
    const r = L.ins(L.plus(q.x, L.neg(q.y)), L.ZERO);
    const name = q.kind === 'lt' ? 'lin_s' : q.kind === 'le' ? 'lin_w' : 'lin_eq';
    return s.use(name, [r.pf, q.pf()]);
  };
  const strict = [], weak = [];
  for (const [i, n] of comb) {
    if (n <= 0) continue;
    const pf = proofOf(facts[i]);
    for (let j = 0; j < n; j++) (facts[i].kind === 'lt' ? strict : weak).push(pf);
  }
  if (!strict.length) return null;
  let acc = strict.at(-1);
  for (let j = strict.length - 2; j >= 0; j--) acc = s.use('lin_ss', [strict[j], acc]);
  for (const w of weak) acc = s.use('lin_sn', [acc, w]);
  const A = acc.concl.args[1].args[0].args[0]; // G -> holds (LT A 0)
  const r = L.ins(A, L.ZERO);
  if (r.to !== L.ZERO) return null; // certificate and normaliser disagree (should not happen)
  const pf = s.use('lin_contra', [s.use('lin_close', [r.pf, acc])], { p: goal });
  if (want === null) return pf;
  if (want) {
    const bp = s.boolProof(e);
    return bp ? s.use('hd_bool', [bp, pf]) : null;
  }
  return s.use('NOT_e', [pf]);
}

/** `G -> holds (INTEGERP t)`, or null: facts, numerals, + * - of integers, LEN, ACL2-COUNT. */
export function intProof(s, cx, t, depth = 0) {
  const c = s.c, G = cx.G, n = s.tname(t), a1 = (p) => s.a1i(p, G);
  const f = cx.find(c.app('holds', c.app('INTEGERP', t)));
  if (f) return f;
  if (depth > 30 || !s.env.hasThm('INTEGERP_PLUS')) return null;
  if (n === 'ZERO') return a1(s.use('INTEGERP_0'));
  if (n === 'ONE') return a1(s.use('INTEGERP_1'));
  if (n === 'BINARY_PLUS' || n === 'BINARY_STAR') {
    const p = intProof(s, cx, t.args[0], depth + 1), q = p && intProof(s, cx, t.args[1], depth + 1);
    if (!q) return null;
    const ax = s.use(n === 'BINARY_PLUS' ? 'INTEGERP_PLUS' : 'INTEGERP_STAR', [], { a: t.args[0], b: t.args[1] });
    return s.use('IMPLIES_mp', [a1(ax), s.use('AND_i', [p, q])]);
  }
  if (n === 'UNARY_MINUS') {
    const p = intProof(s, cx, t.args[0], depth + 1);
    return p && s.use('IMPLIES_mp', [a1(s.use('INTEGERP_MINUS', [], { a: t.args[0] })), p]);
  }
  if (n === 'LEN' && s.env.hasThm('INTEGERP_LEN')) return a1(s.use('INTEGERP_LEN', [], { a: t.args[0] }));
  if (n === 'ACL2_COUNT') return a1(s.use('INTEGERP_ACL2_COUNT', [], { a: t.args[0] }));
  const fn = n && s.fnOfMM0(n);
  if (fn?.intThm) return a1(s.use(fn.intThm, [], {}, c.app('holds', c.app('INTEGERP', t))));
  // a theorem (integerp (f ..)) of the user's
  const tr = s.typeRule('INTEGERP', t);
  if (tr) return a1(s.use(tr.thm, [], {}, c.app('holds', c.app('INTEGERP', t))));
  return null;
}

/** `G -> holds (ACL2_NUMBERP t)`, or null. */
export function numProof(s, cx, t) {
  const G = cx.G, n = s.tname(t), a1 = (p) => s.a1i(p, G), eqT = (p) => s.use('holds_eqT', [a1(p)]);
  if (n === 'BINARY_PLUS') return a1(s.use('ACL2_NUMBERP_PLUS', [], { a: t.args[0], b: t.args[1] }));
  if (n === 'BINARY_STAR') return a1(s.use('ACL2_NUMBERP_STAR', [], { a: t.args[0], b: t.args[1] }));
  if (n === 'UNARY_MINUS') return a1(s.use('ACL2_NUMBERP_MINUS', [], { a: t.args[0] }));
  if (n === 'ZERO') return a1(s.use('num_0'));
  if (n === 'ONE') return eqT(s.use('ACL2_NUMBERP_1e'));
  if (n === 'ACL2_COUNT') return eqT(s.use('ACL2_NUMBERP_ACL2_COUNTe', [], { a: t.args[0] }));
  if (n === 'LEN') return eqT(s.use('ACL2_NUMBERP_LENe', [], { a: t.args[0] }));
  const fn = n && s.fnOfMM0(n);
  if (fn?.numThm) return a1(s.use(fn.numThm, [], {}, s.c.app('holds', s.c.app('ACL2_NUMBERP', t))));
  const f = cx.find(s.c.app('holds', s.c.app('ACL2_NUMBERP', t)));
  if (f) return f;
  const r = cx.find(s.c.app('holds', s.c.app('RATIONALP', t)));
  if (r) return s.use('rat_num', [r]);
  const i = cx.find(s.c.app('holds', s.c.app('INTEGERP', t)));
  if (i) return s.use('rat_num', [s.use('int_rat', [i])]);
  // theorems (rationalp (f ..)) and (integerp (f ..)) of the user's
  const rr = s.typeRule('RATIONALP', t);
  if (rr) return s.use('rat_num', [a1(s.use(rr.thm, [], {}, s.c.app('holds', s.c.app('RATIONALP', t))))]);
  const ir = s.typeRule('INTEGERP', t);
  if (ir) return s.use('rat_num', [s.use('int_rat', [a1(s.use(ir.thm, [], {}, s.c.app('holds', s.c.app('INTEGERP', t))))])]);
  return null;
}

/**
 * `G -> (EQUAL x y) = T` when x and y are numbers with the same normal form
 * (equal up to associativity, commutativity and cancellation of +, and
 * associativity and commutativity of *); or null.
 */
export function arithEqual(s, cx, e) {
  const [x, y] = e.args, ar = (t) => ['BINARY_PLUS', 'UNARY_MINUS', 'BINARY_STAR'].includes(s.tname(t));
  if (!ar(x) && !ar(y)) return null;
  const L = new Linear(s);
  const d = L.poly(y, -1, L.poly(x));
  for (const r of d.values()) if (r.c) return null;
  const nx = numProof(s, cx, x), ny = nx && numProof(s, cx, y), bp = ny && s.boolProof(e);
  if (!bp) return null;
  const rx = L.ins(x, L.ZERO), ry = L.ins(y, L.ZERO);
  if (rx.to !== ry.to) return null;
  return s.use('hd_bool', [bp, s.use('eq_holds', [s.use('lin_eqv', [rx.pf, ry.pf, nx, ny])])]);
}

/**
 * `e = N` (a closed proof) for a sum e whose terms cancel, N its normal form
 * (atoms sorted, x and (- x) cancelled, 0-terminated); or null if nothing cancels.
 */
export function sumCancel(s, e) {
  if (s.tname(e) !== 'BINARY_PLUS') return null;
  const L = new Linear(s);
  let leaves = 0;
  const count = (t) => {
    const n = s.tname(t);
    if (n === 'BINARY_PLUS') { count(t.args[0]); count(t.args[1]); }
    else if (n === 'UNARY_MINUS' && ['BINARY_PLUS', 'UNARY_MINUS'].includes(s.tname(t.args[0]))) count(t.args[0]);
    else if (n === 'FIX') count(t.args[0]);
    else if (n !== 'ZERO') leaves++;
  };
  count(e);
  let total = 0;
  for (const r of L.poly(e).values()) total += Math.abs(r.c);
  if (total >= leaves) return null;
  const r = L.ins(e, L.ZERO); // (+ e 0) = N
  const T = s.c.app('tru');
  const fixE = s.use('trud', [s.use('FIX_num', [s.a1i(s.use('ACL2_NUMBERP_PLUS', [], { a: e.args[0], b: e.args[1] }), T)])]); // FIX e = e
  const pf = L.eqtr(s.use('eqcomi', [fixE]), L.eqtr(s.use('eqcomi', [s.use('PLUS_0re', [], { a: e })]), r.pf));
  return { to: r.to, pf };
}

/**
 * `G -> a = b` for numbers a and b with ~(< a b) and ~(< b a): trichotomy of
 * d = (+ b (- a)). `na`, `nb`: G -> holds (ACL2_NUMBERP a|b); h1: G -> ~holds
 * (LT a b); h2: G -> ~holds (LT b a).
 */
function trichEq(s, G, a, b, na, nb, h1, h2) {
  const c = s.c, L = new Linear(s);
  const u = (n, hs = [], sub = {}) => s.use(n, hs, sub);
  const a1 = (p) => s.a1i(p, G);
  const ma = L.neg(a), mb = L.neg(b), d = L.plus(b, ma);
  const notOf = (eq, h) => u('NOT_hd', [u('NOT_holds', [u('eqtrd', [eq, u('nhd_F', [h])])])]);
  const tri = u('IMPLIES_mp', [a1(u('LT_trichotomy', [], { a: d })), a1(u('ACL2_NUMBERP_PLUS', [], { a: b, b: ma }))]);
  // ~(< 0 d)
  const n1 = notOf(u('eqcomd', [u('LT_diff', [na], { b })]), h1);
  // -d = (+ a (- b)), so ~(< 0 (- d))
  const negd = u('eqtrd', [a1(u('neg_sum', [], { p: b, d: ma })), u('eqtrd', [u('BINARY_PLUSeqd', [u('eqidd', [], { G, a: mb }), u('neg_negd', [na])]), a1(u('PLUS_comme', [], { a: mb, b: a }))])]);
  const ltNeg = u('eqtrd', [u('LTeqd', [u('eqidd', [], { G, a: L.ZERO }), negd]), u('eqcomd', [u('LT_diff', [nb], { b: a })])]);
  const n2 = notOf(ltNeg, h2);
  const e = c.app('EQUAL', d, L.ZERO), l = c.app('LT', L.ZERO, L.neg(d)), g = c.app('LT', L.ZERO, d);
  const IF = (x, y) => c.app('IF', x, x, y); // (OR x y) unfolded
  const triIf = s.env.conv(c.app('im', G, c.app('holds', IF(g, c.app('OR', e, l)))), tri);
  const q = s.env.conv(c.app('im', G, c.app('holds', IF(e, l))), u('IF_nmp', [triIf, n1]));
  const he = c.app('holds', e), hl = c.app('holds', l);
  const ne = c.app('not', he);
  const q2 = u('casesda', [
    u('anr', [], { a: G, b: he }),
    u('sylc', [u('absurd', [], { a: hl, b: he }), u('anwl', [n2], { b: ne }), u('IF_nmp', [u('anwl', [q], { b: ne }), u('anr', [], { a: G, b: ne })])]),
  ]);
  const d0 = u('eqtrd', [a1(u('PLUS_comme', [], { a: ma, b })), u('holds_EQUAL', [q2])]); // (+ (- a) b) = 0
  return u('eqtrd', [u('eqcomd', [u('neg_negd', [na])]), u('inv_uniq', [nb, d0])]);
}

/**
 * `G -> holds p` when the arithmetic facts of cx are contradictory, whatever
 * p is; or null. Uses every fact (not only those connected to a goal), the
 * integer tightening, and splits a disequality a != b of integers into
 * (< a b) and (< b a).
 */
export function refuteCtx(s, cx, p, depth = 0) {
  const c = s.c, L = new Linear(s), tn = (t) => s.tname(t);
  const cx2 = cx.extend(c.app('not', c.app('holds', p)));
  const facts = [], nes = [], used = [];
  for (const f of cx2.facts) {
    const k = f.concl, nf = facts.length + nes.length;
    if (tn(k) === 'holds' && NUM_RECS.has(tn(k.args[0]))) used.push(k);
    if (tn(k) === 'holds') {
      const t = k.args[0];
      if (tn(t) === 'LT') facts.push({ x: t.args[0], y: t.args[1], kind: 'lt', pf: () => f.pf });
      else if (tn(t) === 'NOT' && tn(t.args[0]) === 'LT') facts.push({ x: t.args[0].args[0], y: t.args[0].args[1], kind: 'le', pf: () => f.pf });
    } else if (tn(k) === 'not' && tn(k.args[0]) === 'holds') {
      const t = k.args[0].args[0];
      if (tn(t) === 'LT') facts.push({ x: t.args[0], y: t.args[1], kind: 'le', pf: () => s.use('nhd_NOT', [f.pf]) });
      else if (tn(t) === 'NOT' && tn(t.args[0]) === 'LT') facts.push({ x: t.args[0].args[0], y: t.args[0].args[1], kind: 'lt', pf: () => s.use('NOT_nhd', [f.pf]) });
      else if (tn(t) === 'EQUAL') nes.push({ x: t.args[0], y: t.args[1], pf: () => s.use('nhd_EQUAL', [f.pf]) });
    } else if (tn(k) === 'eq' && k.args[0].sort === s.obj) {
      const [x, y] = k.args;
      facts.push({ x, y, kind: 'eq', pf: () => f.pf });
      facts.push({ x: y, y: x, kind: 'eq', pf: () => s.use('eqcomd', [f.pf]) });
    } else if ((tn(k) === 'ne' || (tn(k) === 'not' && tn(k.args[0]) === 'eq')) && (tn(k) === 'ne' ? k : k.args[0]).args[0].sort === s.obj) {
      const [x, y] = (tn(k) === 'ne' ? k : k.args[0]).args;
      nes.push({ x, y, pf: () => s.env.conv(c.app('im', cx2.G, c.app('ne', x, y)), f.pf) });
    }
    if (facts.length + nes.length > nf) used.push(k);
  }
  if (!facts.length && !nes.length) return null;
  // the answer depends only on these facts (and the nonneg rules), so a failure
  // is remembered: auto asks again in many contexts that differ elsewhere
  const key = `${depth};${s.nonnegRules?.size ?? 0};${s.linearRules?.size ?? 0};${used.map((k) => termNo(k)).sort((a, b) => a - b).join(',')}`;
  const failed = (FAILED.get(s) ?? FAILED.set(s, new Set()).get(s));
  if (failed.has(key)) return null;
  const r0 = refuteCtx1(s, cx, cx2, p, depth, facts, nes, L);
  if (!r0) failed.add(key);
  return r0;
}

/** Add the facts of proved inequalities (linear rules) about the atoms of facts. */
function addLinearFacts(s, cx2, L, facts) {
  if (!s.linearRules?.size) return;
  const seen = new Set();
  for (const q of [...facts]) for (const r of q.m.values()) {
    if (seen.has(r.atom)) continue;
    seen.add(r.atom);
    for (const f of s.linearFacts(r.atom, cx2)) facts.push({ ...f, m: L.poly(f.y, -1, L.poly(f.x)) });
  }
}

const NUM_RECS = new Set(['INTEGERP', 'ACL2_NUMBERP', 'RATIONALP']);
const FAILED = new WeakMap(), TERM_NO = new WeakMap();
let termCount = 0;
const termNo = (t) => TERM_NO.get(t) ?? (TERM_NO.set(t, ++termCount), termCount);

function refuteCtx1(s, cx, cx2, p, depth, facts, nes, L) {
  const c = s.c, tn = (t) => s.tname(t);
  for (const q of facts) q.m = L.poly(q.y, -1, L.poly(q.x));
  const seen = new Set();
  for (const q of [...facts]) for (const r of q.m.values()) {
    const n = tn(r.atom), user = s.nonnegRules?.get(n);
    if ((n !== 'ACL2_COUNT' && !user && !(n === 'LEN' && s.env.hasThm('LEN_nonneg'))) || seen.has(r.atom)) continue;
    seen.add(r.atom);
    const x = r.atom, y = L.ZERO;
    const pf = user ? () => s.a1i(s.use(user.thm, [], Object.fromEntries(user.vars.map((v, i) => [v, x.args[i]]))), cx2.G)
      : n === 'LEN' ? () => s.use('NOT_holds', [s.a1i(s.use('LEN_nonneg', [], { a: x.args[0] }), cx2.G)])
      : () => s.a1i(s.use('ACL2_COUNT_nonneg', [], { a: x.args[0] }), cx2.G);
    facts.push({ x, y, kind: 'le', m: L.poly(y, -1, L.poly(x)), pf });
  }
  addLinearFacts(s, cx2, L, facts);
  if (facts.length + nes.length < 2) return null;
  if (facts.length) {
    const r = search(s, cx2, L, facts, p, null, null)
      ?? search(s, cx2, L, [...facts, ...tighten(s, cx2, L, facts)], p, null, null);
    if (r) return r;
  }
  // split a disequality of integers: (< a b), (< b a), or a = b (absurd)
  if (depth >= 2) return null;
  for (const q of nes) {
    const ia = intProof(s, cx, q.x), ib = ia && intProof(s, cx, q.y);
    if (!ib) continue;
    const ab = c.app('holds', c.app('LT', q.x, q.y)), ba = c.app('holds', c.app('LT', q.y, q.x));
    const r1 = refuteCtx(s, cx.extend(ab), p, depth + 1);
    if (!r1) continue;
    const cxN = cx.extend(c.app('not', ab));
    const r2 = refuteCtx(s, cxN.extend(ba), p, depth + 1);
    if (!r2) continue;
    const cx3 = cxN.extend(c.app('not', ba));
    const G3 = cx3.G;
    const lift = (pf) => s.use('anwl', [s.use('anwl', [pf], { b: c.app('not', ab) })], { b: c.app('not', ba) });
    const na = lift(s.use('rat_num', [s.use('int_rat', [ia])])), nb = lift(s.use('rat_num', [s.use('int_rat', [ib])]));
    const h1 = s.use('anwl', [s.use('anr', [], { a: cx.G, b: c.app('not', ab) })], { b: c.app('not', ba) });
    const h2 = s.use('anr', [], { a: cxN.G, b: c.app('not', ba) });
    const eqab = trichEq(s, G3, q.x, q.y, na, nb, h1, h2);
    const nePf = neFact(s, cx, q.x, q.y);
    if (!nePf) continue;
    const r3 = s.use('sylc', [s.use('absurd', [], { a: c.app('eq', q.x, q.y), b: c.app('holds', p) }), s.env.conv(c.app('im', G3, c.app('not', c.app('eq', q.x, q.y))), lift(nePf)), eqab]);
    return s.use('casesda', [r1, s.use('casesda', [r2, r3])]);
  }
  return null;
}

/** `G -> a != b` from a fact of cx (~holds (EQUAL a b), a != b or ~ a = b); or null. */
function neFact(s, cx, x, y) {
  const c = s.c;
  const f1 = cx.find(c.app('not', c.app('holds', c.app('EQUAL', x, y))));
  if (f1) return s.use('nhd_EQUAL', [f1]);
  const f2 = cx.find(c.app('ne', x, y)) ?? cx.find(c.app('not', c.app('eq', x, y)));
  if (f2) return s.env.conv(c.app('im', cx.G, c.app('ne', x, y)), f2);
  return null;
}

/** a and b are sums with the same polynomial (equal up to the arithmetic normaliser). */
export function samePoly(s, a, b) {
  const ar = (t) => ['BINARY_PLUS', 'UNARY_MINUS', 'BINARY_STAR'].includes(s.tname(t));
  if (!ar(a) && !ar(b)) return false;
  const L = new Linear(s);
  for (const r of L.poly(b, -1, L.poly(a)).values()) if (r.c) return false;
  return true;
}
