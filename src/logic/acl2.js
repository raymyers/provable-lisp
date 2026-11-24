// The ACL2 logic (Kaufmann and Moore, "A Precise Description of the ACL2
// Logic"), as a descriptor for the prover: base theory examples/acl2.mm0
// (with the lemma library in examples/acl2.mm1), types, surface syntax.
//
// Differences from Nqthm that matter to the prover:
//   * false is NIL, and T is the symbol LISP::T;
//   * (car x) and (cdr x) are NIL on non-conses;
//   * numbers are ACL2 numbers ('2 is (+ 1 1), as in the paper);
//   * measures are ACL2-COUNT (under <) or ordinals under E0-ORD-<.

import { fail } from '../prover.js';
import { linear, arithEqual, numProof, intProof, sumCancel, refuteCtx, samePoly } from './linear.js';

// the types whose recognizers are pairwise disjoint (Axiom 14), with their boolean lemmas
const TYPES = { CONSP: 'CONSP_bool', SYMBOLP: 'SYMBOLP_bool', STRINGP: 'STRINGP_bool', CHARACTERP: 'CHARACTERP_bool', ACL2_NUMBERP: 'ACL2_NUMBERP_bool' };
// other boolean-valued primitives
const BOOLS = { INTEGERP: 'INTEGERP_bool', RATIONALP: 'RATIONALP_bool', COMPLEX_RATIONALP: 'COMPLEX_RATIONALP_bool', LT: 'LT_bool' };
// constructor term -> [type, lemma `R (ctor ..) = T`]
const CTORS = {
  CONS: ['CONSP', 'CONSP_CONSe'],
  T: ['SYMBOLP', 'SYMBOLP_Te'], NIL: ['SYMBOLP', 'SYMBOLP_NILe'], INTERN_IN_PACKAGE_OF_SYMBOL: ['SYMBOLP', 'SYMBOLP_INTERNe'],
  ZERO: ['ACL2_NUMBERP', 'ACL2_NUMBERP_0e'], ONE: ['ACL2_NUMBERP', 'ACL2_NUMBERP_1e'],
  BINARY_PLUS: ['ACL2_NUMBERP', 'ACL2_NUMBERP_PLUSe'], BINARY_STAR: ['ACL2_NUMBERP', 'ACL2_NUMBERP_STARe'],
  UNARY_MINUS: ['ACL2_NUMBERP', 'ACL2_NUMBERP_MINUSe'],
  STR: ['STRINGP', 'STRINGP_STRe'], CODE_CHAR: ['CHARACTERP', 'CHARACTERP_CODE_CHARe'],
};
const OPENABLE = new Set(['NOT', 'AND', 'OR', 'IMPLIES', 'IFF', 'BOOLEANP', 'FIX', 'ATOM', 'INTEGER_ABS']);
const ACCESSORS = { CAR: ['CONSP', true, 'lt_CAR'], CDR: ['CONSP', true, 'lt_CDR'] };
// (< (acl2-count a) c) -> (< (acl2-count (car a)) c): CAR/CDR chains above a guarded accessor
const ACC_TRANS = { CAR: 'lt_CAR_trans', CDR: 'lt_CDR_trans' };

/** Does the context have an order fact (for linear arithmetic)? */
function hasLT(s, cx) {
  if (cx._hasLT === undefined) {
    const lt = s.env.termIds.get('LT');
    const has = (x) => x.k === 'a' && (x.t === lt || x.args.some(has));
    cx._hasLT = cx.facts.some((f) => has(f.concl));
  }
  return cx._hasLT;
}

const NUMTYPES = ['INTEGERP', 'RATIONALP', 'COMPLEX_RATIONALP', 'ACL2_NUMBERP'];
/** `G -> ~holds (ACL2_NUMBERP x)` from the facts: directly, or as a cons, symbol, string or character; or null. */
function notNum(s, cx, x) {
  const c = s.c, h = (R) => cx.find(c.app('holds', c.app(R, x)));
  const d = cx.find(c.app('not', c.app('holds', c.app('ACL2_NUMBERP', x))));
  if (d) return d;
  for (const R of Object.keys(TYPES)) {
    if (R === 'ACL2_NUMBERP') continue;
    const f = h(R);
    if (!f) continue;
    const eqF = s.use(`${R}_ACL2_NUMBERPd`, [s.use('hd_bool', [s.use(TYPES[R], [], { a: x }), f])]);
    const t = c.app('ACL2_NUMBERP', x);
    return s.env.conv(c.app('im', cx.G, c.app('not', c.app('holds', t))), s.use('syl', [s.use('notnot1', [], { a: c.app('eq', t, s.F) }), eqF]));
  }
  return null;
}
/** `G -> (R x) = T/NIL` for a numeric recognizer R, from the recognizer facts about x in cx; or null. */
function numType(s, cx, name, x) {
  const c = s.c, h = (R) => cx.find(c.app('holds', c.app(R, x))), nh = (R) => cx.find(c.app('not', c.app('holds', c.app(R, x))));
  const hInt = h('INTEGERP') ?? intProof(s, cx, x), hCrp = h('COMPLEX_RATIONALP');
  const rat = h('RATIONALP') ?? (hInt && s.use('int_rat', [hInt]));
  const num = h('ACL2_NUMBERP') ?? (rat && s.use('rat_num', [rat])) ?? (hCrp && s.use('crp_num', [hCrp]));
  const nNum = notNum(s, cx, x);
  const nRat = nh('RATIONALP') ?? (nNum && s.use('nrat_of_nnum', [nNum]));
  const T = (p) => ({ to: s.T, pf: s.use('hd_bool', [s.use(TYPES[name] ?? BOOLS[name], [], { a: x }), p]) });
  const F = (p) => ({ to: s.F, pf: s.use('nhd_F', [p]) });
  const notOf = (ax, p) => ({ to: s.F, pf: s.use('NOT_e', [s.use('IMPLIES_mp', [s.a1i(s.use(ax, [], { a: x }), cx.G), p])]) });
  if (name === 'ACL2_NUMBERP') { const p = num ?? numProof(s, cx, x); return p ? T(p) : null; }
  if (name === 'RATIONALP') return rat ? T(rat) : hCrp ? notOf('COMPLEX_RATIONALP_RATIONALP', hCrp) : nRat ? F(nRat) : null;
  if (name === 'COMPLEX_RATIONALP') return rat ? notOf('RATIONALP_COMPLEX_RATIONALP', rat) : nNum ? F(s.use('ncrp_of_nnum', [nNum])) : null;
  if (name === 'INTEGERP') {
    if (hInt) return T(hInt);
    if (nRat) return F(s.use('nint_of_nrat', [nRat]));
    if (hCrp) return { to: s.F, pf: s.use('nhd_F', [s.use('nint_of_nrat', [s.use('NOT_hd', [s.use('IMPLIES_mp', [s.a1i(s.use('COMPLEX_RATIONALP_RATIONALP', [], { a: x }), cx.G), hCrp])])])]) };
  }
  return null;
}

/** G -> holds (LT (ACL2_COUNT x) (ACL2_COUNT y)), for x a proper CONS component of y (or null). */
function countSub(s, G, x, y, depth) {
  if (s.tname(y) !== 'CONS' || depth > 12) return null;
  const [p, q] = y.args;
  const num = (t) => s.use('holds_eqT', [s.a1i(s.use('ACL2_NUMBERP_ACL2_COUNTe', [], { a: t }), G)]);
  for (const [child, lt, ax] of [[p, 'lt_CAR', 'CAR_CONSe'], [q, 'lt_CDR', 'CDR_CONSe']]) {
    const within = child === x ? null : countSub(s, G, x, child, depth + 1);
    if (child !== x && !within) continue;
    // (< (acl2-count (car y)) (acl2-count y)), with (car y) = child
    const consp = s.use('holds_eqT', [s.a1i(s.use('CONSP_CONSe', [], { a: p, b: q }), G)]);
    const eq = s.use('eqcomd', [s.a1i(s.use(ax, [], { a: p, b: q }), G)]);
    const step = s.use('holds_eq', [s.use('LTeqd', [s.use('ACL2_COUNTeqd', [eq]), s.eqidd(G, s.c.app('ACL2_COUNT', y))]), s.use(lt, [consp])]);
    return within ? s.use('LT_trans', [num(x), num(child), within, step]) : step;
  }
  return null;
}

// Integer numerals: 'n (n > 0) is ONE or (BINARY_PLUS ONE 'm); '-n is (UNARY_MINUS 'n).
const natOf = (s, x) => {
  const m = s.tname(x);
  if (m === 'ZERO') return 0;
  if (m === 'ONE') return 1;
  if (m === 'BINARY_PLUS' && s.tname(x.args[0]) === 'ONE') { const k = natOf(s, x.args[1]); return k > 0 ? k + 1 : null; }
  return null;
};
const negOf = (s, x) => (s.tname(x) === 'UNARY_MINUS' && natOf(s, x.args[0]) > 0 ? x.args[0] : null);
/** For a natural numeral: proofs of `INTEGERP n = T` and `LT n 0 = NIL`. */
function natFacts(s, x) {
  const m = s.tname(x);
  if (m === 'ZERO') return { int: s.use('INTEGERP_0e'), nonneg: s.use('LT_0_0e') };
  if (m === 'ONE') return { int: s.use('INTEGERP_1e'), nonneg: s.use('LT_ONE_0') };
  const f = natFacts(s, x.args[1]);
  return { int: s.use('INTEGERP_succe', [f.int]), nonneg: s.use('nat_succ', [f.int, f.nonneg]) };
}
/** `LT 0 n = T` for a numeral n > 0. */
function posFact(s, x) {
  if (s.tname(x) === 'ONE') return s.use('LT_0_ONEe');
  const f = natFacts(s, x.args[1]);
  return s.use('LT_0_succ', [f.int, f.nonneg]);
}
/** `INTEGERP (- n) = T` for a numeral n > 0. */
function negInt(s, x) {
  if (s.tname(x) === 'ONE') return s.use('INTEGERP_m1e');
  return s.use('INTEGERP_neg_succe', [negInt(s, x.args[1])]);
}
/** `LT x y = T` or `LT x y = NIL`, for natural numerals x and y. */
function ltNum(s, x, y) {
  if (x === y) return s.use('LT_self', [], { a: x });
  const nx = s.tname(x), ny = s.tname(y);
  if (nx === 'ZERO') return posFact(s, y);
  if (ny === 'ZERO') return natFacts(s, x).nonneg;
  const zero = s.c.app('ZERO');
  if (nx === 'ONE') return s.mp('eqtr', s.use('LT_one_succ', [], { b: y.args[1] }), ltNum(s, zero, y.args[1]));
  if (ny === 'ONE') return s.mp('eqtr', s.use('LT_succ_one', [], { a: x.args[1] }), ltNum(s, x.args[1], zero));
  return s.mp('eqtr', s.use('LT_succ_cancel', [], { a: x.args[1], b: y.args[1] }), ltNum(s, x.args[1], y.args[1]));
}
/** `a != b` for distinct natural numerals (cached as a local theorem). */
function neNum(s, a, b) {
  const m = natOf(s, a), n = natOf(s, b);
  const [x, y] = m < n ? [a, b] : [b, a];
  const p = s.lemmaOnce(`NUM_NE_${Math.min(m, n)}_${Math.max(m, n)}`, () => s.use('ne_of_lt', [ltNum(s, s.reexpr(x), s.reexpr(y))]));
  return m < n ? p : s.mp('necom', p);
}
/** `CHAR_CODE (CODE_CHAR n) = n` for a numeral n < 256 (cached as a local theorem). */
function charCode(s, n) {
  return s.lemmaOnce(`CHAR_CODE_${natOf(s, n)}`, () => {
    let k = s.c.app('ONE');
    for (let i = 0; i < 8; i++) k = s.c.app('B0', k);
    const K = s.lemmaOnce('NUM_256', () => s.simpClosed(k).pf); // the base theory's binary 256 is the numeral 256
    const u = K.concl.args[1], m = s.reexpr(n), f = natFacts(s, m);
    const lt = s.mp('eqtr', s.mp('LTeq', s.use('eqid', [], { a: m }), K), ltNum(s, m, u));
    return s.use('CHAR_CODE_CODE_CHARe', [f.int, f.nonneg, lt]);
  });
}
/** `holds (CHARACTER_LISTP l)` for a list of character constants, or null. */
function charList(s, l) {
  const codes = [];
  for (let x = l; s.tname(x) === 'CONS'; x = x.args[1]) {
    const k = s.tname(x.args[0]) === 'CODE_CHAR' ? natOf(s, x.args[0].args[0]) : null;
    if (k === null) return null;
    codes.push(k);
  }
  try {
    return s.lemmaOnce(`CHARLIST_${codes.join('_')}`, () => {
      const r = s.simpClosed(s.c.app('CHARACTER_LISTP', s.reexpr(l)));
      if (!r || s.tname(r.to) !== 'T') throw new Error('not a character list');
      return s.use('trud', [s.use('holds_eqT', [s.a1i(r.pf, s.c.app('tru'))])]);
    });
  } catch (e) { if (e.message === 'not a character list') return null; throw e; }
}
const WITNESS_SYMBOLP = { W_ACL2: 'SYMBOLP_W_ACL2', W_KEYWORD: 'SYMBOLP_W_KEYWORD', W_LISP: 'SYMBOLP_W_LISP' };

/** `INTEGERP x = T` for an integer numeral, or null. */
function intFact(s, x) {
  if (natOf(s, x) !== null) return natFacts(s, x).int;
  const n = negOf(s, x);
  return n ? negInt(s, n) : null;
}

const app = (f, ...args) => ({ app: f, args });
/** The numeral 'n as in the paper: '0, '1, and '(n+1) = (+ '1 'n). */
const num = (n) => {
  if (n < 0) return app('UNARY_MINUS', num(-n));
  if (n === 0) return app('ZERO');
  let e = app('ONE');
  for (let i = 1; i < n; i++) e = app('BINARY_PLUS', app('ONE'), e);
  return e;
};
const chars = (str) => {
  let e = app('NIL');
  for (const ch of [...str].reverse()) {
    const code = ch.codePointAt(0);
    if (code > 255) fail(`character ${JSON.stringify(ch)} is not in the ACL2 character set`);
    e = app('CONS', app('CODE_CHAR', num(code)), e);
  }
  return e;
};

export const acl2 = {
  name: 'acl2',
  title: 'ACL2',
  base: 'acl2', // acl2.mm0 / acl2.mmb
  T: 'T', F: 'NIL',
  wfDefault: 'NIL',
  count: 'ACL2_COUNT', countName: 'ACL2-COUNT', lt: 'LT', ordP: 'E0_ORDINALP', ordLt: 'E0_ORD_LT',
  numRec: null, consRec: 'CONSP',
  constSyms: ['T', 'NIL'],
  andElim: true,
  guardNote: 'guards are not checked: this is the ACL2 logic, without guards or modes',
  measureHelp: 'each recursive call must apply car/cdr to the same argument, under a test (consp x) or (not (endp x)); otherwise give (declare (xargs :measure m))',
  prompt: 'ACL2> ',

  // lemma names that differ from the Nqthm library
  thm: {
    holds_TRUE: 'holds_T', bool_TRUE: 'bool_T', bool_FALSE: 'bool_NIL',
    TRUE_ne_FALSE: 'T_ne_NIL', FALSE_ne_TRUE: 'NIL_ne_T', CONS_CAR_CDR: 'CONS_CAR_CDRi',
  },

  // surface function name -> MM0 term name
  builtin: {
    EQUAL: 'EQUAL', IF: 'IF', NOT: 'NOT', IMPLIES: 'IMPLIES', IFF: 'IFF', BOOLEANP: 'BOOLEANP',
    CONS: 'CONS', CAR: 'CAR', CDR: 'CDR', CONSP: 'CONSP',
    SYMBOLP: 'SYMBOLP', STRINGP: 'STRINGP', CHARACTERP: 'CHARACTERP',
    INTEGERP: 'INTEGERP', RATIONALP: 'RATIONALP', 'COMPLEX-RATIONALP': 'COMPLEX_RATIONALP', 'ACL2-NUMBERP': 'ACL2_NUMBERP',
    'BINARY-+': 'BINARY_PLUS', 'BINARY-*': 'BINARY_STAR', 'UNARY--': 'UNARY_MINUS', 'UNARY-/': 'UNARY_SLASH', '<': 'LT',
    NUMERATOR: 'NUMERATOR', DENOMINATOR: 'DENOMINATOR', REALPART: 'REALPART', IMAGPART: 'IMAGPART', COMPLEX: 'COMPLEX',
    'CHAR-CODE': 'CHAR_CODE', 'CODE-CHAR': 'CODE_CHAR', COERCE: 'COERCE',
    'INTERN-IN-PACKAGE-OF-SYMBOL': 'INTERN_IN_PACKAGE_OF_SYMBOL', 'SYMBOL-NAME': 'SYMBOL_NAME', 'SYMBOL-PACKAGE-NAME': 'SYMBOL_PACKAGE_NAME',
    FIX: 'FIX', LEN: 'LEN', LENGTH: 'LENGTH', 'INTEGER-ABS': 'INTEGER_ABS', 'ACL2-COUNT': 'ACL2_COUNT',
    'E0-ORDINALP': 'E0_ORDINALP', 'E0-ORD-<': 'E0_ORD_LT',
    'CHARACTER-LISTP': 'CHARACTER_LISTP', 'MAKE-CHARACTER-LIST': 'MAKE_CHARACTER_LIST', 'MEMBER-SYMBOL-NAME': 'MEMBER_SYMBOL_NAME',
  },
  // names handled by expandForm (cannot be redefined)
  reserved: new Set(['+', '*', '-', '/', '<=', '>', '>=', '1+', '1-', 'ATOM', 'ENDP', 'NULL', 'ZP', 'NATP', 'NFIX', 'EQ', 'EQL', '=', 'T', 'NIL']),
  surfaceName: {
    BINARY_PLUS: 'BINARY-+', BINARY_STAR: 'BINARY-*', UNARY_MINUS: 'UNARY--', UNARY_SLASH: 'UNARY-/', LT: '<', E0_ORD_LT: 'E0-ORD-<',
  },
  boolLemma: TYPES,
  boolLemma2: BOOLS,
  accessors: ACCESSORS,
  accessor(a, formal) {
    if (!a.app || !ACCESSORS[a.app]) return null;
    if (a.args[0].v === formal) return ACCESSORS[a.app];
    // (car (cdr x)): the inner accessor decreases the count, the outer ones do not increase it
    const inner = this.accessor(a.args[0], formal);
    return inner && [inner[0], inner[1], inner[2], [...(inner[3] ?? []), ACC_TRANS[a.app]]];
  },
  shellRules: [
    'CAR_CONSe', 'CDR_CONSe', 'CONSP_CONSe', 'CAR_NIL', 'CDR_NIL', 'CONSP_NIL', 'SYMBOLP_NILe', 'SYMBOLP_Te',
    'EQUAL_id', 'IF_T', 'IF_NIL', 'IF_same', 'INTEGERP_0e', 'INTEGERP_1e',
    'CONSP_ACL2_COUNT', 'RATIONALP_ACL2_COUNTe', 'INTEGERP_ACL2_COUNTe', 'ACL2_NUMBERP_ACL2_COUNTe',
    'E0_ORDINALP_ACL2_COUNTe', 'E0_ORD_LT_COUNT',
    'PLUS_assoce', 'PLUS_0e', 'PLUS_0re', 'PLUS_MINUSe', 'PLUS_1_neg_succ', 'ACL2_NUMBERP_LENe', 'LT_0_0e', 'LT_0_ONEe', 'LT_ONE_0',
  ],
  projRules: ['CAR_CONSe', 'CDR_CONSe'],
  // (e0-ord-< (acl2-count a) (acl2-count b)) is (< ...): before the counts are opened
  preRules: ['E0_ORD_LT_COUNT'],
  // also the base theory's numerals and character/string constants (used for T and NIL)
  /** Derived facts for saturate: x = 0 from (not (< x 0)) and (not (< 0 x)), for a number x. */
  derive(s, cx, f, pf) {
    if (s.tname(f) !== 'not' || s.tname(f.args[0]) !== 'holds' || !s.env.hasThm('le_ge_eq0')) return [];
    const t = f.args[0].args[0];
    if (s.tname(t) !== 'LT') return [];
    const c = s.c, [p, q] = t.args, Z = (x) => s.tname(x) === 'ZERO';
    const x = Z(q) ? p : Z(p) ? q : null;
    if (!x || Z(x) || x.k === 'a' && s.constStr?.(x) !== null && s.constStr?.(x) !== undefined) return [];
    const other = Z(q) ? c.app('LT', q, x) : c.app('LT', x, p);
    const o = cx.find(c.app('not', c.app('holds', other)));
    if (!o) return [];
    const num = numProof(s, cx, x);
    if (!num) return [];
    const [lo, hi] = Z(q) ? [pf, o] : [o, pf]; // not (< x 0), not (< 0 x)
    return [s.use('le_ge_eq0', [num, s.use('nhd_NOT', [lo]), s.use('nhd_NOT', [hi])])];
  },
  // ACL2's commutativity-of-+ and commutativity-2-of-+: with ordered rewriting, they sort sums
  builtinRules: { PLUS_comm: 'COMMUTATIVITY-OF-+', PLUS_comm2: 'COMMUTATIVITY-2-OF-+', PLUS_cancel: 'CANCEL-+', PLUS_cancel2: 'CANCEL-2-+' },
  ihAsHyps: true, // a stuck induction step is retried with the IHs as hypotheses of the goal
  ihSplit: true, // a stuck induction step is split on an undecided IH hypothesis
  ihNoLift: true, // induction hypotheses are also kept simplified without IF lifting
  connFirst: new Set(['IMPLIES', 'AND']), // opened before their arguments are simplified
  guessMeasure: true, // DEFUN without a measure tries (acl2-count x) for each formal
  simpTests: true, // the induction assumes simplified case-split tests too (nhd_eq)
  openable: { has: (n) => OPENABLE.has(n) || n === 'B0' || n === 'B1' || /^[sc]_[A-Za-z0-9_]+$/.test(n) },
  prims: {
    LEN: { name: 'LEN', formals: ['a'], defThm: 'LEN_def' },
    ACL2_COUNT: { name: 'ACL2_COUNT', formals: ['a'], defThm: 'ACL2_COUNT_def' },
    E0_ORD_LT: { name: 'E0_ORD_LT', formals: ['a', 'b'], defThm: 'E0_ORD_LT_def' },
    E0_ORDINALP: { name: 'E0_ORDINALP', formals: ['a'], defThm: 'E0_ORDINALP_def' },
    CHARACTER_LISTP: { name: 'CHARACTER_LISTP', formals: ['a'], defThm: 'CHARACTER_LISTP_def' },
    MAKE_CHARACTER_LIST: { name: 'MAKE_CHARACTER_LIST', formals: ['a'], defThm: 'MAKE_CHARACTER_LIST_def' },
    MEMBER_SYMBOL_NAME: { name: 'MEMBER_SYMBOL_NAME', formals: ['a', 'b'], defThm: 'MEMBER_SYMBOL_NAME_def' },
  },
  primInd: {
    LEN: { name: 'LEN', mm0: 'LEN', kind: 'rec', k: 0, nqFormals: ['A'], formals: ['a'], defThm: 'LEN_def',
      calls: [{ args: [app('CDR', { v: 'A' })], govs: [{ test: app('CONSP', { v: 'A' }), pol: true }] }],
      guards: [{ acc: 'CDR', lemma: 'lt_CDR', test: app('CONSP', { v: 'A' }), pol: true, viaNot: false }] },
  },

  trueCore: () => app('T'),
  falseCore: () => app('NIL'),
  expandSymbol(s, sym) {
    if (sym === 'T') return app('T');
    if (sym === 'NIL') return app('NIL');
    return null;
  },
  /** ACL2 macros and abbreviations (section 6 of the paper, and a few common ones). */
  expandForm(s, f, args, { ex, arity }) {
    const fold = (bin, unit, one) => {
      if (args.length === 0) return unit;
      if (args.length === 1) return one(ex(args[0]));
      let e = ex(args.at(-1));
      for (let i = args.length - 2; i >= 0; i--) e = app(bin, ex(args[i]), e);
      return e;
    };
    switch (f) {
      case '+': return fold('BINARY_PLUS', num(0), (x) => app('BINARY_PLUS', num(0), x));
      case '*': return fold('BINARY_STAR', num(1), (x) => app('BINARY_STAR', num(1), x));
      case '-':
        if (args.length === 1) return app('UNARY_MINUS', ex(args[0]));
        arity(2); return app('BINARY_PLUS', ex(args[0]), app('UNARY_MINUS', ex(args[1])));
      case '/':
        if (args.length === 1) return app('UNARY_SLASH', ex(args[0]));
        arity(2); return app('BINARY_STAR', ex(args[0]), app('UNARY_SLASH', ex(args[1])));
      case '<=': arity(2); return app('NOT', app('LT', ex(args[1]), ex(args[0])));
      case '>': arity(2); return app('LT', ex(args[1]), ex(args[0]));
      case '>=': arity(2); return app('NOT', app('LT', ex(args[0]), ex(args[1])));
      case '1+': arity(1); return app('BINARY_PLUS', num(1), ex(args[0]));
      case '1-': arity(1); return app('BINARY_PLUS', ex(args[0]), num(-1));
      case 'ATOM': case 'ENDP': arity(1); return app('NOT', app('CONSP', ex(args[0])));
      case 'NULL': arity(1); return app('EQUAL', ex(args[0]), app('NIL'));
      case 'EQ': case 'EQL': case '=': arity(2); return app('EQUAL', ex(args[0]), ex(args[1]));
      case 'ZP': { arity(1); const x = ex(args[0]); return app('IF', app('INTEGERP', x), app('NOT', app('LT', num(0), x)), app('T')); }
      case 'NATP': { arity(1); const x = ex(args[0]); return app('AND', app('INTEGERP', x), app('NOT', app('LT', x, num(0)))); }
      case 'NFIX': { arity(1); const x = ex(args[0]); return app('IF', app('AND', app('INTEGERP', x), app('NOT', app('LT', x, num(0)))), x, num(0)); }
    }
    return null;
  },

  /** Core form of a quoted constant (section 7 of the paper). */
  quote(s, x) {
    if (typeof x === 'object' && !Array.isArray(x)) {
      if (x.str !== undefined) return app('STR', chars(x.str));
      if (x.char !== undefined) { if (x.char > 255) fail('characters have codes 0-255'); return app('CODE_CHAR', num(x.char)); }
      if (x.re !== undefined) return app('COMPLEX', s.quote(x.re), s.quote(x.im)); // '#c(x y) is (COMPLEX 'x 'y)
      if (x.den) return app('BINARY_STAR', num(x.num), app('UNARY_SLASH', num(x.den))); // 'i/j is (* 'i (/ 'j))
      return num(x.num);
    }
    if (typeof x === 'string') {
      if (x === 'T') return app('T');
      if (x === 'NIL') return app('NIL');
      // 'sym is (INTERN-IN-PACKAGE-OF-SYMBOL "SYM" 'ACL2::WITNESS); keywords use the KEYWORD package
      const kw = x.startsWith(':');
      const name = kw ? x.slice(1) : x;
      const core = app('INTERN_IN_PACKAGE_OF_SYMBOL', app('STR', chars(name)), app(kw ? 'W_KEYWORD' : 'W_ACL2'));
      return app(s.atomDef(x, core), );
    }
    let e = x.tail !== undefined ? s.quote(x.tail) : app('NIL');
    for (let i = x.length - 1; i >= 0; i--) e = app('CONS', s.quote(x[i]), e);
    return e;
  },

  /** Recognize an explicit value and print it in ACL2 syntax (or null). */
  constStr(s, e) {
    const n = s.tname(e);
    if (!n) return null;
    const qn = s.fnOf(n)?.name;
    if (qn?.startsWith("'") && e.args.length === 0) return qn.startsWith("':") ? qn.slice(1) : qn;
    if (n === 'T') return 'T';
    if (n === 'NIL') return 'NIL';
    const numOf = (x) => {
      const m = s.tname(x);
      if (m === 'ZERO') return 0;
      if (m === 'ONE') return 1;
      if (m === 'BINARY_PLUS' && s.tname(x.args[0]) === 'ONE') { const k = numOf(x.args[1]); return k > 0 ? k + 1 : null; }
      return null;
    };
    if (['ZERO', 'ONE', 'BINARY_PLUS'].includes(n)) { const k = numOf(e); return k === null ? null : String(k); }
    const intOf = (x) => (s.tname(x) === 'UNARY_MINUS' ? -numOf(x.args[0]) || null : numOf(x));
    const ratOf = (x) => {
      if (s.tname(x) === 'BINARY_STAR' && s.tname(x.args[1]) === 'UNARY_SLASH') {
        const i = intOf(x.args[0]), j = numOf(x.args[1].args[0]);
        return i !== null && i !== 0 && j > 1 ? `${i}/${j}` : null;
      }
      const k = intOf(x);
      return k === null ? null : String(k);
    };
    if (n === 'UNARY_MINUS') { const k = numOf(e.args[0]); return k ? `-${k}` : null; }
    if (n === 'BINARY_STAR') return ratOf(e);
    if (n === 'COMPLEX') { const a = ratOf(e.args[0]), b = ratOf(e.args[1]); return a !== null && b !== null && b !== '0' ? `#c(${a} ${b})` : null; }
    if (n === 'CODE_CHAR') {
      const k = numOf(e.args[0]);
      return k === null || k > 255 ? null : '#\\' + ({ 32: 'Space', 10: 'Newline', 9: 'Tab' }[k] ?? String.fromCodePoint(k));
    }
    const strOf = (x) => {
      let str = '';
      while (s.tname(x) === 'CONS') {
        const ch = x.args[0];
        if (s.tname(ch) !== 'CODE_CHAR') return null;
        const k = numOf(ch.args[0]);
        if (k === null) return null;
        str += String.fromCodePoint(k);
        x = x.args[1];
      }
      return s.tname(x) === 'NIL' ? str : null;
    };
    if (n === 'STR') { const str = strOf(e.args[0]); return str === null ? null : JSON.stringify(str); }
    if (n === 'INTERN_IN_PACKAGE_OF_SYMBOL' && s.tname(e.args[0]) === 'STR') {
      const w = s.tname(e.args[1]), str = strOf(e.args[0].args[0]);
      if (str === null) return null;
      const sym = /^[A-Z0-9*+\-<>=\/!?%&$^~@_.]+$/.test(str) && !/^[+-]?[0-9]+(\/[0-9]+)?$/.test(str) ? str : `|${str}|`;
      if (w === 'W_ACL2') return `'${sym}`;
      if (w === 'W_KEYWORD') return `:${sym}`;
      return null;
    }
    if (n === 'CONS') {
      const items = [];
      let x = e;
      while (s.tname(x) === 'CONS') { const a = s.constStr(x.args[0]); if (a === null) return null; items.push(a.replace(/^'/, '')); x = x.args[1]; }
      const t = s.constStr(x);
      if (t === null) return null;
      return t === 'NIL' ? `'(${items.join(' ')})` : `'(${items.join(' ')} . ${t.replace(/^'/, '')})`;
    }
    return null;
  },

  /** The type of a constructor term (a recognizer name), or null. */
  shellOf(s, e) { return CTORS[s.tname(e)]?.[0] ?? null; },
  disjoint: () => true,
  decides: () => true,
  recTrue(s, R, e) {
    return s.use(CTORS[s.tname(e)][1], [], {}, s.c.app('eq', s.c.app(R, e), s.T));
  },
  recFalse(s, R, e) {
    const sh = s.shellOf(e);
    return s.use(`${sh}_${R}e`, [s.recTrue(sh, e)]);
  },
  diff(s, a, b) {
    const na = s.tname(a), nb = s.tname(b);
    if (na === 'T' && nb === 'NIL') return s.use('T_ne_NIL');
    if (na === 'NIL' && nb === 'T') return s.use('NIL_ne_T');
    // T and NIL against other symbols: as interned symbols with their names spelled out
    if ((na === 'T' || na === 'NIL') && nb === 'INTERN_IN_PACKAGE_OF_SYMBOL') {
      // T = (INTERN-IN-PACKAGE-OF-SYMBOL "T" 'LISP::WITNESS), with the name spelled out (cached)
      const eq = s.lemmaOnce(`${na}_SPELLED`, () => {
        const def = s.use(na === 'T' ? 'T_INTERNe' : 'NIL_INTERNe');
        return s.mp('eqtr', def, s.simpClosed(def.concl.args[1]).pf);
      });
      const d = s.diff(eq.concl.args[1], b);
      return d ? s.use('ne_of_eq_ne', [eq, d]) : null;
    }
    if ((nb === 'T' || nb === 'NIL') && na === 'INTERN_IN_PACKAGE_OF_SYMBOL') { const d = s.diff(b, a); return d ? s.mp('necom', d) : null; }
    // natural numerals
    if (natOf(s, a) !== null && natOf(s, b) !== null) return neNum(s, a, b);
    // characters, strings and symbols with different codes / characters / names
    if (na === 'CODE_CHAR' && nb === 'CODE_CHAR' && natOf(s, a.args[0]) !== null && natOf(s, b.args[0]) !== null) {
      if (natOf(s, a.args[0]) > 255 || natOf(s, b.args[0]) > 255) return null;
      return s.use('code_char_ne2', [charCode(s, a.args[0]), charCode(s, b.args[0]), neNum(s, a.args[0], b.args[0])]);
    }
    if (na === 'STR' && nb === 'STR') {
      const d = s.diff(a.args[0], b.args[0]);
      const ca = d && charList(s, a.args[0]), cb = ca && charList(s, b.args[0]);
      return cb ? s.use('str_ne', [ca, cb, d]) : null;
    }
    if (na === 'INTERN_IN_PACKAGE_OF_SYMBOL' && nb === 'INTERN_IN_PACKAGE_OF_SYMBOL') {
      const [x, w] = a.args, [y, v] = b.args;
      const pw = WITNESS_SYMBOLP[s.tname(w)], pv = WITNESS_SYMBOLP[s.tname(v)];
      if (!pw || !pv || s.tname(x) !== 'STR' || s.tname(y) !== 'STR') return null;
      const d = s.diff(x, y);
      if (!d) return null;
      const strp = (e) => s.use('trud', [s.use('holds_eqT', [s.a1i(s.use('STRINGP_STRe', [], { a: e.args[0] }), s.c.app('tru'))])]);
      return s.use('sym_ne', [strp(x), strp(y), s.use(pw), s.use(pv), d]);
    }
    if (na === 'ZERO' && nb === 'ONE') return s.use('ZERO_ne_ONE');
    if (na === 'ONE' && nb === 'ZERO') return s.mp('necom', s.use('ZERO_ne_ONE'));
    // 0 and a non-zero integer numeral
    const zeroNe = (y) => {
      if (natOf(s, y) > 1) { const f = natFacts(s, y.args[1]); return s.use('ZERO_ne_succ', [f.int, f.nonneg]); }
      const n = negOf(s, y);
      return n ? s.use('ZERO_ne_neg', [posFact(s, n)]) : null;
    };
    if (na === 'ZERO') { const d = zeroNe(b); if (d) return d; }
    if (nb === 'ZERO') { const d = zeroNe(a); if (d) return s.mp('necom', d); }
    const sa = s.shellOf(a), sb = s.shellOf(b);
    if (!sa || !sb) return null;
    if (sa !== sb) return s.use(`ne_${sa}`, [s.recTrue(sa, a), s.recFalse(sa, b)]);
    if (na === 'CONS' && nb === 'CONS') {
      const d1 = s.diff(a.args[0], b.args[0]);
      if (d1) return s.use('CONS_ne1', [d1], { b: a.args[1], d: b.args[1] });
      const d2 = s.diff(a.args[1], b.args[1]);
      return d2 ? s.use('CONS_ne2', [d2], { a: a.args[0], c: b.args[0] }) : null;
    }
    return null;
  },
  numProof: () => null,
  /** `holds x` when the context says x has a type that does not contain NIL. */
  /** `G -> holds p` when cx's arithmetic facts are contradictory; or null. */
  refute(s, cx, p) { return refuteCtx(s, cx, p); },
  samePoly(s, a, b) { return samePoly(s, a, b); },
  knownHolds(s, cx, t) {
    for (const R of ['CONSP', 'STRINGP', 'CHARACTERP', 'ACL2_NUMBERP', 'INTEGERP', 'RATIONALP', 'COMPLEX_RATIONALP']) {
      const f = cx.find(s.c.app('holds', s.c.app(R, t)));
      if (f) return s.use(`${R}_nonnil`, [s.use('hd_bool', [s.use((TYPES[R] ?? BOOLS[R]), [], { a: t }), f])]);
    }
    return null;
  },
  /** (CAR x) = (CDR x) = NIL when x is not a cons; numeric recognizers and signs. */
  root(s, cx, e, name) {
    const done = (p) => ({ to: p.concl.args[1], pf: s.a1i(p, cx.G) });
    // (equal x y) for numbers equal up to associativity and commutativity
    // of + and *, and cancellation (these would loop as rewrite rules)
    // a sum whose terms cancel, e.g. (+ o 2 lb (- (+ 2 lb))) = o
    if (name === 'BINARY_PLUS') { const sc = sumCancel(s, e); if (sc) return { to: sc.to, pf: s.a1i(sc.pf, cx.G) }; }
    if (name === 'EQUAL') {
      const p = arithEqual(s, cx, e);
      if (p) return { to: s.T, pf: p };
      // (equal a b) is false when linear arithmetic gives (< a b) or (< b a)
      const [x, y] = e.args;
      if (x !== y && hasLT(s, cx)) for (const [u, v] of [[x, y], [y, x]]) {
        const lt = linear(s, cx, s.c.app('LT', u, v), true);
        if (!lt) continue;
        const ne = s.use('lin_neq', [s.use('holds_eqT', [lt])]);
        return { to: s.F, pf: u === x ? ne : s.use('eqtrd', [s.a1i(s.use('EQUAL_symm', [], { a: x, b: y }), cx.G), ne]) };
      }
      // a number is not equal to a non-number (e.g. a cons)
      if (x !== y && s.env.hasThm('neq_num')) for (const [u, v] of [[x, y], [y, x]]) {
        const nv = notNum(s, cx, v), nu = nv && numProof(s, cx, u);
        if (!nu) continue;
        const ne = s.use('neq_num', [nu, nv]);
        return { to: s.F, pf: u === x ? ne : s.use('eqtrd', [s.a1i(s.use('EQUAL_symm', [], { a: x, b: y }), cx.G), ne]) };
      }
    }
    // numeric types from the context: integer -> rational -> number,
    // rational -> not complex-rational, complex-rational -> number, not rational
    if (NUMTYPES.includes(name)) {
      const p = numType(s, cx, name, e.args[0]);
      if (p) return p;
    }
    // a number (e.g. by an integerp fact) is not a cons, symbol, string or character
    if (TYPES[name] && name !== 'ACL2_NUMBERP' && !s.shellOf(e.args[0])) {
      const p = numType(s, cx, 'ACL2_NUMBERP', e.args[0]);
      if (p) return { to: s.F, pf: s.use(`ACL2_NUMBERP_${name}d`, [p.pf]) };
    }
    if (BOOLS[name] && name !== 'LT') {
      const x = e.args[0], sh = s.shellOf(x);
      // a symbol, string, ... is not a number
      if (sh && sh !== 'ACL2_NUMBERP') return done(s.use(`${sh}_${name}e`, [s.recTrue(sh, x)]));
      const i = intFact(s, x);
      if (i) {
        if (name === 'INTEGERP') return done(i);
        if (name === 'RATIONALP') return done(s.use('rat_of_int', [i]));
        return done(s.use('crp_of_rat', [s.use('rat_of_int', [i])]));
      }
      return null;
    }
    if (name === 'LT') {
      const [a, b] = e.args;
      // (< (acl2-count x) (acl2-count y)) for x a CONS component of y
      if (s.tname(a) === 'ACL2_COUNT' && s.tname(b) === 'ACL2_COUNT') {
        const p = countSub(s, cx.G, a.args[0], b.args[0], 0);
        const bp = p && s.boolProof(e);
        if (bp) return { to: s.T, pf: s.use('hd_bool', [bp, p]) };
      }
      if (s.tname(b) === 'ZERO') {
        if (natOf(s, a) > 0) return done(natFacts(s, a).nonneg);
        const n = negOf(s, a);
        if (n) return done(s.use('LT_neg_0e', [posFact(s, n)]));
      }
      if (s.tname(a) === 'ZERO') {
        if (natOf(s, b) > 1) return done(posFact(s, b));
        const n = negOf(s, b);
        if (n) return done(s.use('LT_0_nege', [posFact(s, n)]));
      }
      if (natOf(s, a) !== null && natOf(s, b) !== null) return done(ltNum(s, a, b));
      // linear arithmetic over the context facts
      const lt = linear(s, cx, e, true);
      if (lt) return { to: s.T, pf: lt };
      const ge = linear(s, cx, e, false);
      if (ge) return { to: s.F, pf: ge };
      return null;
    }
    if (name !== 'CAR' && name !== 'CDR') return null;
    const a = e.args[0];
    let nc = null;
    const f = cx.find(s.c.app('not', s.c.app('holds', s.c.app('CONSP', a))));
    if (f) nc = s.use('nhd_F', [f]);
    else if (s.shellOf(a) && s.shellOf(a) !== 'CONSP') nc = s.a1i(s.recFalse('CONSP', a), cx.G);
    if (!nc) return null;
    return { to: s.F, pf: s.use(name === 'CAR' ? 'CAR_nconsd' : 'CDR_nconsd', [nc]) };
  },
  typeOf(n) {
    if (n === 'T' || n === 'NIL') return 'bool';
    if (['BINARY_PLUS', 'BINARY_STAR', 'UNARY_MINUS', 'ZERO', 'ONE', 'ACL2_COUNT', 'LEN', 'FIX'].includes(n)) return 'num';
    if (TYPES[n] || BOOLS[n] || ['EQUAL', 'NOT', 'IMPLIES', 'IFF', 'BOOLEANP', 'ATOM'].includes(n)) return 'bool';
    return null;
  },
  /** Display: write each numeral (BINARY_PLUS ONE ... ONE) as #n. */
  abbrev(text) {
    let out = '', i = 0;
    const open = '(BINARY_PLUS ONE ';
    while (i < text.length) {
      let k = 0, j = i;
      while (text.startsWith(open, j)) { k++; j += open.length; }
      if (k > 0 && text.startsWith('ONE', j) && text.slice(j + 3, j + 3 + k) === ')'.repeat(k)) {
        out += `#${k + 1}`;
        i = j + 3 + k;
      } else if (k > 0) { out += text.slice(i, i + open.length); i += open.length; }
      else out += text[i++];
    }
    return out;
  },
};
