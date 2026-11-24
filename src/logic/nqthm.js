// The Nqthm logic (Boyer and Moore's "ground zero" theory), as a descriptor
// for the prover: base theory examples/nqthm.mm0, shells, surface syntax.

import { fail } from '../prover.js';

const BOOL_LEMMA = { NUMBERP: 'NUMBERP_bool', LISTP: 'LISTP_bool', LITATOM: 'LITATOM_bool', NEGATIVEP: 'NEGATIVEP_bool' };
// accessor -> [guard recognizer, polarity, decrease lemma]
const ACCESSORS = {
  CAR: ['LISTP', true, 'lt_CAR'], CDR: ['LISTP', true, 'lt_CDR'],
  UNPACK: ['LITATOM', true, 'lt_UNPACK'], NEGATIVE_GUTS: ['NEGATIVEP', true, 'lt_NEGATIVE_GUTS'],
  SUB1: ['ZEROP', false, 'lt_SUB1'],
};
const ZA = { app: 'ZEROP', args: [{ v: 'A' }] }, ZB = { app: 'ZEROP', args: [{ v: 'B' }] };
const SUB1A = { app: 'SUB1', args: [{ v: 'A' }] }, SUB1B = { app: 'SUB1', args: [{ v: 'B' }] };
const SHELL = { CONS: 'LISTP', ADD1: 'NUMBERP', ZERO: 'NUMBERP', PACK: 'LITATOM', MINUS: 'NEGATIVEP', TRUE: 'T', FALSE: 'F' };
const REC_TRUE = { CONS: 'LISTP_CONS', ADD1: 'NUMBERP_ADD1', ZERO: 'NUMBERP_ZERO', PACK: 'LITATOM_PACK', MINUS: 'NEGATIVEP_MINUS' };

const num = (n) => { let e = { app: 'ZERO', args: [] }; for (let i = 0; i < n; i++) e = { app: 'ADD1', args: [e] }; return e; };

export const nqthm = {
  name: 'nqthm',
  title: 'Nqthm',
  base: 'nqthm', // nqthm.mm0 / nqthm.mmb
  T: 'TRUE', F: 'FALSE',
  wfDefault: 'ZERO',
  count: 'COUNT', countName: 'COUNT', lt: 'LESSP', ordP: 'ORDINALP', ordLt: 'ORD_LESSP',
  numRec: 'NUMBERP', consRec: 'LISTP',
  constSyms: ['T', 'F', 'NIL'],
  guardNote: 'the Nqthm logic has no guards or modes',
  measureHelp: 'each recursive call must apply CAR/CDR/SUB1/... to the same argument, under a test (LISTP x), (NOT (ZEROP x)), ...',
  prompt: 'NQTHM> ',

  // surface function name -> MM0 term name
  builtin: {
    EQUAL: 'EQUAL', IF: 'IF', NOT: 'NOT', AND: 'AND', OR: 'OR', IMPLIES: 'IMPLIES',
    TRUEP: 'TRUEP', FALSEP: 'FALSEP', ZEROP: 'ZEROP', FIX: 'FIX',
    ADD1: 'ADD1', SUB1: 'SUB1', NUMBERP: 'NUMBERP', ZERO: 'ZERO',
    CONS: 'CONS', CAR: 'CAR', CDR: 'CDR', LISTP: 'LISTP',
    PACK: 'PACK', UNPACK: 'UNPACK', LITATOM: 'LITATOM',
    MINUS: 'MINUS', NEGATIVEP: 'NEGATIVEP', 'NEGATIVE-GUTS': 'NEGATIVE_GUTS',
    COUNT: 'COUNT', PLUS: 'PLUS', LESSP: 'LESSP', 'ORD-LESSP': 'ORD_LESSP', ORDINALP: 'ORDINALP',
    TRUE: 'TRUE', FALSE: 'FALSE',
  },
  boolLemma: BOOL_LEMMA,
  accessors: ACCESSORS,
  /** The accessor applied to the formal in a recursive call argument, as [test, polarity, lemma]. */
  accessor(a, formal) {
    if (!a.app || !ACCESSORS[a.app] || a.args[0].v !== formal) return null;
    return ACCESSORS[a.app];
  },
  // unconditional equations used as left-to-right rewrite rules by the simplifier
  shellRules: [
    'CAR_CONS', 'CDR_CONS', 'LISTP_CONS', 'NUMBERP_ADD1', 'NUMBERP_ZERO', 'LITATOM_PACK', 'UNPACK_PACK',
    'NEGATIVEP_MINUS', 'SUB1_ADD1', 'SUB1_ZERO', 'NEGATIVE_GUTS_MINUS', 'COUNT_ZERO',
    'NUMBERP_TRUE', 'NUMBERP_FALSE', 'LISTP_TRUE', 'LISTP_FALSE', 'LITATOM_TRUE', 'LITATOM_FALSE',
    'NEGATIVEP_TRUE', 'NEGATIVEP_FALSE', 'EQUAL_id', 'IF_TRUE', 'IF_FALSE', 'IF_same', 'NUMBERP_COUNT', 'NUMBERP_SUB1', 'NUMBERP_FIX', 'NUMBERP_PLUS',
  ],
  projRules: ['CAR_CONS', 'CDR_CONS'],
  openable: new Set(['NOT', 'AND', 'OR', 'IMPLIES', 'TRUEP', 'FALSEP', 'ZEROP', 'FIX']),
  // primitive recursive functions, opened with their defining axioms
  prims: {
    PLUS: { name: 'PLUS', formals: ['a', 'b'], defThm: 'PLUS_def' }, LESSP: { name: 'LESSP', formals: ['a', 'b'], defThm: 'LESSP_def' },
    ORDINALP: { name: 'ORDINALP', formals: ['a'], defThm: 'ORDINALP_def' }, ORD_LESSP: { name: 'ORD_LESSP', formals: ['a', 'b'], defThm: 'ORD_LESSP_def' },
  },
  // induction schemes of the primitive recursive functions
  primInd: {
    PLUS: { name: 'PLUS', mm0: 'PLUS', kind: 'rec', k: 0, nqFormals: ['A', 'B'], formals: ['a', 'b'], defThm: 'PLUS_def',
      calls: [{ args: [SUB1A, { v: 'B' }], govs: [{ test: ZA, pol: false }] }],
      guards: [{ acc: 'SUB1', lemma: 'lt_SUB1', test: ZA, pol: false, viaNot: false }] },
    LESSP: { name: 'LESSP', mm0: 'LESSP', kind: 'rec', k: 0, nqFormals: ['A', 'B'], formals: ['a', 'b'], defThm: 'LESSP_def',
      calls: [{ args: [SUB1A, SUB1B], govs: [{ test: ZB, pol: false }, { test: ZA, pol: false }] }],
      guards: [{ acc: 'SUB1', lemma: 'lt_SUB1', test: ZA, pol: false, viaNot: false }] },
  },

  trueCore: () => ({ app: 'TRUE', args: [] }),
  falseCore: () => ({ app: 'FALSE', args: [] }),
  testWarning(x) {
    if (x === 'NIL' || (Array.isArray(x) && x[0] === 'QUOTE' && x[1] === 'NIL'))
      return 'nil is a literal atom, and true in Nqthm (false is f); this test is always true';
    return null;
  },
  expandSymbol(s, sym) {
    if (sym === 'T') return { app: 'TRUE', args: [] };
    if (sym === 'F') return { app: 'FALSE', args: [] };
    if (sym === 'NIL') return s.quote('NIL');
    if (sym.startsWith(':')) fail(`unexpected keyword ${sym}`);
    return null;
  },
  /** Aliases whose meaning is exactly the Nqthm function. */
  expandForm(s, f, args, { ex, arity }) {
    switch (f) {
      case 'CONSP': arity(1); return { app: 'LISTP', args: [ex(args[0])] };
      case 'ATOM': case 'ENDP': case 'NLISTP': arity(1); return { app: 'NOT', args: [{ app: 'LISTP', args: [ex(args[0])] }] };
      case 'NATP': arity(1); return { app: 'NUMBERP', args: [ex(args[0])] };
      case 'ZP': arity(1); return { app: 'ZEROP', args: [ex(args[0])] };
      case 'NFIX': arity(1); return { app: 'FIX', args: [ex(args[0])] };
      case 'ACL2-COUNT': arity(1); return { app: 'COUNT', args: [ex(args[0])] };
      case 'NULL': arity(1); return { app: 'EQUAL', args: [ex(args[0]), s.quote('NIL')] };
    }
    return null;
  },

  /** Core form of a quoted constant (Nqthm explicit values). */
  quote(s, x) {
    if (typeof x === 'object' && !Array.isArray(x)) {
      if (x.str !== undefined) fail(`strings are not supported in terms: ${JSON.stringify(x.str)}`);
      if (x.den || x.re || x.char !== undefined) fail('rationals, complex numbers and characters are not supported in the Nqthm logic');
      if (x.num < 0) return { app: 'MINUS', args: [num(-x.num)] }; // negative integers are the MINUS shell
      return num(x.num);
    }
    if (typeof x === 'string') {
      if (x === 'T') return { app: 'TRUE', args: [] };
      if (x === 'F') return { app: 'FALSE', args: [] };
      // a literal atom is (PACK '(c1 c2 ... . 0)) of its character codes
      let chars = num(0);
      for (const ch of [...x].reverse()) chars = { app: 'CONS', args: [num(ch.codePointAt(0)), chars] };
      return { app: s.atomDef(x, { app: 'PACK', args: [chars] }), args: [] };
    }
    let e = x.tail !== undefined ? s.quote(x.tail) : s.quote('NIL');
    for (let i = x.length - 1; i >= 0; i--) e = { app: 'CONS', args: [s.quote(x[i]), e] };
    return e;
  },

  /** Recognize an explicit value and print it as Nqthm syntax (or null). */
  constStr(s, e) {
    const n = s.tname(e);
    const qn = s.fnOf(n)?.name;
    if (qn?.startsWith("'") && e.args.length === 0) return qn === "'NIL" ? 'NIL' : qn;
    const numOf = (x) => { let k = 0; while (s.tname(x) === 'ADD1') { k++; x = x.args[0]; } return s.tname(x) === 'ZERO' ? k : null; };
    if (n === 'ZERO' || n === 'ADD1') { const k = numOf(e); return k === null ? null : String(k); }
    if (n === 'TRUE') return 'T';
    if (n === 'FALSE') return 'F';
    if (n === 'MINUS') { const k = numOf(e.args[0]); return k ? `-${k}` : null; }
    if (n === 'PACK') {
      let str = '', x = e.args[0];
      while (s.tname(x) === 'CONS') { const c = numOf(x.args[0]); if (c === null) return null; str += String.fromCodePoint(c); x = x.args[1]; }
      return numOf(x) === 0 && str ? (str === 'NIL' ? 'NIL' : `'${str}`) : null;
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

  /** The shell of a constructor term: recognizer name, 'T', 'F', or null. */
  shellOf(s, e) { return SHELL[s.tname(e)] ?? null; },
  disjoint: () => true,
  decides: () => true,
  recTrue(s, R, e) {
    return s.use(REC_TRUE[s.tname(e)], [], {}, s.c.app('eq', s.c.app(R, e), s.T));
  },
  recFalse(s, R, e) {
    const sh = s.shellOf(e);
    if (sh === 'T') return s.use(`${R}_TRUE`);
    if (sh === 'F') return s.use(`${R}_FALSE`);
    const own = s.recTrue(sh, e);
    const name = `${sh}_${R}`;
    const thm = s.env.thms[s.env.thmId(name)];
    return thm.hyps.length ? s.use(name, [own]) : s.mp(name, own);
  },
  diff(s, a, b) {
    const sa = s.shellOf(a), sb = s.shellOf(b);
    if (!sa || !sb) return null;
    if (sa === 'T' && sb === 'F') return s.use('TRUE_ne_FALSE');
    if (sa === 'F' && sb === 'T') return s.use('FALSE_ne_TRUE');
    if (sa !== sb) {
      if (sa !== 'T' && sa !== 'F') return s.use(`ne_${sa}`, [s.recTrue(sa, a), s.recFalse(sa, b)]);
      return s.mp('necom', s.use(`ne_${sb}`, [s.recTrue(sb, b), s.recFalse(sb, a)]));
    }
    const na = s.tname(a), nb = s.tname(b);
    if (na === 'ZERO' && nb === 'ADD1') return s.use('ZERO_ne_ADD1', [], { a: b.args[0] });
    if (na === 'ADD1' && nb === 'ZERO') return s.use('ADD1_ne_ZERO', [], { a: a.args[0] });
    if (na === 'ADD1') {
      const d = s.diff(a.args[0], b.args[0]), h1 = d && s.numProof(a.args[0]), h2 = h1 && s.numProof(b.args[0]);
      return h2 ? s.use('ADD1_ne', [h1, h2, d]) : null;
    }
    if (na === 'CONS') {
      const d1 = s.diff(a.args[0], b.args[0]);
      if (d1) return s.use('CONS_ne1', [d1], { b: a.args[1], d: b.args[1] });
      const d2 = s.diff(a.args[1], b.args[1]);
      return d2 ? s.use('CONS_ne2', [d2], { a: a.args[0], c: b.args[0] }) : null;
    }
    if (na === 'PACK') { const d = s.diff(a.args[0], b.args[0]); return d ? s.use('PACK_ne', [d]) : null; }
    return null;
  },
  /** `NUMBERP e = TRUE` for numerals (undefined: use type prescriptions). */
  numProof(s, e) {
    const n = s.tname(e);
    if (n === 'ZERO') return s.use('NUMBERP_ZERO');
    if (n === 'ADD1') return s.use('NUMBERP_ADD1', [], { a: e.args[0] });
    return undefined;
  },
  /** Logic-specific root rewrites. */
  root(s, cx, e, name) {
    const c = s.c;
    // (ADD1 a) = 1 when a is not a number
    if (name === 'ADD1' && s.tname(e.args[0]) !== 'ZERO') {
      const nn = cx.find(c.app('not', c.app('holds', c.app('NUMBERP', e.args[0]))));
      if (nn) return { to: c.app('ADD1', c.app('ZERO')), pf: s.use('ADD1_nonnumd', [s.use('nhd_F', [nn])]) };
    }
    // (ADD1 (SUB1 a)) = a when (NOT (ZEROP a))
    if (name === 'ADD1' && s.tname(e.args[0]) === 'SUB1') {
      const a = e.args[0].args[0];
      const nz = cx.find(c.app('not', c.app('holds', c.app('ZEROP', a))));
      if (nz) {
        const h1 = s.use('hd_bool', [s.use('NUMBERP_bool', [], { a }), s.use('ZEROP_n1', [nz])]);
        return { to: a, pf: s.use('sylc', [s.use('ADD1_SUB1', [], { a }), h1, s.use('ZEROP_n2', [nz])]) };
      }
      const isN = cx.find(c.app('holds', c.app('NUMBERP', a)));
      const ne0 = cx.find(c.app('not', c.app('holds', c.app('EQUAL', a, c.app('ZERO')))));
      if (isN && ne0) {
        const h1 = s.use('hd_bool', [s.use('NUMBERP_bool', [], { a }), isN]);
        return { to: a, pf: s.use('sylc', [s.use('ADD1_SUB1', [], { a }), h1, s.use('nhd_EQUAL', [ne0])]) };
      }
    }
    return null;
  },
  typeOf(n) {
    if (n === 'TRUE' || n === 'FALSE') return 'bool';
    if (['ZERO', 'ADD1', 'FIX', 'COUNT'].includes(n)) return 'num';
    if (['EQUAL', 'NUMBERP', 'LISTP', 'LITATOM', 'NEGATIVEP', 'NOT', 'AND', 'OR', 'IMPLIES', 'TRUEP', 'FALSEP', 'ZEROP'].includes(n)) return 'bool';
    return null;
  },
  /** Display: write each numeral (ADD1 (ADD1 ... ZERO)) as #n. */
  abbrev(text) {
    let out = '', i = 0;
    const open = '(ADD1 ';
    while (i < text.length) {
      let k = 0, j = i;
      while (text.startsWith(open, j)) { k++; j += open.length; }
      if (k > 0 && text.startsWith('ZERO', j) && text.slice(j + 4, j + 4 + k) === ')'.repeat(k)) {
        out += `#${k}`;
        i = j + 4 + k;
      } else if (k > 0) { out += text.slice(i, i + open.length); i += open.length; }
      else out += text[i++];
    }
    return out;
  },
};
