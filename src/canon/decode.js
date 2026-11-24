// Decode ACL2 terms (from the prover's checkpoints) back to Canon syntax.

import { readAll } from '../sexp.js';
import { prune } from './types.js';

/**
 * `names` maps ACL2 symbols (uppercase) to what they stand for; `fields`
 * maps ACL2 accessor terms (as text) to Canon pattern variables, so that
 * (car xs) prints as h in the case (cons h t).
 */
export function decodeTerm(prover, text, fields = new Map()) {
  const forms = readAll(text);
  return forms.length ? decode(prover, forms[0], fields) : null;
}

export function decode(prover, x, fields = new Map(), want = null) {
  const prog = prover.prog;
  const key = showAcl2(x);
  if (fields.has(key)) return fields.get(key);
  if (typeof x === 'string') {
    if (x === 'T') return 'true';
    if (x === 'NIL') return want === 'list' ? 'nil' : want === 'bool' || want === null ? 'false' : 'nil';
    const n = prover.names.get(x);
    if (n?.var) return n.var;
    return x.toLowerCase().replace(/\^(.)/g, (_, c) => c.toUpperCase()).replace(/^v-/, '');
  }
  if (!Array.isArray(x)) {
    if ('num' in x) return BigInt(x.num);
    if ('str' in x) return x;
    return '?';
  }
  const [h, ...a] = x;
  const d = (y, w = null) => decode(prover, y, fields, w);
  if (h === 'QUOTE') {
    const v = a[0];
    if (typeof v === 'string') { const n = prover.names.get(v); if (n?.tag) return n.tag; if (v === 'NIL') return 'nil'; if (v === 'T') return 'true'; return v.toLowerCase(); }
    if (v && typeof v === 'object' && 'num' in v) return BigInt(v.num);
    return quoted(v);
  }
  switch (h) {
    case 'EQUAL': {
      // NIL beside a variable of a datatype is the empty list (or none), not false
      const ty = (y) => (typeof y === 'string' ? prover.names.get(y)?.type : null);
      const w = (y) => { const t = ty(y) && prune(ty(y)); return t && t.k === 'con' && t.name !== 'Bool' ? 'list' : null; };
      return ['=', d(a[0], w(a[1])), d(a[1], w(a[0]))];
    }
    case 'NOT': return ['not', d(a[0], 'bool')];
    case 'IMPLIES': return ['implies', d(a[0], 'bool'), d(a[1], 'bool')];
    case 'IF': {
      if (a[2] === 'NIL') return ['and', d(a[0], 'bool'), d(a[1], 'bool')];
      if (a[1] === 'T') return ['or', d(a[0], 'bool'), d(a[2], 'bool')];
      return ['if', d(a[0], 'bool'), d(a[1]), d(a[2])];
    }
    case 'AND': return ['and', ...a.map((y) => d(y, 'bool'))];
    case 'OR': return ['or', ...a.map((y) => d(y, 'bool'))];
    case 'CONS': return ['cons', d(a[0]), d(a[1], 'list')];
    case 'BINARY-+': case '+': return flat('+', a.map((y) => d(y)));
    case 'BINARY-*': case '*': return flat('*', a.map((y) => d(y)));
    case 'UNARY--': return ['-', 0n, d(a[0])];
    case '<': return ['<', d(a[0]), d(a[1])];
    case 'ACL2-COUNT': return ['size', d(a[0])];
    case 'NFIX': case 'IFIX': case 'FIX': return d(a[0]);
    case 'NATP': case 'INTEGERP': case 'BOOLEANP': return 'true';
  }
  const n = prover.names.get(h);
  if (n?.size) return ['size', d(a.at(-1))];
  if (n?.fn) {
    const def = prog.defs.get(n.fn);
    const vargs = a.slice(n.caps ?? 0);
    const tnames = (n.ds ?? []).map((ds) => ds.k === 'def' || ds.k === 'impl' ? ds.name : ds.k === 'stub' ? ds.param : ds.k === 'free' ? ds.name.replace(/^f-/, '') : '(fn ...)');
    const vals = vargs.map((y, k) => d(y, wantOf(def?.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface')[k]?.type)));
    // template arguments go back to their parameter positions
    const out = [n.fn];
    let ti = 0, vi = 0;
    for (const p of def?.params ?? []) out.push(p.type.k === 'fn' || p.type.k === 'iface' ? tnames[ti++] : vals[vi++]);
    if (!def) out.push(...vals);
    return out;
  }
  if (n?.method) return [n.method, ...a.map((y) => d(y))];
  if (n?.param) return [n.param, ...a.map((y) => d(y))];
  if (n?.recognizer) return 'true';
  return [String(h).toLowerCase(), ...a.map((y) => d(y))];
}

function wantOf(t) {
  if (!t) return null;
  t = prune(t);
  if (t.k === 'con' && t.name === 'Bool') return 'bool';
  if (t.k === 'con' && t.name === 'List') return 'list';
  return null;
}

const flat = (op, xs) => {
  const items = xs.flatMap((y) => (Array.isArray(y) && y[0] === op ? y.slice(1) : [y]));
  // constants are folded and put first, as written in Canon: (+ 2 (ln t))
  const nums = items.filter((y) => typeof y === 'bigint');
  const rest = items.filter((y) => typeof y !== 'bigint');
  if (nums.length <= 1) return [op, ...nums, ...rest];
  const k = nums.reduce((a, b) => (op === '+' ? a + b : a * b));
  return rest.length ? [op, k, ...rest] : k;
};

function quoted(v) {
  // a quoted list constant
  if (Array.isArray(v)) return v.length ? ['list', ...v.map(quoted)] : 'nil';
  if (typeof v === 'object' && 'num' in v) return BigInt(v.num);
  return typeof v === 'string' ? (v === 'NIL' ? 'nil' : v.toLowerCase()) : '?';
}

export function showAcl2(x) {
  if (Array.isArray(x)) return `(${x.map(showAcl2).join(' ')})`;
  if (typeof x === 'string') return x;
  if (x && typeof x === 'object' && 'num' in x) return String(x.num);
  if (x && typeof x === 'object' && 'str' in x) return JSON.stringify(x.str);
  return String(x);
}
