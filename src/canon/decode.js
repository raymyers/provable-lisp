// Decode ACL2 terms (from the prover's checkpoints) back to Canon syntax.

import { readAll } from '../sexp.js';
import { prune, unify } from './types.js';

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
    case 'CONSP': {
      // (consp x) for x of a two-constructor type: x is not its constant one
      const t = typeof a[0] === 'string' ? prover.names.get(a[0])?.type : null;
      const T = t && prune(t);
      const D = T?.k === 'con' ? prog.types.get(T.name) : null;
      const nul = D && D.ctors.length === 2 && D.ctors.find((c) => !c.fields.length);
      if (nul && prover.shape(T.name) === 'nilcons') return ['not', ['=', d(a[0]), nul.name]];
      break;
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
    case 'CONS': {
      // a tagged constructor: (cons 'tag (cons f1 .. nil)) is (ctor f1 ..)
      const tag = Array.isArray(a[0]) && a[0][0] === 'QUOTE' ? prover.names.get(a[0][1])?.tag : null;
      const c = tag && prog.ctors.get(tag);
      if (c) {
        const fs = [];
        let y = a[1];
        while (Array.isArray(y) && y[0] === 'CONS' && fs.length < c.fields.length) { fs.push(y[1]); y = y[2]; }
        if (fs.length === c.fields.length && (y === 'NIL' || (Array.isArray(y) && y[0] === 'QUOTE' && y[1] === 'NIL'))) {
          const { fields: fts } = prog.ctorType(c);
          return [tag, ...fs.map((f, k) => d(f, wantOf(fts[k])))];
        }
      }
      return ['cons', d(a[0]), d(a[1], 'list')];
    }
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

/**
 * Names for the parts of destructured values in prover terms. For each
 * variable of a datatype whose fields the terms take apart with car/cdr, the
 * constructor it was built by and a name for each field: (car (cdr t)) becomes
 * v in the case (t (node l v r)). Fields that are themselves taken apart
 * become nested patterns. `fields` (ACL2 text -> Canon) is extended in place,
 * keeping names already in it. Returns the bindings, as ((t (node l v r)) ..);
 * the hypotheses that they make redundant, as ACL2 text (constructor tests); and
 * the names of Nat values.
 */
export function shapeNames(prover, terms, fields, taken = new Set(), rootTypes = new Map()) {
  const prog = prover.prog;
  const keys = new Set(), hypEq = [];
  const scan = (x) => {
    if (!Array.isArray(x)) return;
    keys.add(showAcl2(x));
    if (x[0] === 'EQUAL') hypEq.push(x);
    x.forEach(scan);
  };
  terms.forEach(scan);
  const U = (x) => (Array.isArray(x) ? x.map(U) : typeof x === 'string' ? x.toUpperCase() : x);
  const used = new Set(taken);
  for (const v of fields.values()) if (typeof v === 'string') used.add(v);
  const fresh = (base) => { let n = base, k = 1; while (used.has(n)) n = `${base}${++k}`; used.add(n); return n; };
  const where = [], implied = new Set(), nats = new Set();
  const isNat = (t) => { t = prune(t); return t.k === 'con' && t.name === 'Nat'; };
  const expand = (y, T, depth) => {
    T = prune(T);
    if (depth > 4 || T.k !== 'con') return null;
    const D = prog.types.get(T.name);
    if (!D || D.opaque) return null;
    const ky = showAcl2(y);
    if (!keys.has(`(CAR ${ky})`) && !keys.has(`(CDR ${ky})`)) return null;
    const withFields = D.ctors.filter((c) => c.fields.length);
    let c = null;
    if (withFields.length === 1) c = withFields[0];
    else {
      // tagged: a hypothesis (equal (car y) 'tag)
      for (const e of hypEq) {
        const [a, b] = e.slice(1);
        const tagOf = (q) => (Array.isArray(q) && q[0] === 'QUOTE' ? prover.names.get(q[1])?.tag : null);
        const hit = showAcl2(a) === `(CAR ${ky})` ? tagOf(b) : showAcl2(b) === `(CAR ${ky})` ? tagOf(a) : null;
        if (hit) { c = prog.ctors.get(hit); break; }
      }
    }
    if (!c) return null;
    const { result, fields: fts } = prog.ctorType(c);
    try { unify(result, T); } catch { return null; }
    const test = U(prover.ctorTest(c.name, y));
    const parts = test[0] === 'AND' ? test.slice(1) : [test];
    for (const p of parts) { implied.add(showAcl2(p)); if (p[0] === 'EQUAL') implied.add(showAcl2(['EQUAL', p[2], p[1]])); }
    // (and the inner cells of a value with three or more fields, from its type)
    if (prover.shape(c.type) === 'nilcons') { let z = y; for (let i = 1; i <= c.fields.length - 2; i++) { z = ['CDR', z]; implied.add(showAcl2(['CONSP', z])); } }
    // (and the nil at the end of a tagged value, or of a one-field nilcons one)
    const n = c.fields.length;
    const endAt = prover.shape(c.type) === 'tagged' ? n + 1 : n === 1 ? 1 : 0;
    if (endAt) {
      let z = y;
      for (let i = 0; i < endAt; i++) z = ['CDR', z];
      for (const e of [['NOT', z], ['EQUAL', z, 'NIL'], ['EQUAL', 'NIL', z], ['EQUAL', z, ['QUOTE', 'NIL']]]) implied.add(showAcl2(e));
    }
    const pat = [c.name];
    c.fields.forEach((f, k) => {
      const path = U(prover.field(c.name, k, y));
      const kp = showAcl2(path);
      const sub = expand(path, fts[k], depth + 1);
      if (sub) { fields.set(kp, sub); pat.push(sub); return; }
      const name = typeof fields.get(kp) === 'string' ? fields.get(kp) : fresh(f.name);
      fields.set(kp, name);
      if (isNat(fts[k])) nats.add(name);
      pat.push(name);
    });
    return pat;
  };
  // the variables: of the property (rootTypes, by ACL2 symbol), else as the names map has them
  const info = (x) => rootTypes.get(x) ?? (prover.names.get(x)?.var && prover.names.get(x)?.type ? prover.names.get(x) : null);
  const roots = new Set();
  const vars = (x) => { if (typeof x === 'string') { if (info(x)) roots.add(x); } else if (Array.isArray(x) && x[0] !== 'QUOTE') x.forEach(vars); };
  terms.forEach(vars);
  for (const r of roots) {
    const n = info(r);
    used.add(n.var);
    if (isNat(n.type)) nats.add(n.var);
  }
  for (const r of roots) {
    const n = info(r);
    const pat = expand(r, n.type, 0);
    if (pat) where.push([n.var, pat]);
  }
  return { where, implied, nats };
}

/** Internal names in a prover message (v-xs, c-push) as Canon names. */
export function decodeMessage(prover, msg) {
  return msg.replace(/\b([vcf])[-_]([a-z0-9^$_-]+)/gi, (m) => {
    const n = prover.names.get(m.toUpperCase());
    if (n?.var) return n.var;
    if (n?.fn) return n.fn;
    return m.replace(/^[vc][-_]/i, '');
  });
}
