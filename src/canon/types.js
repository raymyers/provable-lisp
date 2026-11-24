// Canon types and unification.
//
//   {k:'con', name, args}     a datatype or base type: Nat, (List A), ...
//   {k:'tv', name}            a type variable of a signature (rigid inside its def)
//   {k:'meta', id, ref, num}  an inference variable; num: it must be Nat or Int
//   {k:'fn', args, ret}       the type of a function parameter, (-> A B)
//   {k:'iface', name, args}   an interface parameter, (Order T)

import { CanonError, show } from './reader.js';

export const con = (name, args = []) => ({ k: 'con', name, args });
export const NAT = con('Nat'), INT = con('Int'), BOOL = con('Bool'), UNIT = con('Unit'), STRING = con('String');
export const listOf = (a) => con('List', [a]);
export const maybeOf = (a) => con('Maybe', [a]);
export const ioOf = (a) => con('IO', [a]);

let metaId = 0;
export const meta = (num = false) => ({ k: 'meta', id: ++metaId, ref: null, num });

export function prune(t) {
  while (t.k === 'meta' && t.ref) t = t.ref;
  return t;
}

/** Replace solved metas (and default numeric ones to Nat when `finish`). */
export function zonk(t, finish = false) {
  t = prune(t);
  if (t.k === 'meta') {
    if (finish && t.num) { t.ref = NAT; return NAT; }
    return t;
  }
  if (t.k === 'con' || t.k === 'iface') return t.args.length ? { ...t, args: t.args.map((a) => zonk(a, finish)) } : t;
  if (t.k === 'fn') return { k: 'fn', args: t.args.map((a) => zonk(a, finish)), ret: zonk(t.ret, finish) };
  return t;
}

export function showType(t) {
  t = prune(t);
  switch (t.k) {
    case 'con': case 'iface': return t.args.length ? `(${t.name} ${t.args.map(showType).join(' ')})` : t.name;
    case 'tv': return t.name;
    case 'meta': return t.num ? 'Nat' : `?${t.id}`;
    case 'fn': return `(-> ${[...t.args, t.ret].map(showType).join(' ')})`;
  }
  return '?';
}

function occurs(m, t) {
  t = prune(t);
  if (t === m) return true;
  if (t.k === 'con' || t.k === 'iface') return t.args.some((a) => occurs(m, a));
  if (t.k === 'fn') return t.args.some((a) => occurs(m, a)) || occurs(m, t.ret);
  return false;
}

const isNum = (t) => t.k === 'con' && (t.name === 'Nat' || t.name === 'Int') && !t.args.length;

/** Unify, or return false. */
export function unify(a, b) {
  a = prune(a); b = prune(b);
  if (a === b) return true;
  if (a.k === 'meta') {
    if (b.k === 'meta') { if (a.num) b.num = true; a.ref = b; return true; }
    if (a.num && !isNum(b)) return false;
    if (occurs(a, b)) return false;
    a.ref = b;
    return true;
  }
  if (b.k === 'meta') return unify(b, a);
  if (a.k !== b.k) return false;
  if (a.k === 'tv') return a.name === b.name;
  if (a.k === 'con' || a.k === 'iface') return a.name === b.name && a.args.length === b.args.length && a.args.every((x, i) => unify(x, b.args[i]));
  if (a.k === 'fn') return a.args.length === b.args.length && a.args.every((x, i) => unify(x, b.args[i])) && unify(a.ret, b.ret);
  return false;
}

export function expectType(name, got, want, what) {
  if (!unify(got, want)) throw new CanonError(name, 'E003', `${what}: expected ${showType(want)}, got ${showType(got)}`);
}

/** Substitute type variables by name. */
export function subst(t, m) {
  t = prune(t);
  if (t.k === 'tv') return m.get(t.name) ?? t;
  if (t.k === 'con' || t.k === 'iface') return t.args.length ? { ...t, args: t.args.map((a) => subst(a, m)) } : t;
  if (t.k === 'fn') return { k: 'fn', args: t.args.map((a) => subst(a, m)), ret: subst(t.ret, m) };
  return t;
}

export function typeVars(t, acc = new Set()) {
  t = prune(t);
  if (t.k === 'tv') acc.add(t.name);
  else if (t.k === 'con' || t.k === 'iface') t.args.forEach((a) => typeVars(a, acc));
  else if (t.k === 'fn') { t.args.forEach((a) => typeVars(a, acc)); typeVars(t.ret, acc); }
  return acc;
}

/** Fresh metas for the type variables of a signature. */
export function instantiate(tvs) {
  return new Map([...tvs].map((v) => [v, meta()]));
}

export const isTypeVarName = (s) => /^[A-Z]$/.test(s);

/** Parse a type written in source; `types` maps datatype names to their arity, `ifaces` interface names. */
export function parseType(x, types, ifaces, where) {
  const bad = () => { throw new CanonError(where, 'E003', `bad type ${show(x)}`); };
  if (typeof x === 'string') {
    if (types.has(x)) { if (types.get(x).params.length) bad(); return con(x); }
    if (isTypeVarName(x)) return { k: 'tv', name: x };
    throw new CanonError(where, 'E002', `unknown type ${x}`);
  }
  if (!Array.isArray(x) || !x.length || typeof x[0] !== 'string') bad();
  if (x[0] === '->') {
    if (x.length < 3) bad();
    const ts = x.slice(1).map((y) => parseType(y, types, ifaces, where));
    return { k: 'fn', args: ts.slice(0, -1), ret: ts.at(-1) };
  }
  const args = x.slice(1).map((y) => parseType(y, types, ifaces, where));
  if (ifaces.has(x[0])) {
    if (ifaces.get(x[0]).tparams.length !== args.length) bad();
    return { k: 'iface', name: x[0], args };
  }
  if (!types.has(x[0])) throw new CanonError(where, 'E002', `unknown type ${x[0]}`);
  if (types.get(x[0]).params.length !== args.length) throw new CanonError(where, 'E003', `${x[0]} takes ${types.get(x[0]).params.length} type arguments`);
  return con(x[0], args);
}
