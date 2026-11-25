// canon ask: queries.
import { CanonError, show } from './reader.js';
import { Interp, valueSexp } from './eval.js';
import { Tester } from './testing.js';
import { meta, prune } from './types.js';
import { Prover, Scope, acl2Text, mangle } from './prover.js';
import { readAll } from '../sexp.js';
import { decodeTerm } from './decode.js';
import { scrutParam } from './proof.js';

export async function ask(prog, file, q) {
  if (!Array.isArray(q) || typeof q[0] !== 'string') throw new CanonError('query', 'E001', `unknown query ${show(q)}`);
  const [kind, arg] = q;
  switch (kind) {
    case 'eval': {
      const e = prog.term(arg);
      return [valueSexp(new Interp(prog).ev(e, new Map(), new Map()))];
    }
    case 'test': {
      let params, body, name;
      if (typeof arg === 'string' && prog.props.has(arg)) ({ params, body, name } = prog.props.get(arg));
      else {
        const vars = freeTermVars(prog, arg);
        body = prog.term(arg, vars);
        params = [...vars].map(([n, type]) => ({ name: n, type }));
        name = null;
      }
      const r = new Tester(prog).test(params, body);
      if (r.ok) return [['pass', ...(name ? [name] : []), ':tested', BigInt(r.tested)]];
      return [['fail', ...(name ? [name] : []), ':counterexample', r.counterexample]];
    }
    case 'simp': {
      const vars = freeTermVars(prog, arg);
      const e = prog.term(arg, vars);
      const P = new Prover(prog, file);
      const names = [...vars.keys()];
      for (const n of names) P.nameOf(`v-${mangle(n)}`, { var: n });
      const scope = new Scope(P, names, new Map(names.map((n) => [n, `v-${mangle(n)}`])));
      const t = P.term(e, scope, { tenv: new Map(), self: null });
      const r = P.session.simplifyTerm(readAll(acl2Text(t))[0], names.map((n) => `V-${mangle(n)}`.toUpperCase()));
      const used = [];
      for (const u of r.used) {
        const n = P.names.get(u);
        const canon = n?.fn ?? [...P.thmOf].find(([, i]) => i.thm.toUpperCase() === u)?.[0];
        if (canon && !used.includes(canon)) used.push(canon);
      }
      return [['simp', decodeTerm(P, r.text), ':rules', used]];
    }
    case 'plan': {
      const p = prog.props.get(arg);
      if (!p) throw new CanonError('query', 'E002', `unknown property ${show(arg)}`);
      return [plan(prog, p)];
    }
    case 'rules': {
      if (!prog.defs.has(arg)) throw new CanonError('query', 'E002', `unknown function ${show(arg)}`);
      const out = ['rules', arg, ['defun', arg]];
      for (const p of prog.props.values()) {
        let c = p.src[3];
        while (Array.isArray(c) && c[0] === 'implies') c = c[2];
        const lhs = Array.isArray(c) && c[0] === '=' ? c[1] : c;
        if (Array.isArray(lhs) && lhs[0] === arg) out.push(['defprop', p.name, ...(p.simp ? [':simp'] : [])]);
      }
      return [out];
    }
  }
  throw new CanonError('query', 'E016', `query ${kind} is not implemented yet`);
}

/** Free variables of a query term get inferred types. */
export function freeTermVars(prog, x, acc = new Map(), bound = new Set()) {
  const known = (s) => s === 'true' || s === 'false' || s === '_' || prog.ctors.has(s) || prog.defs.has(s) || prog.impls.has(s);
  const go = (y, b) => {
    if (typeof y === 'string') { if (!known(y) && !b.has(y) && !acc.has(y) && !/^[-+*/%<>=?]/.test(y)) acc.set(y, meta()); return; }
    if (!Array.isArray(y) || !y.length) return;
    if (y[0] === 'let' && Array.isArray(y[1])) {
      const b2 = new Set(b);
      for (const bind of y[1]) { if (Array.isArray(bind)) { go(bind[1], b2); b2.add(bind[0]); } }
      return go(y[2], b2);
    }
    if (y[0] === 'fn' && Array.isArray(y[1])) return go(y[2], new Set([...b, ...y[1].map((p) => (Array.isArray(p) ? p[0] : p))]));
    if (y[0] === 'match') {
      go(y[1], b);
      for (const cl of y.slice(2)) if (Array.isArray(cl)) { const b2 = new Set(b); patVars(cl[0], b2); go(cl[1], b2); }
      return;
    }
    y.slice(typeof y[0] === 'string' ? 1 : 0).forEach((z) => go(z, b));
  };
  const patVars = (p, b) => { if (typeof p === 'string') { if (!prog.ctors.has(p)) b.add(p); } else if (Array.isArray(p)) p.slice(1).forEach((q) => patVars(q, b)); };
  go(x, bound);
  return acc;
}

/** The induction (induct) would choose for p, and the goal of each case (in source syntax). */
function plan(prog, p) {
  const src = p.src[3];
  const concl = Array.isArray(src) && src[0] === 'implies' ? src[2] : src;
  const isVar = (x) => typeof x === 'string' && p.params.some((q) => q.name === x);
  // the first call in the conclusion of a recursive def whose value arguments are variables
  let found = null;
  const visit = (x) => {
    if (found || !Array.isArray(x)) return;
    const d = prog.defs.get(x[0]);
    if (d?.selfCalls?.length && d.srcBody !== undefined) {
      const vals = d.params.filter((q) => q.type.k !== 'fn' && q.type.k !== 'iface');
      const args = x.slice(1).slice(-vals.length);
      const sv = scrutParam(d);
      const k = vals.findIndex((q) => q.name === sv);
      if ((k >= 0 && isVar(args[k])) || (sv === null && args.every(isVar))) { found = { call: x, d, vals, args }; return; }
    }
    x.slice(1).forEach(visit);
  };
  visit(concl);
  if (!found) return ['plan', p.name, ':no-induction', { str: 'no recursive call on variables; (defproof name) uses auto' }];
  const { call, d, vals, args } = found;
  const sub = (x, m) => (typeof x === 'string' && m.has(x) ? m.get(x) : Array.isArray(x) ? x.map((y) => sub(y, m)) : x);
  // the def's parameters as the call's arguments
  const toProp = new Map(vals.map((q, k) => [q.name, args[k]]));
  // the recursive calls of a body, with the if tests that lead to each
  const recCalls = (x, when, out) => {
    if (!Array.isArray(x)) return out;
    if (x[0] === 'if') { recCalls(x[1], when, out); recCalls(x[2], [...when, x[1]], out); recCalls(x[3], [...when, ['not', x[1]]], out); return out; }
    if (x[0] === d.name) out.push({ call: x, when });
    x.slice(1).forEach((y) => recCalls(y, when, out));
    return out;
  };
  // the property at a recursive call: each of the call's variables replaced by the argument there
  const ihAt = (rc, m) => {
    const ra = rc.call.slice(1).slice(-vals.length).map((y) => sub(y, m));
    const at = new Map();
    args.forEach((a, k) => { if (isVar(a)) at.set(a, ra[k]); });
    const ih = sub(src, at);
    const when = rc.when.map((w) => sub(w, m));
    return when.length ? ['implies', when.length === 1 ? when[0] : ['and', ...when], ih] : ih;
  };
  // the cases: a match on a parameter splits (nested matches too, each as a
  // :where binding of the property's variable); _ in a pattern gets a name, so
  // the goal is a term
  const used = new Set(p.params.map((q) => q.name));
  const name_ = () => { let k = 1; while (used.has(`x${k}`)) k++; used.add(`x${k}`); return `x${k}`; };
  const named = (pat) => (pat === '_' ? name_() : Array.isArray(pat) ? [pat[0], ...pat.slice(1).map(named)] : pat);
  const walkPat = (pat) => { if (typeof pat === 'string') used.add(pat); else if (Array.isArray(pat)) pat.slice(1).forEach(walkPat); };
  const cases = [];
  const split = (x, m, where) => {
    if (Array.isArray(x) && x[0] === 'match' && typeof x[1] === 'string' && m.has(x[1]) && isVar(m.get(x[1]))) {
      const pv = m.get(x[1]);
      for (const [pat0, rhs] of x.slice(2)) {
        const pat = pat0 === '_' ? pat0 : named(pat0);
        walkPat(pat);
        const m2 = new Map(m);
        if (pat !== '_') m2.set(x[1], pat);
        split(rhs, m2, pat === '_' ? where : [...where, [pv, pat]]);
      }
      return;
    }
    const ihs = recCalls(x, [], []).map((rc) => ihAt(rc, m));
    const at = new Map(where);
    const label = where.length ? where[0][1] : '_';
    cases.push(['case', label, ...(where.length > 1 ? [':where', where] : []), ...(ihs.length ? [':ih', ihs] : []), ':goal', sub(src, at)]);
  };
  split(d.srcBody, toProp, []);
  return ['plan', p.name, ['induct', call], ...cases];
}

function patSexp(p) {
  if (p.k === 'wild') return '_';
  if (p.k === 'pvar') return p.name;
  return p.args.length ? [p.name, ...p.args.map(patSexp)] : p.name;
}
