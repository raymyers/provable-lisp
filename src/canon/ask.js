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
  // the first call in the conclusion of a recursive def that matches on a variable
  let found = null;
  const visit = (x) => {
    if (found || !Array.isArray(x)) return;
    const d = prog.defs.get(x[0]);
    if (d?.selfCalls?.length) {
      const sv = scrutParam(d);
      const k = d.params.findIndex((q) => q.name === sv);
      if (k >= 0 && typeof x[k + 1] === 'string') { found = { call: x, d, v: x[k + 1] }; return; }
    }
    x.slice(1).forEach(visit);
  };
  visit(concl);
  if (!found) return ['plan', p.name, ':no-induction', { str: 'no recursive call on a variable; (defproof name) uses auto' }];
  const { call, d, v } = found;
  const rep = (x, from, to) => (x === from ? to : Array.isArray(x) ? x.map((y) => rep(y, from, to)) : x);
  const cases = d.body.clauses.map((cl) => {
    const pat = patSexp(cl.pat);
    const recVars = [];
    const go = (q) => { if (q.k === 'pvar' && prune(q.ty).name === prune(d.params.find((x) => x.name === scrutParam(d)).type).name) recVars.push(q.name); if (q.k === 'pctor') q.args.forEach(go); };
    go(cl.pat);
    const ihs = recVars.map((r) => rep(src, v, r));
    return ['case', pat, ...(ihs.length ? [':ih', ihs] : []), ':goal', rep(src, v, pat)];
  });
  return ['plan', p.name, ['induct', call], ...cases];
}

function patSexp(p) {
  if (p.k === 'wild') return '_';
  if (p.k === 'pvar') return p.name;
  return p.args.length ? [p.name, ...p.args.map(patSexp)] : p.name;
}
