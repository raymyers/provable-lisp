// canon ask: queries.
import { CanonError, show } from './reader.js';
import { Interp, valueSexp } from './eval.js';
import { Tester } from './testing.js';
import { meta } from './types.js';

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
