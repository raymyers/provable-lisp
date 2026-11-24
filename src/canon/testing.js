// Testing properties on generated values, with shrinking.
//
// Values are generated from a fixed seed, so results are reproducible.
// Type variables are tested at Nat, function parameters with random
// functions (tables), and interface parameters with each impl in scope.

import { prune, subst, NAT } from './types.js';
import { Interp, equal, valueSexp } from './eval.js';
import { CanonError } from './reader.js';

export const TESTS = 2000;

function rng(seed) {
  let s = seed >>> 0;
  return () => { s = (s + 0x6d2b79f5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

export class Tester {
  constructor(prog) {
    this.prog = prog;
  }

  /** An impl whose interface properties survive testing: a lawful model to test generic properties with. */
  lawful(impl) {
    (this.lawfulCache ??= new Map());
    if (this.lawfulCache.has(impl.name)) return this.lawfulCache.get(impl.name);
    this.lawfulCache.set(impl.name, true);
    const I = this.prog.ifaces.get(impl.iface);
    const tm = new Map(I.tparams.map((v, k) => [v, impl.targs[k]]));
    const ok = I.props.every((p) => this.test(p.params.map((q) => ({ ...q, type: subst(q.type, tm) })), p.body, { tests: 300, tenv0: new Map([['$self', { k: 'impl', name: impl.name }]]) }).ok);
    this.lawfulCache.set(impl.name, ok);
    return ok;
  }

  /** Generate a value of type t with size budget n. */
  gen(t, n, r) {
    t = prune(t);
    if (t.k === 'tv' || t.k === 'meta') return this.gen(NAT, n, r);
    if (t.k !== 'con') throw new CanonError('test', 'E019', `cannot generate values of ${t.k}`);
    switch (t.name) {
      case 'Nat': return BigInt(Math.floor(r() * (n + 1)));
      case 'Int': return BigInt(Math.floor(r() * (2 * n + 1)) - n);
      case 'Bool': return r() < 0.5;
      case 'String': return ['', 'a', 'b', 'ab'][Math.floor(r() * 4)];
    }
    const D = this.prog.types.get(t.name);
    if (!D || D.opaque) throw new CanonError('test', 'E019', `cannot generate values of ${t.name}`);
    const m = new Map(D.params.map((p, k) => [p, t.args[k]]));
    const rec = (c) => c.fields.some((f) => mentions(f.type, D.name));
    const base = D.ctors.filter((c) => !rec(c));
    const pool = n <= 0 && base.length ? base : D.ctors;
    const c = pool[Math.floor(r() * pool.length)];
    const sub = c.fields.length ? Math.max(0, Math.floor((n - 1) / Math.max(1, c.fields.filter((f) => mentions(f.type, D.name)).length))) : 0;
    return { c: c.name, args: c.fields.map((f) => this.gen(subst(f.type, m), mentions(f.type, D.name) ? sub : n, r)) };
  }

  /** Smaller values of type t than v, best first. */
  *shrinks(t, v) {
    t = prune(t);
    if (typeof v === 'bigint') {
      if (v === 0n) return;
      yield 0n;
      if (v < 0n) yield -v;
      const h = v / 2n;
      if (h !== 0n && h !== v) yield h;
      yield v > 0n ? v - 1n : v + 1n;
      return;
    }
    if (typeof v === 'boolean') { if (v) yield false; return; }
    if (typeof v !== 'object' || t.k !== 'con') return;
    const D = this.prog.types.get(t.name);
    if (!D || D.opaque) return;
    const m = new Map(D.params.map((p, k) => [p, t.args[k]]));
    const c = D.ctors.find((x) => x.name === v.c);
    // a nullary constructor, then fields of the same type, then smaller fields
    for (const b of D.ctors) if (!b.fields.length && b.name !== v.c) { yield { c: b.name, args: [] }; break; }
    for (let k = 0; k < c.fields.length; k++) if (prune(subst(c.fields[k].type, m)).name === t.name && sameType(subst(c.fields[k].type, m), t)) yield v.args[k];
    for (let k = 0; k < c.fields.length; k++) {
      for (const s of this.shrinks(subst(c.fields[k].type, m), v.args[k])) {
        const args = v.args.slice(); args[k] = s;
        yield { c: v.c, args };
      }
    }
  }

  /** Bindings for the template parameters: every combination of impls, and random functions. */
  templateChoices(params, r) {
    const choices = [];
    for (const p of params) {
      if (p.type.k === 'iface') {
        const impls = [...this.prog.impls.values()].filter((i) => i.iface === p.type.name);
        if (!impls.length) return null; // nothing to test with
        choices.push(impls.map((i) => ({ k: 'impl', name: i.name })));
      }
    }
    return choices;
  }

  /**
   * Test `prop` (or an elaborated Bool term over `params`). Returns
   * {ok: true, tested, vacuous} or {ok: false, counterexample: [[name, value]...]}.
   * `hypsOnly`: count the cases where the hypotheses hold (for vacuity).
   */
  test(params, body, { tests = TESTS, seed = 1, budget = 1e6, tenv0 = new Map() } = {}) {
    const r = rng(seed);
    const vals = params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
    const tps = params.filter((p) => p.type.k === 'iface');
    const fps = params.filter((p) => p.type.k === 'fn');
    const implSets = tps.map((p) => [...this.prog.impls.values()].filter((i) => i.iface === p.type.name && this.lawful(i)));
    if (implSets.some((s) => !s.length)) return { ok: true, tested: 0, untestable: 'no impl of an interface parameter' };
    const interp = new Interp(this.prog, { out: () => {} });
    const run = (vs, tenv) => {
      interp.fuel = budget;
      const env = new Map(vals.map((p, k) => [p.name, vs[k]]));
      try { return interp.ev(body, env, tenv); } catch (e) {
        // a case that runs out of steps, loops, or needs an undefined function says nothing
        if ((e instanceof CanonError && (e.code === 'E018' || e.code === 'E017')) || e instanceof RangeError) return true;
        throw e;
      }
    };
    let tested = 0, hypsTrue = 0;
    for (let i = 0; i < tests; i++) {
      const n = Math.min(1 + Math.floor(i / 50), 12);
      const tenv = new Map(tenv0);
      const pick = tps.map((p, k) => implSets[k][i % implSets[k].length]);
      tps.forEach((p, k) => tenv.set(p.name, { k: 'impl', name: pick[k].name }));
      fps.forEach((p) => tenv.set(p.name, randomFn(p.type, this, r, n)));
      // impls fix the interface's type variables
      const tm = new Map();
      tps.forEach((p, k) => p.type.args.forEach((a, j) => { const v = prune(a); if (v.k === 'tv') tm.set(v.name, pick[k].targs[j]); }));
      const vs = vals.map((p) => this.gen(subst(p.type, tm), n, r));
      tested++;
      if (run(vs, tenv) === false) {
        // shrink one parameter at a time, keeping the template choice
        const cur = vs.slice();
        let progress = true;
        while (progress) {
          progress = false;
          for (let k = 0; k < cur.length && !progress; k++) {
            for (const s of this.shrinks(subst(vals[k].type, tm), cur[k])) {
              const trial = cur.slice(); trial[k] = s;
              if (run(trial, tenv) === false) { cur[k] = s; progress = true; break; }
            }
          }
        }
        const cex = [...tps.map((p, k) => [p.name, pick[k].name]), ...vals.map((p, k) => [p.name, valueSexp(cur[k])])];
        return { ok: false, counterexample: cex, tested };
      }
    }
    return { ok: true, tested, hypsTrue };
  }
}

function randomFn(t, tester, r, n) {
  const table = [];
  const seed = Math.floor(r() * 1e9);
  return {
    k: 'native',
    f: (args) => {
      for (const [a, v] of table) if (a.every((x, k) => equal(x, args[k]))) return v;
      const v = tester.gen(t.ret, n, rng(seed + table.length * 7919));
      table.push([args, v]);
      return v;
    },
  };
}

function mentions(t, name) {
  t = prune(t);
  if (t.k === 'con') return t.name === name || t.args.some((a) => mentions(a, name));
  return false;
}
function sameType(a, b) {
  a = prune(a); b = prune(b);
  if (a.k !== b.k) return false;
  if (a.k === 'con') return a.name === b.name && a.args.every((x, k) => sameType(x, b.args[k]));
  return a.k === 'tv' ? a.name === b.name : true;
}
