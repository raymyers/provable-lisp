// canon audit SPEC.canon: how strong is the spec?
//
//   vacuous      a property whose hypotheses never held in testing, or whose
//                interface has no impl (A001)
//   independent  a property that still passes when the code's functions are
//                replaced by random ones (A002)
//   survivor     a small change to the code that still meets the whole spec (A003)
//   uncovered    a def reachable from main that no property mentions (A004)
//   unverified-io  every IO def (A005)
//
// The code is every .canon file in the spec's directory that imports it and
// has no defproof (a file of proofs, such as PROOF.canon, is not code).

import { readdirSync, readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { read, show } from './reader.js';
import { walk } from './elaborate.js';
import { Tester } from './testing.js';
import { Interp, equal, valueSexp } from './eval.js';
import { prune, NAT } from './types.js';

const TESTS = 300;

export async function audit(prog, specFile) {
  const dir = dirname(specFile.path);
  // load the code files that import the spec
  for (const f of readdirSync(dir).filter((n) => n.endsWith('.canon')).sort()) {
    const p = resolve(join(dir, f));
    if (prog.files.has(p)) continue;
    let forms;
    try { forms = read(readFileSync(p, 'utf8'), f); } catch { continue; }
    const imports = forms.filter((x) => Array.isArray(x) && x[0] === 'import').map((x) => resolve(join(dir, x[1]?.str ?? '')));
    if (forms.some((x) => Array.isArray(x) && x[0] === 'defproof')) continue;
    if (imports.includes(specFile.path)) prog.loadFile(p);
  }
  const out = ['audit', specFile.name];
  const props = [...prog.props.values()].filter((p) => p.file === specFile.path);
  const codeDefs = [...prog.defs.values()].filter((d) => d.body && d.file !== specFile.path && !prog.files.get(d.file)?.base && !d.implOf);
  const tester = new Tester(prog);

  // vacuity
  for (const p of props) {
    for (const q of p.params) {
      if (q.type.k === 'iface' && ![...prog.impls.values()].some((i) => i.iface === q.type.name)) out.push(['vacuous', p.name, ':code', 'A001', ':no-witness', q.type.name]);
    }
    if (p.body.k === 'prim' && p.body.op === 'implies' && !p.params.some((q) => q.type.k === 'iface' && ![...prog.impls.values()].some((i) => i.iface === q.type.name))) {
      const hyp = p.body.args[0];
      const r = tester.test(p.params, { k: 'prim', op: 'not', args: [hyp], ty: hyp.ty }, { tests: 1000 });
      if (r.ok && r.tested) out.push(['vacuous', p.name, ':code', 'A001', ':hyps-true', 0n, ':tested', BigInt(r.tested)]);
    }
  }

  // independence: the code's functions replaced by random ones
  const declared = new Set([...prog.defs.values()].filter((d) => d.file === specFile.path && d.declaredFile === undefined && codeDefs.some((c) => c.name === d.name)).map((d) => d.name));
  for (const d of codeDefs) if (d.declaredFile === specFile.path) declared.add(d.name);
  for (const p of props) {
    const mentioned = callsIn(p.body).filter((n) => declared.has(n));
    if (!mentioned.length) continue;
    let allPass = true;
    for (let seed = 1; seed <= 5 && allPass; seed++) {
      const overrides = new Map(mentioned.map((n) => [n, randomDef(prog, tester, n, seed)]));
      const r = withOverrides(prog, overrides, () => tester.test(p.params, p.body, { tests: 200, seed }));
      if (!r.ok) allPass = false;
    }
    if (allPass) out.push(['independent', p.name, ':code', 'A002']);
  }

  // mutation
  const passesAll = () => props.filter((p) => !p.params.some((q) => q.type.k === 'iface' && ![...prog.impls.values()].some((i) => i.iface === q.type.name)))
    .every((p) => tester.test(p.params, p.body, { tests: TESTS }).ok);
  if (props.length && passesAll()) {
    for (const d of codeDefs) {
      if (d.io) continue;
      for (const m of mutants(prog, d)) {
        const passing = withOverrides(prog, new Map([[d.name, { ...d, body: m.body }]]), () => passesAll());
        if (!passing) continue;
        const differs = withOverrides(prog, new Map(), () => findDifference(prog, tester, d, m.body, inDomain(prog, props, d)));
        if (!differs) continue; // an equivalent mutant
        out.push(['survivor', d.name, ':code', 'A003', ':mutant', m.desc, ':differs-on', differs, ':passes', props.map((p) => p.name)]);
        break; // one survivor per def is enough to report
      }
    }
  }

  // coverage: defs reachable from main that no property mentions, directly or through a def
  const main = prog.defs.get('main');
  if (main) {
    const reach = closure(prog, ['main']);
    const covered = closure(prog, [...prog.props.values()].flatMap((p) => callsIn(p.body)));
    for (const n of reach) {
      const d = prog.defs.get(n);
      if (!d || d.io || covered.has(n) || prog.files.get(d.file)?.base) continue;
      out.push(['uncovered', n, ':code', 'A004']);
    }
  }

  // IO
  for (const d of prog.defs.values()) if (d.io && !prog.files.get(d.file)?.base) out.push(['unverified-io', d.name, ':code', 'A005']);
  return out;
}

function callsIn(e) {
  const s = new Set();
  walk(e, (n) => {
    if (n.k === 'call') { s.add(n.name); n.targs.forEach((t) => { if (t.k === 'def') s.add(t.name); }); }
  });
  return [...s];
}

function closure(prog, names) {
  const seen = new Set();
  const go = (n) => {
    if (seen.has(n)) return;
    seen.add(n);
    const d = prog.defs.get(n);
    if (d?.body) for (const m of callsIn(d.body)) go(m);
  };
  names.forEach(go);
  return seen;
}

/** Temporarily replace defs (by name) while running f. */
function withOverrides(prog, overrides, f) {
  const saved = new Map();
  for (const [n, d] of overrides) { saved.set(n, prog.defs.get(n)); prog.defs.set(n, d); }
  try { return f(); } finally { for (const [n, d] of saved) prog.defs.set(n, d); }
}

/** A def with the same signature whose body is a random table. */
function randomDef(prog, tester, name, seed) {
  const d = prog.defs.get(name);
  const table = [];
  let s = seed * 7919;
  const r = () => { s = (s * 1103515245 + 12345) % 2147483648; return s / 2147483648; };
  const native = (args) => {
    for (const [a, v] of table) if (a.length === args.length && a.every((x, k) => equal(x, args[k]))) return v;
    const v = tester.gen(d.ret, 3, r);
    table.push([args, v]);
    return v;
  };
  return { ...d, body: { k: 'native', f: native, ty: d.ret } };
}

/** An input on which the mutant and the original differ: [[param value]...] with both results. */
function findDifference(prog, tester, d, body, domain = () => true) {
  const vals = d.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
  const tps = d.params.filter((p) => p.type.k === 'iface' || p.type.k === 'fn');
  const tenv = new Map();
  for (const p of tps) {
    if (p.type.k !== 'iface') return null;
    const impl = [...prog.impls.values()].find((i) => i.iface === p.type.name);
    if (!impl) return null;
    tenv.set(p.name, { k: 'impl', name: impl.name, targs: impl.targs });
  }
  const tm = new Map();
  for (const p of tps) prune(p.type).args.forEach((a, j) => { const v = prune(a); if (v.k === 'tv') tm.set(v.name, [...prog.impls.values()].find((i) => i.iface === p.type.name).targs[j]); });
  let seed = 7;
  const rr = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
  const interp = new Interp(prog, { out: () => {} });
  // smallest inputs first, so the difference shown is small
  for (let i = 0; i < 400; i++) {
    const n = Math.min(Math.floor(i / 40), 6);
    const vs = vals.map((p) => tester.gen(substT(p.type, tm), n, rr));
    const env = new Map(vals.map((p, k) => [p.name, vs[k]]));
    let a, b;
    try {
      interp.fuel = 1e5; a = interp.ev(prog.defs.get(d.name).body, env, tenv);
      interp.fuel = 1e5; b = interp.ev(body, env, tenv);
    } catch { continue; }
    if (!equal(a, b) && domain(env, interp, tenv)) {
      return [...vals.map((p, k) => [p.name, valueSexp(vs[k])]), ':original', valueSexp(a), ':mutant', valueSexp(b)];
    }
  }
  return null;
}

import { subst as substT } from './types.js';

/**
 * The inputs of d that some property is about: a property calling d on its own
 * parameters, (member x t), is about the inputs where its hypothesis holds.
 * A difference elsewhere, such as on a tree that is not a search tree, is
 * behaviour the spec leaves open, so a mutant differing only there is no
 * survivor. Inputs are in the domain when no property says which they are.
 */
function inDomain(prog, props, d) {
  const vals = d.params.filter((p) => p.type.k !== 'fn' && p.type.k !== 'iface');
  const views = [];
  for (const p of props) {
    const hyp = p.body.k === 'prim' && p.body.op === 'implies' ? p.body.args[0] : null;
    const pvals = new Set(p.params.map((q) => q.name));
    walk(p.body, (n) => {
      if (n.k !== 'call' || n.name !== d.name) return;
      const args = n.args.slice(-vals.length);
      if (!args.every((a) => a.k === 'var' && pvals.has(a.name))) { views.push(null); return; }
      if (!hyp) { views.push(null); return; }
      const free = new Set();
      walk(hyp, (h) => { if (h.k === 'var') free.add(h.name); });
      const named = new Set(args.map((a) => a.name));
      if ([...free].some((v) => pvals.has(v) && !named.has(v))) { views.push(null); return; }
      views.push({ hyp, args: args.map((a) => a.name) });
    });
  }
  if (!views.length || views.includes(null)) return () => true;
  return (env, interp, tenv) => views.some((v) => {
    const e2 = new Map(v.args.map((name, k) => [name, env.get(vals[k].name)]));
    try { interp.fuel = 1e5; return interp.ev(v.hyp, e2, tenv) === true; } catch { return true; }
  });
}

/** Small changes to a def's body, each with a description. */
function mutants(prog, d) {
  const out = [];
  const paths = [];
  // collect every node with a way to replace it
  const visit = (e, set, ctxPat) => {
    if (!e || typeof e !== 'object') return;
    paths.push({ e, set, ctxPat });
    switch (e.k) {
      case 'ctor': case 'prim': case 'tcall': case 'icall': case 'call':
        e.args.forEach((y, k) => visit(y, (v) => { const n = { ...e, args: e.args.slice() }; n.args[k] = v; return set(n); }, ctxPat));
        break;
      case 'if':
        visit(e.c, (v) => set({ ...e, c: v }), ctxPat);
        visit(e.a, (v) => set({ ...e, a: v }), 'then');
        visit(e.b, (v) => set({ ...e, b: v }), 'else');
        break;
      case 'let':
        visit(e.value, (v) => set({ ...e, value: v }), ctxPat);
        visit(e.body, (v) => set({ ...e, body: v }), ctxPat);
        break;
      case 'match':
        e.clauses.forEach((cl, k) => visit(cl.body, (v) => { const n = { ...e, clauses: e.clauses.slice() }; n.clauses[k] = { ...cl, body: v }; return set(n); }, patSexp(cl.pat)));
        break;
    }
  };
  visit(d.body, (v) => v, null);
  for (const { e, set, ctxPat } of paths) {
    const t = prune(e.ty);
    // a branch returning a different value
    if (ctxPat !== null && (e === branchBody(d.body, ctxPat) || true)) {
      const simple = simpleValue(prog, t);
      if (simple && show(simple.sexp) !== show(exprSexp(e)) && isBranch(d.body, e))
        out.push({ desc: ['replace-branch', ctxPat, simple.sexp], body: set(simple.core) });
    }
    // a flipped comparison
    const flips = { '<': '<=', '<=': '<', '>': '>=', '>=': '>' };
    if (e.k === 'prim' && flips[e.op]) out.push({ desc: ['flip', e.op, flips[e.op]], body: set({ ...e, op: flips[e.op] }) });
    if (e.k === 'icall' || e.k === 'tcall') {
      if (e.args.length === 2) out.push({ desc: ['swap-arguments', `${e.param}${e.k === 'icall' ? '.' + e.method : ''}`], body: set({ ...e, args: [e.args[1], e.args[0]] }) });
    }
    // off by one
    if (e.k === 'num') out.push({ desc: ['off-by-one', e.value, e.value + 1n], body: set({ ...e, value: e.value + 1n }) });
    // a dropped recursive call: the call replaced by one of its arguments of the same type
    if (e.k === 'call' && e.name === d.name) {
      for (const a of e.args) if (show(String(prune(a.ty).name)) === show(String(t.name)) && JSON.stringify(prune(a.ty)) === JSON.stringify(t)) { out.push({ desc: ['drop-call', d.name], body: set(a) }); break; }
    }
  }
  return out;
}

function isBranch(body, e) {
  // e is the body of a match case or an if branch
  let found = false;
  walk(body, (n) => {
    if (n.k === 'match' && n.clauses.some((c) => c.body === e)) found = true;
    if (n.k === 'if' && (n.a === e || n.b === e)) found = true;
  });
  return found;
}
function branchBody() { return null; }

function simpleValue(prog, t) {
  if (t.k !== 'con') return null;
  if (t.name === 'Nat' || t.name === 'Int') return { sexp: 0n, core: { k: 'num', value: 0n, ty: t } };
  if (t.name === 'Bool') return { sexp: 'false', core: { k: 'bool', value: false, ty: t } };
  const D = prog.types.get(t.name);
  const c = D?.ctors.find((x) => !x.fields.length);
  if (!c) return null;
  return { sexp: c.name, core: { k: 'ctor', name: c.name, args: [], ty: t } };
}

function exprSexp(e) {
  if (e.k === 'ctor' && !e.args.length) return e.name;
  if (e.k === 'num') return e.value;
  if (e.k === 'bool') return e.value ? 'true' : 'false';
  return `#${e.k}`;
}

function patSexp(p) {
  if (p.k === 'wild') return '_';
  if (p.k === 'pvar') return p.name;
  return p.args.length ? [p.name, ...p.args.map(patSexp)] : p.name;
}
