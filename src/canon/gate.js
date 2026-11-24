// canon check: test every item, check every proof, print the gate.

import { Tester } from './testing.js';
import { Prover } from './prover.js';
import { CanonError } from './reader.js';

/** The files `file` imports, transitively, and itself (not Base). */
export function closure(prog, file) {
  const seen = new Set();
  const go = (p) => {
    if (seen.has(p)) return;
    seen.add(p);
    for (const q of prog.files.get(p).imports) go(q);
  };
  go(file.path);
  return seen;
}

export async function gate(prog, file, { verdict = false, cert = null, print }) {
  const files = closure(prog, file);
  const items = prog.items.filter((it) => files.has(it.file) && (it.kind === 'prop' || it.kind === 'measure' || it.kind === 'impl'));
  const tester = new Tester(prog);
  const prover = new Prover(prog, file);
  const lines = [];
  const status = new Map();
  for (const it of items) {
    let line;
    try {
      line = await checkItem(prog, it, tester, prover, status);
    } catch (e) {
      if (!(e instanceof CanonError)) throw e;
      print(['error', e.name_, ':code', e.code, { str: e.message }, ...e.extra]);
      line = ['open', it.name, ':code', e.code];
    }
    for (const r of prover.takeReports()) print(r);
    status.set(it.name, line[0]);
    prover.propStatus.set(it.name, line[0]);
    // structural termination is not listed unless it fails
    if (it.kind === 'measure' && line[0] === 'proven' && !prog.defs.get(it.def).measure) continue;
    lines.push(line);
  }
  // a proof of nothing: its name is a typo, or the property was renamed
  const names = new Set(prog.items.map((it) => it.name));
  for (const pf of prog.proofs.values()) {
    if (!files.has(pf.file) || names.has(pf.name)) continue;
    print(['error', pf.name, ':code', 'E023', { str: `${pf.name} is not a property, a measure obligation or an impl obligation` }]);
    lines.push(['open', pf.name, ':code', 'E023']);
  }
  for (const w of prover.warnings) print(w);
  const proven = lines.every((l) => l[0] === 'proven');
  print(['gate', file.name, ...lines, proven ? 'SPEC-PROVEN' : 'SPEC-OPEN']);
  if (verdict) {
    const v = await prover.verdict(cert);
    print(['verdict', file.name, ...v.lines, proven && v.ok ? 'SPEC-PROVEN' : 'SPEC-OPEN']);
  }
  return { proven };
}

async function checkItem(prog, it, tester, prover, status) {
  if (it.kind === 'prop') {
    const p = prog.props.get(it.name);
    const t = tester.test(p.params, p.body);
    if (!t.ok) return ['false', it.name, ':counterexample', t.counterexample.map(([n, v]) => [n, v])];
    const pf = prog.proofs.get(it.name);
    if (!pf) return ['open', it.name, ':code', 'E031'];
    const r = await prover.proveProp(p, pf);
    return withRisk(prog, p, r, prover);
  }
  if (it.kind === 'impl') {
    const impl = prog.impls.get(it.impl);
    const p = prover.implObligation(impl, it.prop);
    const t = tester.test(p.params, p.body, { tenv0: new Map([['$self', { k: 'impl', name: impl.name }]]) });
    if (!t.ok) return ['false', it.name, ':counterexample', t.counterexample];
    const pf = prog.proofs.get(it.name);
    return statusLine(it.name, await prover.proveProp(p, pf ?? null));
  }
  if (it.kind === 'measure') return statusLine(it.name, await prover.proveMeasure(it));
  throw new Error(`unknown item ${it.kind}`);
}

function statusLine(name, r) {
  if (r.status === 'proven') return ['proven', name, ...(r.uses?.length ? [':uses', r.uses] : [])];
  if (r.status === 'blocked') return ['blocked', name, ':waits-on', r.waitsOn];
  return ['open', name, ':code', r.code ?? 'E021'];
}

/** A generic property over an interface with no proven impl is vacuous-risk. */
function withRisk(prog, p, r, prover) {
  const line = statusLine(p.name, r);
  if (line[0] !== 'proven') return line;
  for (const q of p.params) {
    if (q.type.k !== 'iface') continue;
    if (!prover.hasWitness(q.type.name)) return ['vacuous-risk', p.name, ':interface', q.type.name];
  }
  return line;
}
