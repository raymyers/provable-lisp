// The editor's Web Worker. It keeps one canon instance (wasm) across edits:
// an edit sends the new text, canon keeps every top-level form above the
// first changed one and checks the rest one form at a time, and mm0-c (its
// own wasm build) checks the whole proof at the end. A newer edit takes
// effect at the next form boundary. A query runs in a worker of its own.
//
// In:  {type: 'edit', seq, module, files, main}   (module: a WebAssembly.Module)
//      {type: 'ask', module, files, main, query}
//      {type: 'session'}                           (the last check's proof)
//      {type: 'detail', name}                      (an item's steps and MM0, of the forms checked so far)
// Out: {type: 'resume', seq, kept, units}          (forms kept, of all)
//      {type: 'step', seq, unit, printed, status}  (one form: what it printed, its gate lines)
//      {type: 'proved', seq, proven, lines, size, ms}  (lines: the gate's, or a load error)
//      {type: 'verdict', seq, ok, output, ms}      (mm0-c is done)
//      {type: 'answered', ok}, {type: 'line', text}  (a query)
//      {type: 'session', mm0, mmb}
//      {type: 'detail', name, steps, mm0}          (each text, or null: not proved, or not checked yet)
//      {type: 'error', seq, message}

import { loadCanon } from './canon-wasm.js';
import { checkMMB } from './check.js';

let canon = null, last = null, pending = null, running = false;
const tick = () => new Promise((r) => setTimeout(r));

async function run() {
  running = true;
  while (pending) {
    const m = pending;
    pending = null;
    try {
      canon ??= await loadCanon(m.module);
      const t0 = performance.now();
      const { kept, units } = canon.update(m.files, m.main);
      postMessage({ type: 'resume', seq: m.seq, kept, units });
      let unit = kept, stale = false;
      for (;;) {
        await tick(); // (a newer edit, if one came, is in `pending` now)
        if (pending) { stale = true; break; }
        const s = canon.step();
        if (!s) break;
        postMessage({ type: 'step', seq: m.seq, unit: unit++, printed: s.printed, status: s.status });
      }
      if (stale) continue;
      const r = canon.finish();
      last = r;
      postMessage({ type: 'proved', seq: m.seq, proven: r.proven, lines: r.lines, size: r.mmb.length, ms: performance.now() - t0 });
      if (!r.mmb.length) continue;
      const t1 = performance.now();
      const v = await checkMMB(r.mmb, r.mm0);
      postMessage({ type: 'verdict', seq: m.seq, ok: v.ok, output: v.output, ms: performance.now() - t1 });
    } catch (err) {
      // (a trap leaves the instance unusable: the next edit starts a new one)
      canon = null;
      postMessage({ type: 'error', seq: m.seq, message: String(err?.stack ?? err) });
    }
  }
  running = false;
}

onmessage = async (e) => {
  const m = e.data;
  try {
    if (m.type === 'edit') {
      pending = m;
      if (!running) run();
    } else if (m.type === 'ask') {
      const c = await loadCanon(m.module);
      const ok = c.ask(m.files, m.main, m.query, (text) => postMessage({ type: 'line', text }));
      postMessage({ type: 'answered', ok });
    } else if (m.type === 'detail') {
      // (between two steps of a check: the forms kept and checked so far)
      postMessage({ type: 'detail', name: m.name, steps: canon?.steps(m.name) ?? null, mm0: canon?.mm0(m.name) ?? null });
    } else if (m.type === 'session') {
      postMessage({ type: 'session', mm0: last?.mm0 ?? '', mmb: last?.mmb ?? null });
    }
  } catch (err) {
    postMessage({ type: 'error', message: String(err?.stack ?? err) });
  }
};
