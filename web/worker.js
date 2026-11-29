// A Web Worker for one check: canon (wasm) proves the file, then mm0-c (its
// own wasm build) checks the proof. The page starts a fresh worker for each
// check and terminates the old one, which is how an edit cancels a check.
//
// In:  {type: 'check', module, files, main}   (module: a WebAssembly.Module)
//      {type: 'ask', module, files, main, query}
//      {type: 'session'}                       (the last check's proof)
// Out: {type: 'line', text}                    (each line canon check prints)
//      {type: 'proved', proven, size, ms}      (the prover is done)
//      {type: 'verdict', ok, output, ms}       (mm0-c is done)
//      {type: 'answered', ok}
//      {type: 'session', mm0, mmb}
//      {type: 'error', message}

import { loadCanon } from './canon-wasm.js';
import { checkMMB } from './check.js';

let last = null;

onmessage = async (e) => {
  const m = e.data;
  try {
    if (m.type === 'check') {
      const canon = await loadCanon(m.module);
      const t0 = performance.now();
      const r = canon.check(m.files, m.main, (text) => postMessage({ type: 'line', text }));
      last = r;
      postMessage({ type: 'proved', proven: r.proven, size: r.mmb.length, ms: performance.now() - t0 });
      if (!r.mmb.length) return;
      const t1 = performance.now();
      const v = await checkMMB(r.mmb, r.mm0);
      postMessage({ type: 'verdict', ok: v.ok, output: v.output, ms: performance.now() - t1 });
    } else if (m.type === 'ask') {
      const canon = await loadCanon(m.module);
      const ok = canon.ask(m.files, m.main, m.query, (text) => postMessage({ type: 'line', text }));
      postMessage({ type: 'answered', ok });
    } else if (m.type === 'session') {
      postMessage({ type: 'session', mm0: last?.mm0 ?? '', mmb: last?.mmb ?? null });
    }
  } catch (err) {
    postMessage({ type: 'error', message: String(err?.stack ?? err) });
  }
};
