// The editor's Web Worker. It keeps one provable instance (wasm) across edits:
// an edit sends the new text, provable keeps every top-level form above the
// first changed one and checks the rest one form at a time, and mm0-c (its
// own wasm build) checks the whole proof at the end. A newer edit takes
// effect at the next form boundary. A query runs in a worker of its own.
//
// In:  {type: 'edit', seq, module, files, main, verdict?}   (module: a WebAssembly.Module;
//                                                  verdict: false skips mm0-c)
//      {type: 'ask', module, files, main, query}
//      {type: 'session'}                           (the last check's proof)
//      {type: 'detail', name}                      (an item's steps and MM0, of the forms checked so far)
//      {type: 'verify', seq, module, files, main, name, steps}  (check a failed theorem's suggestions)
//      {type: 'cancel'}                            (stop the verification at its next step)
//      {type: 'library', module}                   (Base's source and the error codes)
// Out: {type: 'resume', seq, kept, units, outputs} (forms kept, of all; outputs: the kept forms' {printed, status})
//      {type: 'step', seq, unit, printed, status}  (one form: what it printed, its gate lines)
//      {type: 'proved', seq, proven, lines, size, ms}  (lines: the gate's, or a load error)
//      {type: 'verdict', seq, ok, output, ms}      (mm0-c is done)
//      {type: 'answered', ok}, {type: 'line', text}  (a query)
//      {type: 'session', mm0, mmb}
//      {type: 'detail', name, steps, mm0}          (each text, or null: not proved, or not checked yet)
//      {type: 'library', base, codes}
//      {type: 'error', seq, message}
//      {type: 'seeking', seq, name}                (checking the forms up to the theorem)
//      {type: 'trials', seq, name, n}              (how many suggestions it tries)
//      {type: 'trial', seq, name, k, n, item}      (one tried: the suggestion with :checked)
//      {type: 'verified', seq, name, lines}        (its checkpoints with what was checked)
//
// The suggestions are checked in a worker of their own (the editor makes a
// second one), with its own provable instance in the full suggestion mode: it
// checks the forms up to the theorem (keeping them between requests, as
// the check does), then runs one trial at a time, each put back after it
// (suggest.rs). It never changes the main worker's checker, and a newer
// request or a cancel takes effect at its next step.

import { loadProvable } from './provable-wasm.js';
import { checkMMB } from './check.js';
import { moveAt } from './forms.js';

let provable = null, asker = null, last = null, pending = null, running = false;
// The main file's text when each form was checked: a kept form's output
// is what it printed then, and its :at is moved to the text now (the form
// reads the same, but comments and layout above it or in it may differ).
let checkedIn = [];
const tick = () => new Promise((r) => setTimeout(r));

async function run() {
  running = true;
  while (pending) {
    const m = pending;
    pending = null;
    let unit = null; // (the form being checked, for an error)
    try {
      provable ??= await loadProvable(m.module);
      const t0 = performance.now();
      const { kept, units } = provable.update(m.files, m.main);
      // (the kept forms' outputs, from the checker: the page rebuilds their
      // results from these, whatever it showed in between)
      const text = m.files[m.main];
      checkedIn = checkedIn.slice(0, kept);
      const outputs = [];
      for (let k = 0; k < kept; k++) {
        const o = provable.keptOutput(k);
        const was = checkedIn[k];
        outputs.push(o && was != null && was !== text ? { printed: o.printed.map((l) => moveAt(l, was, text)), status: o.status } : o);
      }
      postMessage({ type: 'resume', seq: m.seq, kept, units, outputs });
      let stale = false;
      unit = kept;
      for (;;) {
        await tick(); // (a newer edit, if one came, is in `pending` now)
        if (pending) { stale = true; break; }
        const s = provable.step();
        if (!s) break;
        checkedIn[unit] = text;
        postMessage({ type: 'step', seq: m.seq, unit: unit++, printed: s.printed, status: s.status });
      }
      if (stale) continue;
      const r = provable.finish();
      last = r;
      postMessage({ type: 'proved', seq: m.seq, proven: r.proven, lines: r.lines, size: r.mmb.length, ms: performance.now() - t0 });
      if (!r.mmb.length || m.verdict === false) continue;
      const t1 = performance.now();
      const v = await checkMMB(r.mmb, r.mm0);
      postMessage({ type: 'verdict', seq: m.seq, ok: v.ok, output: v.output, ms: performance.now() - t1 });
    } catch (err) {
      // (a trap leaves the instance unusable: the next edit starts a new one)
      provable = null;
      postMessage({ type: 'error', seq: m.seq, unit, message: String(err?.stack ?? err) });
    }
  }
  running = false;
}

let vpending = null, vrunning = false, cancelled = false;
async function verify() {
  vrunning = true;
  while (vpending) {
    const m = vpending;
    vpending = null;
    cancelled = false;
    const stop = () => cancelled || vpending;
    try {
      if (!provable) { provable = await loadProvable(m.module); provable.setFull(true); }
      provable.update(m.files, m.main);
      postMessage({ type: 'seeking', seq: m.seq, name: m.name });
      let where;
      for (;;) {
        await tick();
        if (stop()) break;
        where = provable.seek(m.name);
        if (where !== 'stepped') break;
      }
      if (stop()) continue;
      const n = where === 'there' ? provable.verifyBegin(m.name, m.steps ?? 0) : null;
      postMessage({ type: 'trials', seq: m.seq, name: m.name, n: n ?? 0 });
      if (n == null) { postMessage({ type: 'verified', seq: m.seq, name: m.name, lines: [] }); continue; }
      for (let k = 0; ; k++) {
        await tick();
        if (stop()) break;
        const item = provable.verifyNext();
        if (item == null) break;
        postMessage({ type: 'trial', seq: m.seq, name: m.name, k: k + 1, n, item });
      }
      if (stop()) continue;
      postMessage({ type: 'verified', seq: m.seq, name: m.name, lines: provable.verifyEnd() });
    } catch (err) {
      provable = null;
      postMessage({ type: 'error', seq: m.seq, message: String(err?.stack ?? err) });
    }
  }
  vrunning = false;
}

onmessage = async (e) => {
  const m = e.data;
  try {
    if (m.type === 'verify') {
      vpending = m;
      if (!vrunning) verify();
    } else if (m.type === 'cancel') {
      cancelled = true;
    } else if (m.type === 'edit') {
      pending = m;
      if (!running) run();
    } else if (m.type === 'ask') {
      // (a query worker keeps its instance between queries; a trap starts a new one)
      asker ??= await loadProvable(m.module);
      const t0 = performance.now();
      let ok;
      try { ok = asker.ask(m.files, m.main, m.query, (text) => postMessage({ type: 'line', id: m.id, text })); }
      catch (err) { asker = null; throw err; }
      postMessage({ type: 'answered', id: m.id, ok, ms: performance.now() - t0 });
    } else if (m.type === 'convert') {
      // (a converting worker keeps its instance, as a query worker does)
      asker ??= await loadProvable(m.module);
      let r;
      try { r = asker.convert(m.text, m.to); } catch (err) { asker = null; throw err; }
      postMessage({ type: 'converted', id: m.id, ...r });
    } else if (m.type === 'library') {
      const c = await loadProvable(m.module);
      postMessage({ type: 'library', base: c.base(), codes: c.codes() });
    } else if (m.type === 'detail') {
      // (between two steps of a check: the forms kept and checked so far)
      postMessage({ type: 'detail', name: m.name, steps: provable?.steps(m.name) ?? null, mm0: provable?.mm0(m.name) ?? null });
    } else if (m.type === 'session') {
      postMessage({ type: 'session', mm0: last?.mm0 ?? '', mmb: last?.mmb ?? null });
    }
  } catch (err) {
    postMessage({ type: 'error', message: String(err?.stack ?? err) });
  }
};
