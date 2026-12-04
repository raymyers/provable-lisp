// The editor's feedback sweep: every line the editor's checker prints while
// checking a form must reach a mark on the page. Each spec case's files and
// each example of the editor are checked by the wasm build, form by form, as
// apps/web/worker.js steps them; each error and warning a form printed, and
// each gate line, is matched to the editor's items by the rules the marks use
// (apps/web/forms.js: lineTargets for printed lines, ownsItem for gate lines).
// A line that reaches no item is dropped: the page would show no sign of it,
// and a form whose error is dropped would show ✓. A form's error that reaches
// another form's item but none of its own is misplaced.
//
//   node test/feedback-sweep.mjs [FILTER]      (needs apps/web/provable.wasm: apps/web/build.sh)
//
// Exit status 1 on any finding.
import { readFileSync, readdirSync } from 'node:fs';
import { join, basename, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { cpus } from 'node:os';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');

/** The cases of a spec file, as {label, files, main} (the format of test/spec/README.md). */
function specCases(path) {
  const cases = [];
  let cur = null, file = null, header = false;
  for (const line of readFileSync(path, 'utf8').split('\n')) {
    const m = /^;;;; case (\S+)\s*$/.exec(line);
    if (m) { cur = { name: m[1], cmd: null, files: {} }; cases.push(cur); file = null; header = true; continue; }
    if (!cur) continue;
    const f = /^;;; file (\S+)\s*$/.exec(line);
    if (f) { file = f[1]; cur.files[file] = ''; header = false; continue; }
    if (header && line.startsWith(';;')) { const d = /^;;\s?\$\s+(.*)$/.exec(line); if (d && !cur.cmd) cur.cmd = d[1]; continue; }
    header = false;
    if (file === null) { file = 'main.provable'; cur.files[file] = ''; }
    cur.files[file] += line + '\n';
  }
  return cases.map((c) => ({ label: `${basename(path)}:${c.name}`, files: c.files, main: (c.cmd ?? '').split(/\s+/).find((w) => c.files[w]) ?? Object.keys(c.files)[0] }));
}

if (isMainThread) {
  const filter = process.argv[2] ?? '';
  const corpus = [
    ...readdirSync(join(root, 'test/spec')).filter((n) => n.endsWith('.provable')).sort().flatMap((n) => specCases(join(root, 'test/spec', n))),
    ...readdirSync(join(root, 'apps/web/examples')).sort().map((n) => ({ label: `apps/web/examples/${n}`, files: { [n]: readFileSync(join(root, 'apps/web/examples', n), 'utf8') }, main: n })),
  ].filter((c) => c.label.includes(filter));
  const n = Math.max(1, Math.min(cpus().length, corpus.length));
  const shards = Array.from({ length: n }, (_, i) => corpus.filter((_, k) => k % n === i));
  const results = await Promise.all(shards.map((cases) => new Promise((done, fail) => {
    // (the prover recurses deeply: the CLI runs on a 1 GiB stack)
    const w = new Worker(fileURLToPath(import.meta.url), { workerData: { cases }, resourceLimits: { stackSizeMb: 256 } });
    w.on('message', done);
    w.on('error', fail);
  })));
  const findings = results.flat();
  for (const f of findings) console.log(`FAIL ${f.kind}: ${f.label} (form ${f.form ?? '-'}): ${f.text}`);
  console.log(findings.length ? `feedback sweep: ${findings.length} line(s) the editor misses, in ${corpus.length} files` : `feedback sweep: every line reaches a mark (${corpus.length} files)`);
  process.exit(findings.length ? 1 : 0);
} else {
  const { loadProvable } = await import(join(root, 'apps/web/provable-wasm.js'));
  const { fileItems, parseLine, readAll, lineTargets, ownsItem, errorAt, isPythonic, pyForms } = await import(join(root, 'apps/web/forms.js'));
  const module = new WebAssembly.Module(readFileSync(join(root, 'apps/web/provable.wasm')));
  const findings = [];
  for (const c of workerData.cases) {
    const text = c.files[c.main];
    const { items } = fileItems(text);
    const forms = [];
    if (isPythonic(text)) forms.push(...pyForms(text));
    else try { readAll(text, forms); } catch { /* (a reading error: the forms before it) */ }
    const offsetOf = (at) => {
      const ls = text.split('\n');
      return at && !at.file && at.line >= 1 && at.line <= ls.length ? ls.slice(0, at.line - 1).reduce((s, x) => s + x.length + 1, 0) + at.col - 1 : null;
    };
    const first = (t) => t.split('\n')[0] + (/:code (\S+)/.exec(t) && !/:code/.test(t.split('\n')[0]) ? ` :code ${/:code (\S+)/.exec(t)[1]}` : '');
    const note = (form, t, gate) => {
      const l = parseLine(t);
      if (!gate && l.head !== 'error' && l.head !== 'warning') return;
      if (l.head === 'error' && l.name === c.main) return; // (a reading error: marked at its :at)
      const at = errorAt(t);
      if (at?.file && at.file !== c.main) return; // (an error in an imported file: on the import)
      const hit = gate ? items.filter((e) => ownsItem(e, l.name)) : lineTargets(items, l.name, form, offsetOf(at)).map((x) => x.e);
      if (!hit.length) findings.push({ kind: 'dropped', label: c.label, form, text: first(t) });
      else if (!gate && form != null && !hit.some((e) => e.form === form)) findings.push({ kind: 'misplaced', label: c.label, form, text: first(t) });
    };
    try {
      const provable = await loadProvable(module);
      const { units } = provable.update(c.files, c.main);
      // (the forms of the files it imports come first: the file's own form k is unit off + k)
      const off = units - forms.length;
      for (let k = 0, s; (s = provable.step()); k++) {
        if (k < off) continue;
        for (const t of s.printed) note(k - off, t, false);
        for (const t of s.status) note(k - off, t, true);
      }
      for (const t of provable.finish().lines) if (!/^\(gate\b/.test(t)) note(null, t, false);
    } catch (e) {
      findings.push({ kind: 'trap', label: c.label, form: null, text: String(e?.message ?? e).slice(0, 200) });
    }
  }
  parentPort.postMessage(findings);
}
