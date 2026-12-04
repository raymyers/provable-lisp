// The incremental check (src/provable/src/gate.rs, Checker) against fresh checks, in
// the wasm build. For each file: check it, then make edits at its start,
// middle and end (change a theorem, delete one, insert one, change only a
// comment) and check that the resumed run prints what a fresh check of the
// edited file prints and that mm0-c gives the same verdict. A comment-only
// edit must check nothing again, and a kept form's error must point where
// a fresh check's does (its :at moved, as apps/web/worker.js moves it).
//
//   node apps/web/incremental-test.mjs            the examples, store types, compiler pass 01, IsaPlanner cum
//   node apps/web/incremental-test.mjs --quick    three small examples (the gate runs this)
//   node apps/web/incremental-test.mjs --measure  only measure: a re-check after an edit to compiler-01's
//                                            last theorem against a full check, and memory over many edits
import { readFile, readdir } from 'node:fs/promises';
import { loadProvable } from './provable-wasm.js';
import { checkMMB } from './check.js';
import { readAll, moveAt } from './forms.js';

const ROOT = new URL('../../', import.meta.url);
const args = process.argv.slice(2);
const quick = args.includes('--quick');
const measure = args.includes('--measure');
const wasm = await readFile(new URL('apps/web/provable.wasm', ROOT));
// (the gate's run: the examples that check in well under a second)
const QUICK = ['broken.provable', 'rev.provable', 'rle.provable'];
// (errors found while proving, with an :at, in forms that are kept)
const ERRORS = `(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defthm app-nil ((xs (List A))) (= (app xs nil) xs))

(defthm bad-use ((xs (List A)))
  (= (app xs nil) xs)
  :hints (("Goal" :use ((nope xs)))))

(defthm bad-induct ((xs (List A)))
  (= (app xs nil) xs)
  :hints (("Goal" :induct (cons xs xs))))

(defthm app-assoc ((xs (List A)) (ys (List A)) (zs (List A)))
  (= (app (app xs ys) zs) (app xs (app ys zs))))
`;
const read = (p) => readFile(new URL(p, ROOT), 'utf8');

// The files: {label, files: {name: text}, main}
async function cases() {
  const out = [];
  const ex = (await readdir(new URL('apps/web/examples/', ROOT))).filter((f) => f.endsWith('.provable')).sort();
  for (const f of quick ? QUICK : ex) {
    out.push({ label: f, files: { 'main.provable': await read(`apps/web/examples/${f}`) }, main: 'main.provable' });
  }
  out.push({ label: 'proof-time errors', files: { 'main.provable': ERRORS }, main: 'main.provable' });
  if (quick) return out;
  out.push({ label: 'store/types', files: { 'main.provable': await read('test/bench/store/types.provable') }, main: 'main.provable' });
  out.push({ label: 'compiler-01', files: { 'main.provable': await read('test/bench/compiler/01-remove-one-armed-if.provable') }, main: 'main.provable' });
  // (as test/bench/defthm.sh cum builds it)
  let props = '(import "defs.provable")\n' + await read('test/bench/isaplanner/props.provable');
  for (const n of ['p04', 'p52', 'p53']) {
    props = props.replace(new RegExp(`(\\(defthm ${n} [\\s\\S]*?)\\)(\\s*)(?=\\n\\(defthm |$(?![\\s\\S]))`), '$1\n  :rule-classes nil)$2');
  }
  out.push({ label: 'isaplanner-cum', files: { 'all.provable': props, 'defs.provable': await read('test/bench/isaplanner/defs.provable') }, main: 'all.provable' });
  return out;
}

// A fresh check (provable_check in a new instance): its lines and mm0-c's verdict.
async function fresh(c) {
  const provable = await loadProvable(wasm);
  const lines = [];
  const t0 = performance.now();
  const r = provable.check(c.files, c.main, (l) => lines.push(l));
  const ms = performance.now() - t0;
  const v = r.mmb.length ? (await checkMMB(r.mmb, r.mm0)).ok : null;
  return { lines, verdict: v, ms };
}

// The incremental checker: one instance across edits, as the editor's worker.
function checker(provable) {
  let outs = [], texts = [];
  return async (c) => {
    const t0 = performance.now();
    const { kept, units } = provable.update(c.files, c.main);
    const text = c.files[c.main];
    // (a kept form's output as the worker gives it: its :at moved to the text now)
    outs = outs.slice(0, kept).map((o, k) => ({ ...o, printed: o.printed.map((l) => moveAt(l, texts[k], text)) }));
    texts = texts.slice(0, kept).map(() => text);
    let steps = 0;
    for (let s; (s = provable.step()); steps++) { outs.push(s); texts.push(text); }
    const f = provable.finish();
    const ms = performance.now() - t0;
    const lines = [...outs.flatMap((s) => s.printed), ...f.lines];
    const v = f.mmb.length ? (await checkMMB(f.mmb, f.mm0)).ok : null;
    return { lines, verdict: v, kept, units, steps, ms };
  };
}

// The top-level forms of the main file, and edits of them.
function edits(text) {
  const forms = readAll(text);
  const thms = forms.filter((f) => f.kind === 'list' && f.items[0]?.text === 'defthm' && f.items.length >= 4);
  if (!thms.length) return [];
  const at = { start: thms[0], middle: thms[Math.floor(thms.length / 2)], end: thms[thms.length - 1] };
  const out = [];
  for (const [where, f] of Object.entries(at)) {
    const body = f.items[3];
    out.push({ name: `${where}: change a theorem`, text: text.slice(0, body.start) + `(and ${text.slice(body.start, body.end)} true)` + text.slice(body.end) });
    out.push({ name: `${where}: delete a theorem`, text: text.slice(0, f.start) + text.slice(f.end) });
    out.push({ name: `${where}: insert a theorem`, text: text.slice(0, f.start) + `(defthm inc-test-${where} ((x Nat)) (= (+ x 0) x))\n\n` + text.slice(f.start) });
    // (a comment and a line break inside the form, and one before it)
    const sp = f.items[1].end;
    out.push({ name: `${where}: edit a comment`, comment: true, text: text.slice(0, f.start) + ';; an edited comment\n' + text.slice(f.start, sp) + '  ; here too\n   ' + text.slice(sp) });
  }
  return out;
}

let failed = 0;
const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
function report(label, name, inc, fr) {
  const ok = same(inc.lines, fr.lines) && inc.verdict === fr.verdict;
  if (!ok) {
    failed++;
    console.log(`FAIL ${label}: ${name}`);
    const i = inc.lines.findIndex((x, k) => x !== fr.lines[k]);
    console.log(`  first difference at line ${i}:\n  resumed: ${inc.lines[i]}\n  fresh:   ${fr.lines[i]}`);
    if (inc.verdict !== fr.verdict) console.log(`  verdict: resumed ${inc.verdict}, fresh ${fr.verdict}`);
  }
  const t = `${(inc.ms / 1000).toFixed(2)} s (fresh ${(fr.ms / 1000).toFixed(2)} s)`;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${label}: ${name}: kept ${inc.kept} of ${inc.units} forms, checked ${inc.steps}, ${t}`);
}

for (const c of measure ? [] : await cases()) {
  const provable = await loadProvable(wasm);
  const run = checker(provable);
  const base = await fresh(c);
  report(c.label, 'first check', await run(c), base);
  for (const e of edits(c.files[c.main])) {
    const c2 = { ...c, files: { ...c.files, [c.main]: e.text } };
    // (a comment edit of the file as it was: back to it first, which keeps what it can)
    if (e.comment) report(c.label, 'back to the file', await run(c), base);
    const inc = await run(c2);
    report(c.label, e.name, inc, await fresh(c2));
    if (e.comment && (inc.steps !== 0 || inc.kept !== inc.units)) {
      failed++;
      console.log(`FAIL ${c.label}: ${e.name}: a comment-only edit checked ${inc.steps} forms again`);
    }
  }
}

if (measure) {
  // compiler-01: the last theorem edited, against a full check; then memory over many edits
  const text = await read('test/bench/compiler/01-remove-one-armed-if.provable');
  const c = { files: { 'main.provable': text }, main: 'main.provable' };
  const provable = await loadProvable(wasm);
  const run = checker(provable);
  const full = await run(c);
  const last = edits(text).find((e) => e.name === 'end: change a theorem');
  const c2 = { ...c, files: { 'main.provable': last.text } };
  const inc = await run(c2);
  console.log(`measure: compiler-01 full check ${(full.ms / 1000).toFixed(2)} s; after an edit to the last theorem ${(inc.ms / 1000).toFixed(2)} s (checked ${inc.steps} of ${inc.units} forms; mm0-c not counted)`);
  // (the heap in use with the file checked, after each round of edits; and the
  // instance's memory, which grows to the peak and never shrinks)
  const heap = [], mem = [];
  const es = edits(text);
  for (let i = 0; i < 24; i++) {
    await run({ ...c, files: { 'main.provable': es[i % es.length].text } });
    await run(c);
    heap.push(provable.heap() / 2 ** 20);
    mem.push(provable.memory() / 2 ** 20);
  }
  console.log(`measure: compiler-01, heap in use after edit i and back (MB): ${heap.map((m) => m.toFixed(0)).join(' ')}`);
  console.log(`measure: wasm memory (MB): ${mem.map((m) => m.toFixed(0)).join(' ')}`);
}

console.log(failed ? `${failed} incremental check(s) FAILED` : 'incremental checks agree with fresh checks');
process.exit(failed ? 1 : 0);
