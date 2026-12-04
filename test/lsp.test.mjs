#!/usr/bin/env node
// Test of the language server, `provable lsp` (src/provable/src/lsp.rs), driven as an
// editor drives it:
//   node test/lsp.test.mjs
//
//   1. apps/web/examples/broken.provable opened: a false theorem (app-comm, with its
//      counterexample) and one not proved (length-rv-nil, stuck, with
//      suggested lemmas), each on the theorem's name; nothing on what proved;
//   2. a hover on length-rv-nil shows its checkpoints, and one on rev-rev
//      (apps/web/examples/rev.provable) its proof steps; a hover on any other name
//      says what it is; completion offers the file's names first; go to
//      definition finds a def, in the file or in one it imports;
//   3. the quick fixes on length-rv-nil add a suggested lemma before it:
//      at once the checkpoint's suggestions, then, after the trials, those
//      that make it prove; applying the first, length-rv-nil proves;
//   4. a type error lands at its :at, and a read error is reported; in a
//      file that imports another, the results land on the file's own forms;
//   5. shutdown and exit end the server with code 0.

import { spawn } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const provable = join(root, 'src/provable/target/release/provable');
let failures = 0;
const check = (ok, what) => {
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`);
  if (!ok) failures++;
};

// --- a client over stdio
const server = spawn(provable, ['lsp'], { stdio: ['pipe', 'pipe', 'inherit'] });
let buf = Buffer.alloc(0);
const waiting = new Map();
const diags = new Map(); // uri -> [diagnostic lists published, in order]
const diagWaiters = [];
let refreshes = 0; // the server's requests to ask for the marks again
server.stdout.on('data', (d) => {
  buf = Buffer.concat([buf, d]);
  for (;;) {
    const sep = buf.indexOf('\r\n\r\n');
    if (sep < 0) return;
    const len = Number(/Content-Length: (\d+)/i.exec(buf.subarray(0, sep).toString())[1]);
    if (buf.length < sep + 4 + len) return;
    const msg = JSON.parse(buf.subarray(sep + 4, sep + 4 + len).toString());
    buf = buf.subarray(sep + 4 + len);
    if (msg.id !== undefined && waiting.has(msg.id)) {
      waiting.get(msg.id)(msg);
      waiting.delete(msg.id);
    } else if (msg.method === 'workspace/inlayHint/refresh') {
      refreshes++;
      write({ id: msg.id, result: null });
    } else if (msg.method === 'textDocument/publishDiagnostics') {
      const l = diags.get(msg.params.uri) ?? [];
      l.push(msg.params);
      diags.set(msg.params.uri, l);
      for (const w of [...diagWaiters]) w();
    }
  }
});
const write = (m) => {
  const s = JSON.stringify({ jsonrpc: '2.0', ...m });
  server.stdin.write(`Content-Length: ${Buffer.byteLength(s)}\r\n\r\n${s}`);
};
let nextId = 1;
const request = (method, params) => new Promise((res) => {
  const id = nextId++;
  waiting.set(id, res);
  write({ id, method, params });
});
const notify = (method, params) => write({ method, params });

// The diagnostics of `uri` at `version` once that version is checked to the end
// (the server publishes after each form; the last publication for a version
// comes after its final form: wait until nothing new arrives for a while).
async function settled(uri, version, quiet = 1500) {
  const deadline = Date.now() + 120000;
  let last = -1, since = Date.now();
  for (;;) {
    const l = (diags.get(uri) ?? []).filter((p) => p.version === version);
    if (l.length !== last) { last = l.length; since = Date.now(); }
    if (last > 0 && Date.now() - since > quiet) return l[l.length - 1].diagnostics;
    if (Date.now() > deadline) return null;
    await new Promise((r) => setTimeout(r, 100));
  }
}

const open = (file, text, version = 1) => {
  const uri = pathToFileURL(file).href;
  notify('textDocument/didOpen', { textDocument: { uri, languageId: 'provable-lisp', version, text } });
  return uri;
};
const posOf = (text, needle, k = 0) => {
  const i = text.indexOf(needle) + k;
  const before = text.slice(0, i).split('\n');
  return { line: before.length - 1, character: before[before.length - 1].length };
};

// --- the test
const init = await request('initialize', { processId: process.pid, rootUri: pathToFileURL(root).href, capabilities: { workspace: { inlayHint: { refreshSupport: true } } } });
check(init.result?.capabilities?.hoverProvider === true, 'initialize: hover and code actions offered');
notify('initialized', {});

// 1. broken.provable
const brokenFile = join(root, 'apps/web/examples/broken.provable');
const broken = readFileSync(brokenFile, 'utf8');
const bu = open(brokenFile, broken);
const bd = await settled(bu, 1);
const at = (d) => broken.split('\n')[d.range.start.line].slice(d.range.start.character, d.range.end.character);
const comm = bd?.find((d) => at(d) === 'app-comm');
check(comm && /false/.test(comm.message) && /xs = \(list 0\)/.test(comm.message), `false theorem on its name, with its counterexample: ${comm?.message}`);
const stuck = bd?.find((d) => at(d) === 'length-rv-nil');
check(stuck && /stuck at/.test(stuck.message) && stuck.code === 'E021', `theorem not proved on its name, with its checkpoint: ${stuck?.message?.split('\n')[0]}`);
check(bd?.length === 2, `nothing else: ${bd?.length} diagnostics`);

// 1b. the marks: every form of the file has one, as an inlay hint at the end of its first line
const whole = { start: { line: 0, character: 0 }, end: { line: 100000, character: 0 } };
const bm = (await request('textDocument/inlayHint', { textDocument: { uri: bu }, range: whole })).result ?? [];
const markOn = (text, marks, needle) => marks.find((m) => m.position.line === posOf(text, needle).line)?.label;
check(markOn(broken, bm, '(defun app') === '✓' && markOn(broken, bm, '(defthm app-comm') === '✗ false' && markOn(broken, bm, '(defthm length-rv-nil') === '✗ not proved', `marks: a def accepted, a false theorem, one not proved (${bm.map((m) => m.label).join(' | ')})`);
check(bm.every((m) => broken.split('\n')[m.position.line].length === m.position.character), 'each mark is at the end of a line');
check(refreshes > 0, `the editor is told when the marks change (${refreshes} times)`);

// 2. hovers
const h1 = await request('textDocument/hover', { textDocument: { uri: bu }, position: posOf(broken, '(defthm length-rv-nil', 9) });
check(/checkpoint/.test(h1.result?.contents?.value ?? ''), 'hover on a theorem not proved: its checkpoints');
const revFile = join(root, 'apps/web/examples/rev.provable');
const rev = readFileSync(revFile, 'utf8');
const ru = open(revFile, rev);
const rd = await settled(ru, 1);
check(rd?.length === 0, `rev.provable: no diagnostics (${rd?.length})`);
const rm = (await request('textDocument/inlayHint', { textDocument: { uri: ru }, range: whole })).result ?? [];
check(rm.length > 0 && rm.every((m) => m.label === '✓' || m.label === '✓ proved') && rm.some((m) => m.label === '✓ proved'), `rev.provable: every form accepted (${rm.map((m) => m.label).join(' | ')})`);
const h2 = await request('textDocument/hover', { textDocument: { uri: ru }, position: posOf(rev, '(defthm rev-rev', 9) });
check(/is proved/.test(h2.result?.contents?.value ?? '') && /induct/.test(h2.result?.contents?.value ?? ''), 'hover on a proved theorem: its steps');

// 2b. names: a hover on any name, completion, go to definition
const hApp = await request('textDocument/hover', { textDocument: { uri: bu }, position: posOf(broken, '(app t ys)', 1) });
check(/def · this file/.test(hApp.result?.contents?.value ?? '') && /\(app \(xs \(List A\)\) \(ys \(List A\)\)\) → \(List A\)/.test(hApp.result?.contents?.value ?? ''), `hover on a def's name: ${hApp.result?.contents?.value?.split('\n').slice(1, 3).join(' ')}`);
const hCons = await request('textDocument/hover', { textDocument: { uri: bu }, position: posOf(broken, '(cons h t)', 1) });
check(/constructor · built in/.test(hCons.result?.contents?.value ?? ''), 'hover on a built-in constructor');
const hNone = await request('textDocument/hover', { textDocument: { uri: bu }, position: posOf(broken, 'counterexample before') });
check(hNone.result === null, 'no hover in a comment');
const comp = await request('textDocument/completion', { textDocument: { uri: bu }, position: posOf(broken, '(app t ys)', 3) });
const labels = (comp.result ?? []).slice().sort((x, y) => x.sortText.localeCompare(y.sortText)).map((c) => c.label);
check(labels[0] === 'app' && labels.includes('match') && labels.includes('defthm'), `completion: the file's names first (${labels.slice(0, 5).join(', ')}, …; ${labels.length} in all)`);
const def = await request('textDocument/definition', { textDocument: { uri: bu }, position: posOf(broken, '(app t ys)', 1) });
check(def.result?.uri === bu && def.result.range.start.line === posOf(broken, '(defun app').line, `go to definition: line ${def.result?.range?.start?.line}`);

// 3. quick fixes: the suggestions as they are at once, then, after the
// trials, those that make the theorem prove
const acts0 = await request('textDocument/codeAction', { textDocument: { uri: bu }, range: stuck.range, context: { diagnostics: [stuck] } });
check(acts0.result?.length > 0, `quick fixes before the trials: ${acts0.result?.map((a) => a.title).join('; ')}`);
let acts;
for (const t0 = Date.now(); Date.now() - t0 < 120000; await new Promise((r) => setTimeout(r, 250))) {
  acts = await request('textDocument/codeAction', { textDocument: { uri: bu }, range: stuck.range, context: { diagnostics: [stuck] } });
  if (acts.result?.some((a) => / makes length-rv-nil prove/.test(a.title))) break;
}
const fix = acts.result?.[0];
check(fix && /makes length-rv-nil prove/.test(fix.title), `after the trials: ${acts.result?.map((a) => a.title).join('; ')}`);
const tried = (diags.get(bu) ?? []).filter((p) => p.version === 1).at(-1)?.diagnostics?.find((d) => at(d) === 'length-rv-nil');
check(/make(s)? it prove/.test(tried?.message ?? ''), `the diagnostic says so: ${tried?.message?.split('\n').at(-1)}`);
const edit = fix?.edit?.changes?.[bu]?.[0];
if (edit) {
  const lines = broken.split('\n');
  const off = lines.slice(0, edit.range.start.line).join('\n').length + (edit.range.start.line ? 1 : 0) + edit.range.start.character;
  const fixed = broken.slice(0, off) + edit.newText + broken.slice(off);
  notify('textDocument/didChange', { textDocument: { uri: bu, version: 2 }, contentChanges: [{ text: fixed }] });
  const fd = await settled(bu, 2);
  check(fd && !fd.some((d) => d.message.includes('length-rv-nil')), `after the fix, length-rv-nil proves (left: ${fd?.map((d) => d.message.split('\n')[0]).join('; ')})`);
}

// 4. errors
const typeText = '#lang provable-lisp\n(defun f ((n Nat)) Nat (+ n "x"))\n';
const tu = open(join(root, 'apps/web/examples/__lsp_type.provable'), typeText);
const td = await settled(tu, 1);
check(td?.length === 1 && td[0].range.start.line === 1 && td[0].range.start.character === 28 && td[0].code === 'E003', `type error at its :at: ${JSON.stringify(td?.[0]?.range?.start)} ${td?.[0]?.message}`);
const ru2 = open(join(root, 'apps/web/examples/__lsp_read.provable'), '(defun f ((n Nat)) Nat (+ n 1)\n');
const rd2 = await settled(ru2, 1);
check(rd2?.length === 1 && /unclosed/.test(rd2[0].message), `read error: ${rd2?.[0]?.message}`);

// 4a. a form in error is left out: the forms before and after it are checked
const midText = '#lang provable-lisp\n(defun f ((n Nat)) Nat (+ n 1))\n(defun g ((n Nat)) Nat (+ n "x"))\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n(defthm g-pos ((n Nat)) (> (g n) 0))\n';
const mid = open(join(root, 'apps/web/examples/__lsp_mid.provable'), midText);
const midD = await settled(mid, 1);
const midM = (await request('textDocument/inlayHint', { textDocument: { uri: mid }, range: whole })).result ?? [];
check(midM.map((m) => m.label).join(' | ') === '✓ | ✗ error | ✓ proved | ✗ error', `a form in error: the others are checked (${midM.map((m) => m.label).join(' | ')})`);
check(midD?.length === 2 && midD[0].code === 'E003' && /g is not defined: its definition, above, has an error/.test(midD[1].message), `its error, and one on the form that uses it: ${midD?.map((d) => d.message).join('; ')}`);

// 4a''. errors that name a part of their form, not the form: a constructor
// that clashes with another type's, an impl's method, an in-theory. Each is a
// diagnostic at its :at, and its form's mark is an error.
const partText = '#lang provable-lisp\n(deftype Color (red) (green))\n(deftype Light (red) (off))\n(definterface (Sz T) (size ((x T)) Nat))\n(defimpl NatSz (Sz Nat) (size ((x Int)) Nat 0))\n(in-theory (disable nosuch))\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n';
const pu = open(join(root, 'apps/web/examples/__lsp_part.provable'), partText);
const pd = await settled(pu, 1);
const pm = (await request('textDocument/inlayHint', { textDocument: { uri: pu }, range: whole })).result ?? [];
check(pm.map((m) => m.label).join(' | ') === '✓ | ✗ error | ✓ | ✗ error | ✗ error | ✓ proved', `parts of forms: each form in error is marked (${pm.map((m) => m.label).join(' | ')})`);
const clash = pd?.find((d) => d.code === 'E011');
check(clash && clash.range.start.line === 2 && partText.split('\n')[2].slice(clash.range.start.character, clash.range.end.character) === 'red', `the clashing constructor is the diagnostic's range: ${JSON.stringify(clash?.range)}`);
check(['E011', 'E010', 'E020'].every((c) => pd?.some((d) => d.code === c)), `each error is a diagnostic: ${pd?.map((d) => d.code).join(', ')}`);

// 4a'. an unclosed form, as while typing: the forms above it are checked
const openText = '#lang provable-lisp\n(defun f ((n Nat)) Nat (+ n 1))\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n(defun h ((n Nat)) Nat (+ n\n';
const ou = open(join(root, 'apps/web/examples/__lsp_open.provable'), openText);
const od = await settled(ou, 1);
const om = (await request('textDocument/inlayHint', { textDocument: { uri: ou }, range: whole })).result ?? [];
check(om.map((m) => m.label).join(' | ') === '✓ | ✓ proved' && od?.length === 1 && /unclosed/.test(od[0].message), `above an unclosed form: ${om.map((m) => m.label).join(' | ')}; ${od?.map((d) => d.message).join('; ')}`);

// 4b. a file that imports another: the results land on its own forms
const dir = mkdtempSync(join(tmpdir(), 'provable-lsp-'));
writeFileSync(join(dir, 'lib.provable'), '#lang provable-lisp\n(defun app ((xs (List A)) (ys (List A))) (List A)\n  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))\n(defthm app-nil ((xs (List A))) (= (app xs nil) xs))\n');
const mainText = '#lang provable-lisp\n(import "lib.provable")\n(defthm app-comm ((xs (List A)) (ys (List A))) (= (app xs ys) (app ys xs)))\n';
writeFileSync(join(dir, 'main.provable'), mainText);
const mu = open(join(dir, 'main.provable'), mainText);
const md = await settled(mu, 1);
check(md?.length === 1 && md[0].range.start.line === 2 && mainText.split('\n')[2].slice(md[0].range.start.character, md[0].range.end.character) === 'app-comm', `with an import: on the file's own theorem (${md?.map((d) => `${d.range.start.line}: ${d.message}`).join('; ')})`);
const mdef = await request('textDocument/definition', { textDocument: { uri: mu }, position: posOf(mainText, '(app xs ys)', 1) });
check(mdef.result?.uri === pathToFileURL(join(dir, 'lib.provable')).href && mdef.result.range.start.line === 1, `go to definition in an imported file: ${mdef.result?.uri?.split('/').pop()}:${mdef.result?.range?.start?.line}`);
const mh = await request('textDocument/hover', { textDocument: { uri: mu }, position: posOf(mainText, '(app xs ys)', 1) });
// (app-comm, in the file itself, is about app too)
check(/def · lib\.provable · 2 theorems about it: app-comm, app-nil/.test(mh.result?.contents?.value ?? ''), `hover on an imported def: ${mh.result?.contents?.value?.split('\n')[3]}`);
rmSync(dir, { recursive: true, force: true });

// 5. the end
await request('shutdown', null);
notify('exit', null);
const code = await new Promise((r) => server.on('exit', r));
check(code === 0, `exit code ${code}`);
console.log(failures ? `${failures} failed` : 'all passed');
process.exit(failures ? 1 : 0);
