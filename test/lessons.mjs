#!/usr/bin/env node
// Checks the lessons against the prover: node test/lessons.mjs
//
// Each lesson is run as its reader would run it, with the answers the lesson
// itself gives: `run` cells as written, `predict` forms, and the `:::answer`
// of every exercise. All of it goes through the same Checker as the page (so
// "accepted" means accepted by mm0-c), with failed cells skipped as there.
//   - a `run` or `predict` cell must be accepted, unless marked expect=fail,
//     in which case it must fail;
//   - an exercise must have an answer, and the answer must get its goal
//     accepted;
//   - an exercise's starting code must not already be accepted.
// Exit status is 1 if a lesson does not behave as it says.
//
// node test/lessons.mjs --typed [-v] [FILE.md ...] checks the typed-Canon
// lessons in lessons/typed/ against the Rust `canon` instead (CANON, default
// rust/target/release/canon): see typedLessons below.

import { readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { dirname, join, relative, resolve } from 'node:path';
import { readMMB } from '../src/mmb.js';
import { Env } from '../src/env.js';
import { Session } from '../src/prover.js';
import { getLogic } from '../src/logic/index.js';
import { Checker } from '../src/incremental.js';
import { readEvents } from '../src/sexp.js';
import { nodeLoader } from '../src/books.js';
import { parseLesson, markdown, eventName, sameValue } from '../src/lesson-format.js';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const verbose = process.argv.includes('-v');
let failures = 0;
const bad = (msg) => { failures++; console.log(`  FAIL  ${msg}`); };

if (process.argv.includes('--typed')) process.exit(typedLessons());

// ---- typed lessons, on the Rust canon ----
//
// A typed lesson has the same format (src/lesson-format.js), with Canon in its
// cells. The steps run in order as one session, kept as a file:
//   - a cell's events (defun, defthm, in-theory, ...) are appended to the file
//     and checked with `canon check FILE --only` the cell's theorems (which
//     proves the earlier ones silently, H5); its other forms are expressions,
//     run with `canon ask FILE '(eval e)'`;
//   - an event is accepted when its theorem is `(proven name ...)`, and for any
//     other event when no `(error ...)` is printed; an expression when its value
//     is not an `(error ...)`;
//   - accepted events stay in the session, failed ones are dropped; an event
//     with the name of an earlier one replaces it (the reader edits and
//     resubmits a theorem);
//   - a run or predict cell must be accepted unless it is expect=fail, an
//     exercise's goal must be accepted, as for the untyped lessons;
//   - a fenced block marked `output` anywhere in the step (```lisp output) lists
//     forms that must occur in what that step's cell printed, matched as in
//     test/spec (`_` any form, `...` any run of forms), so the checkpoints a
//     lesson quotes are the ones Canon prints.
function typedLessons() {
  const CANON = process.env.CANON ?? join(root, 'rust/target/release/canon');
  const dir = join(root, 'lessons/typed');
  const args = process.argv.slice(2).filter((a) => !a.startsWith('-'));
  const files = args.length ? args : JSON.parse(readFileSync(join(dir, 'index.json'), 'utf8')).lessons.map((e) => join(dir, e.file));
  const tmp = mkdtempSync(join(tmpdir(), 'typed-lessons-'));
  const t00 = Date.now();
  for (const file of files) {
    const lesson = parseLesson(readFileSync(file, 'utf8'));
    console.log(`\n${relative(root, resolve(file))}: ${lesson.title} (${lesson.steps.length} steps)`);
    const t0 = Date.now();
    let session = []; // [{name, text}]
    let cells = 0;
    lesson.steps.forEach((s, i) => {
      const c = s.cell, n = i + 1;
      if (!c) return;
      if (c.kind === 'choice') {
        if (c.options.filter((o) => o.correct).length !== 1) bad(`step ${n}: a choice needs exactly one right option`);
        if (c.options.some((o) => !o.feedback)) bad(`step ${n}: every option needs feedback`);
        return;
      }
      if (c.kind === 'exercise' && !s.answer) { bad(`step ${n}: the exercise has no :::answer`); return; }
      cells++;
      // an exercise's starting code, when it is complete Canon, must not already reach the goal
      if (c.kind === 'exercise' && !c.code.includes('???') && c.code.trim() !== s.answer.trim()) {
        const r = runForms(CANON, tmp, session, topForms(c.code));
        if (r.results.some((x) => x.ok && (!c.goal || x.name === c.goal))) bad(`step ${n}: the exercise's starting code is already accepted`);
      }
      const forms = topForms(c.kind === 'exercise' ? s.answer : c.code);
      const r = runForms(CANON, tmp, session, forms);
      const all = r.results.length > 0 && r.results.every((x) => x.ok);
      let ok;
      if (c.expect === 'fail') ok = !all;
      else if (c.kind === 'exercise' && c.goal) ok = r.results.some((x) => x.ok && x.name === c.goal);
      else ok = all;
      const show = () => r.results.map((x) => `      ${x.text.split('\n')[0]}\n        ${x.ok ? 'accepted' : 'failed'}`).join('\n') + `\n${r.out.trim().split('\n').map((l) => `        | ${l}`).join('\n')}`;
      if (!ok) bad(`step ${n} (${c.kind}${c.expect ? ', expect=' + c.expect : ''}${c.goal ? ', goal=' + c.goal : ''}):\n${show()}`);
      else if (verbose) console.log(`  ok    step ${n} (${c.kind})\n${show()}`);
      // the output the step quotes
      let printed;
      try { printed = readSexps(r.out); } catch (e) { printed = []; bad(`step ${n}: cannot read canon's output: ${e.message}`); }
      for (const block of outputBlocks([s.prose, s.hint, s.after].filter(Boolean).join('\n'))) {
        let pats;
        try { pats = readSexps(block); } catch (e) { bad(`step ${n}: an output block does not read: ${e.message}`); continue; }
        for (const p of pats) if (!found(p, printed)) bad(`step ${n}: the output block's ${showSexp(p).slice(0, 160)} is not in what canon printed:\n${r.out.trim().split('\n').map((l) => `        | ${l}`).join('\n')}`);
      }
      // accepted events join the session, replacing earlier ones of the same name
      for (const x of r.results) {
        if (!x.ok || !x.event) continue;
        if (x.name) session = session.filter((e) => e.name !== x.name);
        session.push({ name: x.name, text: x.text });
      }
    });
    console.log(`  ${cells} cells checked in ${((Date.now() - t0) / 1000).toFixed(1)} s`);
  }
  rmSync(tmp, { recursive: true, force: true });
  console.log(failures ? `\n${failures} failure(s)` : `\nall typed lessons behave as written (${((Date.now() - t00) / 1000).toFixed(1)} s)`);
  return failures ? 1 : 0;
}

// The top-level forms of a cell: [{text, head, event, name}].
function topForms(src) {
  const EVENTS = new Set(['defun', 'defthm', 'defprop', 'defproof', 'deftype', 'defalias', 'definterface', 'defimpl', 'in-theory', 'import']);
  const out = [];
  let i = 0, depth = 0, start = -1;
  for (; i < src.length; i++) {
    const ch = src[i];
    if (ch === ';') { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (ch === '"') { for (i++; i < src.length && src[i] !== '"'; i++) if (src[i] === '\\') i++; continue; }
    if (ch === '(') { if (depth++ === 0) start = i; }
    else if (ch === ')') { if (--depth === 0) out.push(src.slice(start, i + 1)); }
    else if (depth === 0 && !/\s/.test(ch)) { let j = i; while (j < src.length && !/[\s()]/.test(src[j])) j++; out.push(src.slice(i, j)); i = j - 1; }
  }
  return out.map((text) => {
    const m = /^\(\s*([^\s()]+)\s*\(?\s*([^\s()]+)?/.exec(text);
    const head = m ? m[1] : null;
    const event = EVENTS.has(head);
    return { text, head, event, name: event && head !== 'in-theory' ? m[2] : null };
  });
}

// Check a cell's forms after the session: {results: [{text, name, event, ok}], out}.
function runForms(CANON, tmp, session, forms) {
  const names = new Set(forms.filter((f) => f.name).map((f) => f.name));
  const kept = session.filter((e) => !names.has(e.name)).map((e) => e.text);
  const events = forms.filter((f) => f.event);
  const path = join(tmp, 'lesson.canon');
  writeFileSync(path, [...kept, ...events.map((f) => f.text)].join('\n\n') + '\n');
  let out = '';
  const results = [];
  if (events.length) {
    const thms = events.filter((f) => f.head === 'defthm' || f.head === 'defprop').map((f) => f.name);
    const r = spawnSync(CANON, ['check', path, ...(thms.length ? ['--only', thms.join(',')] : [])], { encoding: 'utf8', cwd: tmp, timeout: 120000 });
    out += r.stdout + (r.error ? `\n(error canon ${JSON.stringify(String(r.error))})` : '');
    let printed = [];
    try { printed = readSexps(r.stdout); } catch { /* reported by the caller */ }
    const gate = printed.find((f) => Array.isArray(f) && f[0] === 'gate') ?? [];
    const error = printed.some((f) => Array.isArray(f) && f[0] === 'error') || !!r.error;
    for (const f of events) {
      const ok = f.head === 'defthm' || f.head === 'defprop'
        ? gate.some((it) => Array.isArray(it) && it[0] === 'proven' && it[1] === f.name)
        : !error;
      results.push({ ...f, ok });
    }
  }
  for (const f of forms.filter((f) => !f.event)) {
    const r = spawnSync(CANON, ['ask', path, `(eval ${f.text})`], { encoding: 'utf8', cwd: tmp, timeout: 120000 });
    out += r.stdout;
    results.push({ ...f, ok: !r.error && !/^\s*\(error\b/.test(r.stdout) && r.stdout.trim() !== '' });
  }
  return { results, out };
}

// The bodies of the fenced blocks marked `output` in some Markdown.
function outputBlocks(md) {
  const out = [];
  const re = /^```([^\n]*)\n([\s\S]*?)^```\s*$/gm;
  for (let m; (m = re.exec(md));) if (m[1].trim().split(/\s+/).includes('output')) out.push(m[2]);
  return out;
}

// s-expressions and patterns, as in test/spec.mjs
function readSexps(text) {
  const out = [];
  let i = 0;
  const skip = () => {
    for (;;) {
      while (i < text.length && /\s/.test(text[i])) i++;
      if (text[i] === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
      return;
    }
  };
  const one = () => {
    skip();
    const c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw new Error('unclosed (');
        if (text[i] === ')') { i++; return items; }
        items.push(one());
      }
    }
    if (c === ')') throw new Error('unexpected )');
    if (c === '"') {
      let j = i + 1, s = '';
      while (j < text.length && text[j] !== '"') { if (text[j] === '\\') j++; s += text[j++]; }
      i = j + 1;
      return { str: s };
    }
    let j = i;
    while (j < text.length && !/[\s()";]/.test(text[j])) j++;
    const atom = text.slice(i, j);
    i = j;
    return atom;
  };
  for (;;) { skip(); if (i >= text.length) return out; out.push(one()); }
}
function showSexp(x) {
  if (Array.isArray(x)) return `(${x.map(showSexp).join(' ')})`;
  if (typeof x === 'object') return JSON.stringify(x.str);
  return x;
}
function match(p, v) {
  if (p === '_') return true;
  if (Array.isArray(p)) return Array.isArray(v) && matchSeq(p, 0, v, 0);
  if (typeof p === 'object') return typeof v === 'object' && !Array.isArray(v) && v.str === p.str;
  return p === v;
}
function matchSeq(ps, i, vs, j) {
  if (i === ps.length) return j === vs.length;
  if (ps[i] === '...') {
    for (let k = j; k <= vs.length; k++) if (matchSeq(ps, i + 1, vs, k)) return true;
    return false;
  }
  return j < vs.length && match(ps[i], vs[j]) && matchSeq(ps, i + 1, vs, j + 1);
}
function found(p, forms) {
  const walk = (v) => match(p, v) || (Array.isArray(v) && v.some(walk));
  return forms.some(walk);
}

// the format itself
{
  const l = parseLesson('# T\n\nintro `x`\n\n---\n\ntext\n\n```lisp exercise goal=g\n(defthm g ???)\n```\n\n:::answer\n(defthm g t)\n:::\n:::after\ndone\n:::\n\n---\n\n```choice\nq?\n( ) a :: no\n(x) b :: yes\n```\n');
  const ok = l.title === 'T' && l.steps.length === 3 && l.steps[0].cell === null && l.steps[1].cell.goal === 'g' && l.steps[1].answer === '(defthm g t)' && l.steps[1].after === 'done'
    && l.steps[2].cell.options[1].correct && l.steps[2].cell.options[0].feedback === 'no' && markdown('a *b* `<c>`') === '<p>a <em>b</em> <code>&lt;c&gt;</code></p>'
    && eventName('(defthm  Foo-bar x)') === 'foo-bar' && sameValue(' (X  y) ', '(x y)') && !sameValue('(x y)', '(x . y)');
  console.log('lesson format');
  if (!ok) bad('parser or renderer self-check');
}

const index = JSON.parse(readFileSync(join(root, 'lessons/index.json'), 'utf8'));
for (const entry of index.lessons) {
  const lesson = parseLesson(readFileSync(join(root, 'lessons', entry.file), 'utf8'));
  console.log(`\n${entry.file}: ${lesson.title} (${lesson.steps.length} steps)`);
  const L = getLogic('acl2');
  const env = new Env(readMMB(readFileSync(join(root, `${L.base}.mmb`))));
  const checker = new Checker(env, new Session(env, L), readFileSync(join(root, `${L.base}.mm0`), 'utf8'), nodeLoader(root));
  const texts = [], owner = [];
  const forms = (src, n, what) => {
    const { events, error } = readEvents(src);
    if (error) bad(`step ${n}: syntax error in the ${what}: ${error.message}`);
    return events.map((e) => src.slice(e.start, e.end));
  };
  lesson.steps.forEach((s, i) => {
    const c = s.cell, n = i + 1;
    if (!c || c.kind === 'choice') {
      if (c && c.options.filter((o) => o.correct).length !== 1) bad(`step ${n}: a choice needs exactly one right option`);
      if (c && c.options.some((o) => !o.feedback)) bad(`step ${n}: every option needs feedback`);
      return;
    }
    if (c.kind === 'exercise' && !s.answer) { bad(`step ${n}: the exercise has no :::answer`); return; }
    for (const t of forms(c.kind === 'exercise' ? s.answer : c.code, n, c.kind === 'exercise' ? 'answer' : 'code')) { texts.push(t); owner.push(i); }
  });
  const results = [];
  const t0 = Date.now();
  await checker.update(texts, (k, r) => { results[k] = r; }, () => false, { keepGoing: true });
  lesson.steps.forEach((s, i) => {
    const c = s.cell, n = i + 1;
    if (!c || c.kind === 'choice' || (c.kind === 'exercise' && !s.answer)) return;
    const mine = owner.flatMap((o, k) => (o === i ? [k] : []));
    const acc = mine.map((k) => results[k]?.state === 'accepted');
    const all = acc.length > 0 && acc.every(Boolean);
    const show = () => mine.map((k) => `      ${texts[k].split('\n')[0]}\n        ${results[k]?.state}: ${(results[k]?.message ?? '').split('\n').join('\n        ')}`).join('\n');
    let ok;
    if (c.expect === 'fail') ok = !all;
    else if (c.kind === 'exercise' && c.goal) ok = mine.some((k, j) => acc[j] && eventName(texts[k]) === c.goal.toLowerCase());
    else ok = all;
    if (!ok) bad(`step ${n} (${c.kind}${c.expect ? ', expect=' + c.expect : ''}${c.goal ? ', goal=' + c.goal : ''}):\n${show()}`);
    else if (verbose) console.log(`  ok    step ${n} (${c.kind})\n${show()}`);
  });
  // an exercise's starting code must leave something to do
  for (const [i, s] of lesson.steps.entries()) {
    if (s.cell?.kind !== 'exercise' || !s.answer) continue;
    const before = owner.findIndex((o) => o >= i);
    const prefix = texts.slice(0, before < 0 ? texts.length : before);
    const start = readEvents(s.cell.code).events.map((e) => s.cell.code.slice(e.start, e.end));
    const res = [];
    await checker.update([...prefix, ...start], (k, r) => { res[k] = r; }, () => false, { keepGoing: true });
    const got = start.some((t, j) => res[prefix.length + j]?.state === 'accepted' && (!s.cell.goal || eventName(t) === s.cell.goal.toLowerCase()));
    // (a step that says "submit it again" starts from the answer, on purpose)
    if (got && s.cell.code.trim() !== s.answer.trim()) bad(`step ${i + 1}: the exercise's starting code is already accepted`);
  }
  console.log(`  ${lesson.steps.filter((s) => s.cell && s.cell.kind !== 'choice').length} cells checked in ${((Date.now() - t0) / 1000).toFixed(1)} s`);
}
console.log(failures ? `\n${failures} failure(s)` : '\nall lessons behave as written');
process.exit(failures ? 1 : 0);
