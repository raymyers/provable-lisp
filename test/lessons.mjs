#!/usr/bin/env node
// Checks the lessons (docs/lessons/typed/) against the Rust `provable` (PROVABLE,
// default src/provable/target/release/provable): node test/lessons.mjs [-v] [FILE.md ...]
//
// Each lesson is run as its reader would run it, with the answers the lesson
// itself gives: `run` cells as written, `predict` forms, and the `:::answer`
// of every exercise (see typedLessons below for the rules).
//   - a `run` or `predict` cell must be accepted, unless marked expect=fail,
//     in which case it must fail;
//   - an exercise must have an answer, and the answer must get its goal
//     accepted;
//   - an exercise's starting code must not already be accepted.
// Exit status is 1 if a lesson does not behave as it says. (--typed, the old
// name of this mode, is still accepted.)

import { readFileSync, writeFileSync, mkdtempSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { dirname, join, relative, resolve } from 'node:path';
import { parseLesson, markdown, eventName, sameValue } from '../apps/web/lesson-format.js';
import { lessonIn } from '../apps/web/lesson-syntax.js';
import { atInExpression } from '../apps/web/forms.js';
import { topForms, cellFile, eventsAccepted, valueAccepted, cellPasses, nextSession, readSexps, PY_LANG } from '../apps/web/lesson-session.js';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const verbose = process.argv.includes('-v');
let failures = 0;
const bad = (msg) => { failures++; console.log(`  FAIL  ${msg}`); };


// ---- the lessons, on the Rust provable ----
//
// A typed lesson has the same format (apps/web/lesson-format.js), with Provable Lisp in its
// cells. The steps run in order as one session, kept as a file (the rules are
// apps/web/lesson-session.js, shared with the lessons page, apps/web/lessons.js):
//   - a cell's events (defun, defthm, in-theory, ...) are appended to the file
//     and checked with `provable check FILE --only` the cell's theorems (which
//     proves the earlier ones silently, H5); its other forms are expressions,
//     run with `provable ask FILE '(eval e)'`;
//   - an event is accepted when its theorem is `(proven name ...)`, and for any
//     other event when no `(error ...)` is printed; an expression when its value
//     is not an `(error ...)`;
//   - accepted events stay in the session, failed ones are dropped; an event
//     with the name of an earlier one replaces it (the reader edits and
//     resubmits a theorem);
//   - a run or predict cell must be accepted unless it is expect=fail, and an
//     exercise's goal must be accepted;
//   - a fenced block marked `output` anywhere in the step (```lisp output) lists
//     forms that must occur in what that step's cell printed, matched as in
//     test/spec (`_` any form, `...` any run of forms), so the checkpoints a
//     lesson quotes are the ones Provable Lisp prints.
function typedLessons() {
  const PROVABLE = process.env.PROVABLE ?? join(root, 'src/provable/target/release/provable');
  const dir = join(root, 'docs/lessons/typed');
  const args = process.argv.slice(2).filter((a) => !a.startsWith('-'));
  const files = args.length ? args : JSON.parse(readFileSync(join(dir, 'index.json'), 'utf8')).lessons.map((e) => join(dir, e.file));
  const tmp = mkdtempSync(join(tmpdir(), 'typed-lessons-'));
  const t00 = Date.now();
  // (a fragment of sexpr in pythonic and back, by `provable convert`)
  const convertTo = (to) => (text) => {
    const path = join(tmp, 'fragment.provable');
    writeFileSync(path, `${to === 'pythonic' ? '#lang provable-lisp\n' : PY_LANG}${text}\n`);
    const r = spawnSync(PROVABLE, ['convert', path, '--to', to], { encoding: 'utf8', cwd: tmp });
    if (r.status !== 0) throw new Error((r.stdout + r.stderr).trim().split('\n')[0]);
    return r.stdout.slice(r.stdout.indexOf('\n') + 1);
  };
  const toSexpr = convertTo('sexpr');
  // each lesson as its readers get it: as written (sexpr), and in pythonic,
  // made from it (apps/web/lesson-syntax.js)
  for (const [file, py] of files.flatMap((f) => [[f, false], [f, true]])) {
    let text;
    try { text = lessonIn(readFileSync(file, 'utf8'), py ? convertTo('pythonic') : null); } catch (e) { console.log(`\n${relative(root, resolve(file))}${py ? ', in pythonic' : ''}`); bad(e.message); continue; }
    const lesson = parseLesson(text);
    console.log(`\n${relative(root, resolve(file))}${py ? ', in pythonic' : ''}: ${lesson.title} (${lesson.steps.length} steps)`);
    const t0 = Date.now();
    // (a pythonic cell runs as its sexpr: the same forms, in the same order,
    // as the page shows a result on the pythonic form of its index)
    const formsOf = (code) => {
      if (!py) return topForms(code);
      const forms = topForms(toSexpr(code));
      const shown = topForms(code, true);
      if (shown.length !== forms.length || shown.some((f, k) => f.event !== forms[k].event || (f.event && (f.head !== forms[k].head || f.name !== forms[k].name)))) bad(`a pythonic cell's forms are not its sexpr's: ${shown.map((f) => `${f.head} ${f.name}`).join(', ')} / ${forms.map((f) => `${f.head} ${f.name}`).join(', ')}`);
      return forms;
    };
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
      // an exercise's starting code, when it is complete Provable Lisp, must not already reach the goal
      if (c.kind === 'exercise' && !c.code.includes('???') && c.code.trim() !== s.answer.trim()) {
        const r = runForms(PROVABLE, tmp, session, formsOf(c.code));
        if (r.results.some((x) => x.ok && (!c.goal || x.name === c.goal))) bad(`step ${n}: the exercise's starting code is already accepted`);
      }
      const forms = formsOf(c.kind === 'exercise' ? s.answer : c.code);
      const r = runForms(PROVABLE, tmp, session, forms);
      const ok = cellPasses(c, r.results);
      const show = () => r.results.map((x) => `      ${x.text.split('\n')[0]}\n        ${x.ok ? 'accepted' : 'failed'}`).join('\n') + `\n${r.out.trim().split('\n').map((l) => `        | ${l}`).join('\n')}`;
      if (!ok) bad(`step ${n} (${c.kind}${c.expect ? ', expect=' + c.expect : ''}${c.goal ? ', goal=' + c.goal : ''}):\n${show()}`);
      else if (verbose) console.log(`  ok    step ${n} (${c.kind})\n${show()}`);
      // the output the step quotes
      let printed;
      try { printed = readSexps(r.out); } catch (e) { printed = []; bad(`step ${n}: cannot read provable's output: ${e.message}`); }
      for (const block of outputBlocks([s.prose, s.hint, s.after].filter(Boolean).join('\n'))) {
        let pats;
        try { pats = readSexps(block); } catch (e) { bad(`step ${n}: an output block does not read: ${e.message}`); continue; }
        for (const p of pats) if (!found(p, printed)) bad(`step ${n}: the output block's ${showSexp(p).slice(0, 160)} is not in what provable printed:\n${r.out.trim().split('\n').map((l) => `        | ${l}`).join('\n')}`);
      }
      // accepted events join the session, replacing earlier ones of the same name
      session = nextSession(session, r.results);
    });
    console.log(`  ${cells} cells checked in ${((Date.now() - t0) / 1000).toFixed(1)} s`);
  }
  rmSync(tmp, { recursive: true, force: true });
  console.log(failures ? `\n${failures} failure(s)` : `\nall typed lessons behave as written (${((Date.now() - t00) / 1000).toFixed(1)} s)`);
  return failures ? 1 : 0;
}

// Check a cell's forms after the session: {results: [{text, name, event, ok}], out}.
function runForms(PROVABLE, tmp, session, forms) {
  const { text, events } = cellFile(session, forms);
  const path = join(tmp, 'lesson.provable');
  writeFileSync(path, text);
  let out = '';
  const results = [];
  if (events.length) {
    const thms = events.filter((f) => f.head === 'defthm' || f.head === 'defprop').map((f) => f.name);
    const r = spawnSync(PROVABLE, ['check', path, ...(thms.length ? ['--only', thms.join(',')] : [])], { encoding: 'utf8', cwd: tmp, timeout: 120000 });
    out += r.stdout + (r.error ? `\n(error provable ${JSON.stringify(String(r.error))})` : '');
    let printed = [];
    try { printed = readSexps(r.stdout); } catch { /* reported by the caller */ }
    if (r.error) printed.push(['error']);
    eventsAccepted(events, printed).forEach((ok, k) => results.push({ ...events[k], ok }));
  }
  // (expressions are evaluated in the same file: after the session and the cell's events)
  for (const f of forms.filter((f) => !f.event)) {
    const r = spawnSync(PROVABLE, ['ask', path, `(eval ${f.text})`], { encoding: 'utf8', cwd: tmp, timeout: 120000 });
    // (an error's :at in the expression, as the lessons page shows it)
    out += atInExpression(r.stdout);
    results.push({ ...f, ok: !r.error && valueAccepted(r.stdout) });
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

// patterns, as in test/spec.mjs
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

process.exit(typedLessons() || failures ? 1 : 0);
