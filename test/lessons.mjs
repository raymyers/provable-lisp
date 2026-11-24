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

import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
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
