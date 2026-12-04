// The lessons page (apps/web/lessons.html) in headless Chromium: the map lists
// every typed lesson and each loads; a run cell of the first lesson is
// accepted by mm0-c; an exercise of The Method fails with its starting code
// and passes with its answer; and lesson 6's key exercise (the induction
// function for compile-append) passes with its answer, after the session of
// the sixteen levels before it. A level run before shows its output again
// when it is revisited, and after a reload.
//
//   node apps/web/serve.js 8812 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/lessons-test.mjs http://127.0.0.1:8812/ [SHOTS-DIR]
//
// With SHOTS-DIR, it saves screenshots of the map and of the levels it checks.
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

const url = process.argv[2] ?? 'http://127.0.0.1:8000/';
const shots = process.argv[3] ?? null;
const index = JSON.parse(readFileSync(fileURLToPath(new URL('../../docs/lessons/typed/index.json', import.meta.url)), 'utf8'));
const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
const shot = async (page, name) => { if (shots) await page.screenshot({ path: `${shots}/${name}.png`, fullPage: false }); };

try {
  const page = await browser.newPage({ viewport: { width: 1360, height: 900 } });
  page.on('pageerror', (e) => { console.log('page error:', e.message); failed++; });
  await page.goto(`${url}lessons.html`);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.lessonView?.map);
  const cards = await page.$$eval('#map a.card .t', (ts) => ts.map((t) => t.textContent));
  check(cards.length === index.lessons.length && index.lessons.every((l, k) => cards[k] === l.title), `the map lists the ${index.lessons.length} lessons (${cards.join(', ')})`);
  await shot(page, 'map');

  // the level of a lesson whose title or code matches, the page shown there and ready
  const open = async (id, find) => {
    await page.goto(`${url}lessons.html?lesson=${id}`);
    await page.waitForFunction(() => window.lessonView?.steps);
    const k = await page.evaluate(find);
    await page.evaluate((k) => window.lessonView.go(k), k);
    const ok = await page.evaluate(() => window.lessonView.ready);
    return { k, ok };
  };
  // submit level k with `code` in its editor (null: as it is); its {phase, solved, passes, states, verdict}
  const submit = (k, code) => page.evaluate(async ([k, code]) => {
    const v = window.lessonView, x = v.st[k];
    if (code != null) x.view.dispatch({ changes: { from: 0, to: x.view.state.doc.length, insert: code } });
    await v.submit(k);
    if (x.run) await x.run.verified;
    const items = x.view.state.field((await import('./marks.js')).itemsField).items;
    return { phase: x.phase, solved: x.solved, passes: x.passes, states: items.map((e) => `${e.name}:${e.state}`), verdict: x.dom.out.querySelector('.verdict')?.textContent ?? null };
  }, [k, code]);

  // every lesson loads, and its first level is ready
  for (const l of index.lessons) {
    const { ok } = await open(l.id, () => 0);
    const n = await page.evaluate(() => ({ steps: window.lessonView.steps.length, title: document.getElementById('crumb').textContent, prose: document.querySelector('.prose')?.textContent.length ?? 0, status: document.getElementById('status').textContent }));
    check(ok && n.steps > 5 && n.title === l.title && n.prose > 0, `${l.file} loads: ${n.steps} levels, "${n.title}" (${n.status})`);
  }

  // a run cell accepted by mm0-c: the walking tour's definition of app
  {
    const { k, ok } = await open('walking-tour', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'run' && /\(defun app\b/.test(s.cell.code)));
    const r = await submit(k, null);
    check(ok && r.phase === 'done' && r.passes && r.states.length > 0 && r.states.every((s) => s.endsWith(':accepted')), `walking tour, level ${k + 1}: the run cell is accepted by mm0-c (${r.states.join(' ')}; ${r.verdict})`);
    const dots = await page.$$eval('.cm-status-gutter .dot.s-accepted', (d) => d.length);
    check(dots > 0, `its gutter shows accepted markers (${dots})`);
    await shot(page, 'run-accepted');
  }

  // an exercise: The Method's app-nil fails as given, and passes with its answer
  {
    const { k, ok } = await open('the-method', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'exercise' && s.cell.goal === 'app-nil'));
    const start = await submit(k, null);
    check(ok && start.phase === 'done' && !start.solved, `The Method, level ${k + 1}: app-nil fails with its starting code (${start.states.join(' ')}; ${start.verdict})`);
    await shot(page, 'exercise-start');
    const answer = await page.evaluate((k) => window.lessonView.steps[k].answer, k);
    const done = await submit(k, answer);
    check(done.solved && done.states.includes('app-nil:accepted'), `and passes with its answer (${done.states.join(' ')}; ${done.verdict})`);
    await shot(page, 'exercise-answer');
  }

  // a level revisited shows what its last run printed: after going on and
  // back, and after a reload of the page; and nothing once its code differs
  {
    const { k } = await open('the-method', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'exercise' && s.cell.goal === 'app-nil'));
    const start = await page.evaluate((k) => window.lessonView.steps[k].cell.code, k);
    await submit(k, start);
    const shown = () => page.evaluate(() => ({ verdict: document.querySelector('.out .verdict')?.textContent ?? null, printed: [...document.querySelectorAll('.out .res pre.printed')].map((p) => p.textContent).join('\n'), dots: [...document.querySelectorAll('.cm-status-gutter .dot')].map((d) => d.className).filter((c) => /s-(failed|accepted)/.test(c)).length, stale: !!document.querySelector('.cell.stale') }));
    const before = await shown();
    await page.evaluate((k) => window.lessonView.go(k + 1), k);
    await page.evaluate(() => window.lessonView.ready);
    await page.evaluate((k) => window.lessonView.go(k), k);
    await page.evaluate(() => window.lessonView.ready);
    const back = await shown();
    check(before.verdict && /^Not yet/.test(before.verdict) && before.printed.length > 0 && back.verdict === before.verdict && back.printed === before.printed && back.dots > 0 && !back.stale, `The Method, level ${k + 1} revisited: its output is shown again (${back.verdict?.slice(0, 40)}; ${back.dots} markers)`);
    await page.reload();
    await page.waitForFunction(() => window.lessonView?.steps);
    await page.evaluate((k) => window.lessonView.go(k), k);
    await page.evaluate(() => window.lessonView.ready);
    const reloaded = await shown();
    check(reloaded.verdict === before.verdict && reloaded.printed === before.printed && reloaded.dots > 0, `and after a reload (${reloaded.printed.length} characters of output)`);
    await page.evaluate((k) => { const x = window.lessonView.st[k]; x.view.dispatch({ changes: { from: 0, insert: '; edited\n' } }); }, k);
    await page.evaluate((k) => window.lessonView.go(k + 1), k);
    await page.evaluate(() => window.lessonView.ready);
    await page.evaluate((k) => window.lessonView.go(k), k);
    const edited = await shown();
    check(edited.verdict == null, 'but not once its code was changed and not run');
  }

  // a prediction: lesson 6's first evaluation
  {
    const { k, ok } = await open('compilers', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'predict'));
    const r = await page.evaluate(async (k) => {
      const v = window.lessonView, x = v.st[k];
      x.guess = '(some 7)';
      await v.submit(k);
      return { value: x.values?.find(Boolean)?.out, verdict: x.dom.out.querySelector('.verdict')?.textContent, after: !x.dom.after?.hidden };
    }, k);
    check(ok && r.value === '(some 7)' && /^Yes\./.test(r.verdict) && r.after, `compilers, level ${k + 1}: the prediction (some 7) is right (${r.value}; ${r.verdict})`);
    await shot(page, 'predict');
  }

  // lesson 6's key exercise: the induction function, with its answer
  {
    const t0 = Date.now();
    const { k, ok } = await open('compilers', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'exercise' && /defun compile-ind/.test(s.cell.code)));
    const before = await page.evaluate((k) => window.lessonView.sessions[k].map((e) => e.name), k);
    check(ok && before.includes('append-assoc') && !before.includes('compile-append'), `compilers, level ${k + 1}: the session before it has append-assoc and no compile-append (${before.length} events)`);
    const start = await submit(k, null);
    check(!start.solved, `the starting code (with ???) does not prove compile-append (${start.verdict})`);
    const answer = await page.evaluate((k) => window.lessonView.steps[k].answer, k);
    const done = await submit(k, answer);
    check(done.solved && done.states.every((s) => s.endsWith(':accepted')), `compile-ind and compile-append are accepted by mm0-c (${done.states.join(' ')}; ${((Date.now() - t0) / 1000).toFixed(1)} s)`);
    await shot(page, 'compilers-key');
    // and the next level, compile-correct, sees it
    await page.evaluate((k) => window.lessonView.go(k + 1), k);
    await page.evaluate(() => window.lessonView.ready);
    const next = await submit(k + 1, null);
    check(next.passes && next.states.includes('compile-correct:accepted'), `the next level proves compile-correct with no hint (${next.states.join(' ')})`);
  }

  // the reader's own code in an earlier level: the levels after it are
  // checked (not taken from the lesson), and see it
  {
    const t0 = Date.now();
    const { k } = await open('compilers', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'run' && /\(defun compile\b/.test(s.cell.code)));
    const code = await page.evaluate((k) => window.lessonView.steps[k].cell.code, k);
    const r = await submit(k, `${code}\n\n(defun code-size ((e AExp)) Nat (len (compile e)))`);
    check(r.passes && r.states.includes('code-size:accepted'), `compilers, level ${k + 1}: an added defun is accepted (${r.states.join(' ')})`);
    const j = await page.evaluate(() => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'exercise' && /defun compile-ind/.test(s.cell.code)));
    await page.evaluate((j) => window.lessonView.go(j), j);
    const ok = await page.evaluate(() => window.lessonView.ready);
    const names = await page.evaluate((j) => window.lessonView.sessions[j].map((e) => e.name), j);
    check(ok && names.includes('code-size') && names.includes('append-assoc'), `level ${j + 1}'s session, checked level by level, has it (${names.length} events, ${((Date.now() - t0) / 1000).toFixed(1)} s)`);
  }

  // the lessons in pythonic: the header's button shows them so, and an
  // exercise runs as before (its results under the names provable gives)
  {
    const { k } = await open('the-method', () => window.lessonView.steps.findIndex((s) => s.cell?.kind === 'exercise' && s.cell.goal === 'app-nil'));
    await page.click('#syntax-pythonic');
    await page.waitForFunction(() => window.lessonView?.steps && document.getElementById('syntax-pythonic').getAttribute('aria-pressed') === 'true');
    await page.evaluate((k) => window.lessonView.go(k), k);
    const ok = await page.evaluate(() => window.lessonView.ready);
    const seen = await page.evaluate((k) => ({ code: window.lessonView.st[k].view.state.doc.toString(), prose: document.querySelector('.prose')?.textContent ?? '', keyword: [...document.querySelectorAll('.cm-content .cm-line span')].some((x) => x.textContent === 'thm') }), k);
    check(ok && /^thm app_nil\(/m.test(seen.code) && !/\(defthm/.test(seen.code) && seen.keyword && !/\(app /.test(seen.prose), `The Method in pythonic, level ${k + 1}: its code and prose are pythonic (${seen.code.split('\n')[0]})`);
    const start = await submit(k, null);
    check(start.phase === 'done' && !start.solved, `app_nil fails with its starting code (${start.states.join(' ')}; ${start.verdict})`);
    const bad = await submit(k, 'thm app_nil(x: List(A)):\n  app(x, nil) + 1 - 2 = x');
    const syntax = await page.evaluate((k) => window.lessonView.st[k].syntax?.message ?? null, k);
    check(!bad.solved && /need parentheses/.test(syntax ?? ''), `a cell that does not read says why, in pythonic terms (${syntax})`);
    const answer = await page.evaluate((k) => window.lessonView.shown[k].answer, k);
    const done = await submit(k, answer);
    check(/^thm app_nil/m.test(answer) && done.solved && done.states.includes('app-nil:accepted'), `and passes with its pythonic answer (${done.states.join(' ')}; ${done.verdict})`);
    const side = await page.$$eval('#thms pre.code', (ps) => ps.map((p) => p.textContent).join('\n'));
    check(side.length > 0 && !/\(=/.test(side), `the theorems beside it are shown in pythonic (${side.split('\n')[0]})`);
    await shot(page, 'pythonic');
    // back in sexpr: the progress is kept, and the cell shows the code that was run
    await page.click('#syntax-sexpr');
    await page.waitForFunction(() => window.lessonView?.steps && document.getElementById('syntax-sexpr').getAttribute('aria-pressed') === 'true');
    await page.evaluate((k) => window.lessonView.go(k), k);
    await page.evaluate(() => window.lessonView.ready);
    const back = await page.evaluate((k) => ({ code: window.lessonView.st[k].view.state.doc.toString(), solved: window.lessonView.st[k].solved }), k);
    check(back.solved && /\(defthm app-nil/.test(back.code), `in sexpr again, the level is still solved and shows that code (${back.code.split('\n')[0]})`);
  }

  // the editor links to the lessons, and back
  await page.goto(url);
  const link = await page.$eval('header a[href="lessons.html"]', (a) => a.textContent).catch(() => null);
  check(link === 'Lessons', 'the editor\'s header links to the lessons');
} finally {
  await browser.close();
}
console.log(failed ? `${failed} lessons page check(s) FAILED` : 'the lessons page runs the typed lessons');
process.exit(failed ? 1 : 0);
