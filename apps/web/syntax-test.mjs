// The two syntaxes in the editor page (ADR 0010), in headless Chromium: the
// pythonic example is checked and marked as a sexpr file is, the Syntax
// button shows the file in the other syntax and back, and an edit in
// pythonic is checked where it is.
//
//   node apps/web/serve.js 8790 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/syntax-test.mjs http://127.0.0.1:8790/
const url = process.argv[2] ?? 'http://127.0.0.1:8000/';
const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
try {
  const page = await browser.newPage();
  page.on('pageerror', (e) => console.log('page error:', e.message));
  await page.goto(url);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  const text = () => page.evaluate(() => window.provableEditor.view.state.doc.toString());
  const status = (re) => page.waitForFunction((src) => new RegExp(src).test(document.getElementById('status').textContent), re.source, { timeout: 120_000 });
  const states = () => page.evaluate(() => window.provableEditor.items().items.map((e) => `${e.head} ${e.name} ${e.state}`).join(', '));
  const shown = (re) => page.waitForFunction((src) => new RegExp(src).test(window.provableEditor.view.state.doc.toString()), re.source, { timeout: 60_000 });

  await page.selectOption('#examples', 'examples/rev.pythonic.provable');
  await status(/mm0-c accepted/);
  const py = await text();
  check(py.startsWith('#lang provable-lisp :syntax pythonic\n') && py.includes('thm rev_rev(xs: List(A)): rev(rev(xs)) = xs'), 'the pythonic example is shown');
  check(await states() === 'defun app accepted, defun rev accepted, defthm rev-rev accepted', `its items are accepted, under the names provable gives them (${await states()})`);
  check(await page.textContent('#syntax button[aria-pressed=true]') === 'Pythonic', 'the button names the syntax');
  check(await page.$$eval('.cm-content .cm-line span', (xs) => xs.some((x) => x.textContent === 'fun')), 'its keywords are coloured');

  await page.click('#syntax button[aria-pressed=false]');
  await shown(/^#lang provable-lisp\n/);
  await status(/mm0-c accepted/);
  const sx = await text();
  check(sx.includes('(defthm rev-rev ((xs (List A)))') && sx.includes('; rev-rev needs no helper lemma'), 'the button shows it in sexpr, with its comments');
  check(await page.textContent('#syntax button[aria-pressed=true]') === 'S-expr', 'the button names sexpr then');
  check(await states() === 'defun app accepted, defun rev accepted, defthm rev-rev accepted', 'the same items are accepted');

  await page.click('#syntax button[aria-pressed=false]');
  await shown(/:syntax pythonic/);
  check(await text() === py, 'and back: the pythonic text as it was');

  // an edit in pythonic: a theorem that is false gets its mark
  await page.evaluate(() => {
    const { view } = window.provableEditor;
    const at = view.state.doc.toString().indexOf('rev(rev(xs)) = xs');
    view.dispatch({ changes: { from: at, to: at + 'rev(rev(xs))'.length, insert: 'rev(xs)' } });
  });
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'rev-rev' && e.state === 'failed'), null, { timeout: 120_000 });
  check(/defun app accepted|defun app proved/.test(await states()), `the false theorem fails and the defs above it stay (${await states()})`);
  await page.click('#syntax button[aria-pressed=false]');
  await shown(/^#lang provable-lisp\n/);
  check((await text()).includes('(= (rev xs) xs)'), 'the edited file converts');

  // a form that does not read: the forms above it are still checked
  await page.click('#syntax button[aria-pressed=false]');
  await shown(/:syntax pythonic/);
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ changes: { from: view.state.doc.length, insert: '\nfun f(x: Nat) -> Nat:\n  x + 1 - 2\n' } }); });
  await status(/together need parentheses|not proved|syntax/i).catch(() => {});
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'rev' && /accepted|proved/.test(e.state)) && window.provableEditor.items().items.some((e) => e.name === 'rev-rev' && e.state === 'failed'), null, { timeout: 120_000 });
  check(true, `the forms above a pythonic reading error keep their results (${await states()}; ${await page.textContent('#status')})`);
  await page.click('#syntax button[aria-pressed=false]');
  await status(/Not converted: \+ and - together need parentheses \(line \d+\)/);
  check(true, 'and the file is not converted while it does not read');
  await page.evaluate(() => { const { view } = window.provableEditor; const t = view.state.doc.toString(); view.dispatch({ changes: { from: t.lastIndexOf('\nfun f('), to: t.length, insert: '' } }); });
  await page.click('#syntax button[aria-pressed=false]');
  await shown(/^#lang provable-lisp\n/);

  // a file that does not read is not converted
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ changes: { from: view.state.doc.length, insert: '\n(f (g' } }); });
  await page.click('#syntax button[aria-pressed=false]');
  await status(/Not converted: unclosed \(/);
  check((await text()).endsWith('(f (g'), 'a file with a reading error stays as it is, and the status line says why');
} finally {
  await browser.close();
}
console.log(failed ? `${failed} failed` : 'syntax: the editor shows a file in both syntaxes');
process.exit(failed ? 1 : 0);
