// Names in the editor page, in headless Chromium: a hover on a name shows
// what it is (a def of the file with the theorems about it, a built-in
// constructor, a form), and nothing in a comment or on an item's own name
// (a proved item has no tip at all); completion comes after a pause, and offers the file's names first and
// inserts the one picked.
//
//   node apps/web/serve.js 8790 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/names-test.mjs http://127.0.0.1:8790/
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
  const text = [
    '#lang provable-lisp',
    '; app: a comment naming app',
    '(defun app ((xs (List A)) (ys (List A))) (List A)',
    '  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))',
    '',
    '(defthm app-nil ((xs (List A))) (= (app xs nil) xs))',
    '',
  ].join('\n');
  await page.evaluate((t) => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: t } }); }, text);
  // (Base's source arrives from the worker: wait for it, so Base's names are there too)
  await page.waitForFunction(() => window.provableEditor.library().some((e) => e.group === 'base'), null, { timeout: 60_000 });

  // hover the k-th occurrence of `word` (past `skip` characters): the name tip's text, or null
  const hover = async (needle, k = 0) => {
    await page.mouse.move(0, 0);
    await page.waitForTimeout(150);
    const at = await page.evaluate(([n, k]) => {
      const { view } = window.provableEditor;
      const t = view.state.doc.toString();
      let i = -1;
      for (let j = 0; j <= k; j++) i = t.indexOf(n, i + 1);
      const c = view.coordsAtPos(i + 1);
      return { x: c.left + 1, y: (c.top + c.bottom) / 2 };
    }, [needle, k]);
    await page.mouse.move(at.x, at.y);
    try {
      await page.waitForSelector('.tip-name', { timeout: 1500 });
      return await page.textContent('.tip-name');
    } catch { return null; }
  };
  const call = await hover('(app t ys)');
  check(/\(app \(xs \(List A\)\) \(ys \(List A\)\)\) → \(List A\)/.test(call ?? '') && /def · this file/.test(call ?? '') && /app-nil/.test(call ?? ''), `a def: its signature, where, the theorems about it (${call})`);
  const ctor = await hover('(cons h t)');
  check(/constructor · built in/.test(ctor ?? ''), `a built-in constructor (${ctor})`);
  const match = await hover('(match');
  check(/form · built in/.test(match ?? '') && /exhaustive/.test(match ?? ''), `a form (${match})`);
  const comment = await hover('app: a comment');
  check(comment === null, `nothing in a comment (${comment})`);
  const own = await hover('app ((xs');
  check(own === null, `nothing on an item's own name (${own})`);
  // (an item that is well is quiet: no tip on its first line or its marker)
  await page.waitForSelector('.cm-status-gutter .s-accepted, .cm-status-gutter .s-proved', { timeout: 60_000 });
  await hover('app ((xs');
  const tips = await page.$$eval('.cm-ev-tip', (es) => es.length);
  const titles = await page.$$eval('.cm-status-gutter .s-accepted, .cm-status-gutter .s-proved', (es) => es.filter((e) => e.title).length);
  check(tips === 0 && titles === 0, `a proved item has no tip (${tips} tips, ${titles} marker titles)`);

  // completion: type "(ap" in a new line and ask
  await page.mouse.move(0, 0);
  await page.evaluate(() => { const { view } = window.provableEditor; const end = view.state.doc.length; view.dispatch({ selection: { anchor: end } }); view.focus(); });
  await page.keyboard.type('(defthm app-2 ((xs (List A))) (= (ap');
  // (the list waits for a pause in typing; Ctrl-Space asks at once)
  await page.waitForTimeout(150);
  const early = await page.$$eval('.cm-tooltip-autocomplete', (es) => es.length);
  check(early === 0, `no completion list right after a key (${early})`);
  await page.keyboard.press('Control+Space');
  await page.waitForSelector('.cm-tooltip-autocomplete', { timeout: 5000 });
  const labels = await page.$$eval('.cm-tooltip-autocomplete li', (ls) => ls.map((l) => l.querySelector('.cm-completionLabel')?.textContent));
  check(labels[0] === 'app' && labels.includes('app-nil'), `completion: the file's names first (${labels.slice(0, 6).join(', ')})`);
  const info = await page.waitForSelector('.cm-completionInfo', { timeout: 3000 }).then((e) => e.textContent()).catch(() => null);
  check(/def · this file/.test(info ?? ''), `completion: the picked name's details (${info})`);
  // (CodeMirror ignores Enter for 75 ms after the list changes, against accidents)
  await page.waitForTimeout(200);
  await page.keyboard.press('Enter');
  const doc = await page.evaluate(() => window.provableEditor.view.state.doc.toString());
  const last = doc.trimEnd().split('\n').slice(-2).join('⏎');
  check(/\(= \(app\)/.test(doc), `completion inserts the name (${last})`);
} catch (e) {
  console.log('FAIL', e.message);
  failed++;
} finally {
  await browser.close();
}
console.log(failed ? `${failed} failed` : 'names in the editor work');
process.exit(failed ? 1 : 0);
