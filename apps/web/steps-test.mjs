// A proved item's details on the editor page, in headless Chromium: a click
// on rev-rev's (green) marker opens its proof steps (the induction, the
// fertilization, the generalization and the nested induction), and the MM0
// tab its statement. After an edit to a later theorem, the check is
// incremental (ADR 0005): rev-rev's form is kept, and its steps and MM0 are
// still shown, from the kept form; the edited theorem's are its new ones.
//
//   node apps/web/serve.js 8793 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/steps-test.mjs http://127.0.0.1:8793/
import { readFileSync } from 'node:fs';

let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };

const url = process.argv[2];
if (!url) {
  console.log('usage: node apps/web/steps-test.mjs URL (the editor page, served by apps/web/serve.js)');
  process.exit(2);
}
const rev = readFileSync(new URL('./examples/rev.provable', import.meta.url), 'utf8');
const later = '\n(defthm app-nil ((xs (List A))) (= (app xs nil) xs))\n';
const text1 = rev + later;
const text2 = rev + later.replace('(= (app xs nil) xs)', '(= (app nil xs) xs)');

const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
try {
  const page = await browser.newPage();
  page.on('pageerror', (e) => { console.log('page error:', e.message); failed++; });
  await page.goto(url);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  const settled = (re) => page.waitForFunction((re) => new RegExp(re).test(document.getElementById('status').textContent) && !/Edited|checking/.test(document.getElementById('status').textContent)
    && !window.provableEditor.items().items.some((e) => e.state === 'running' || e.state === 'proved'), re, { timeout: 300_000 });
  const setText = (t) => page.evaluate((t) => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: t } }); }, t);
  const clickMarker = async (name) => {
    const xy = await page.evaluate((name) => {
      const { view, items } = window.provableEditor;
      const e = items().items.find((x) => x.name === name);
      const y = view.coordsAtPos(e.from);
      const g = document.querySelector('.cm-status-gutter').getBoundingClientRect();
      return { x: g.left + g.width / 2, y: (y.top + y.bottom) / 2 };
    }, name);
    await page.mouse.click(xy.x, xy.y);
  };
  const steps = async () => {
    await page.waitForSelector('#detail:not([hidden]) .steps', { timeout: 60_000 }).catch(async (e) => {
      console.log('the panel:', await page.evaluate(() => `${document.getElementById('detail').hidden ? 'hidden' : 'shown'}: ${document.getElementById('detail-body').textContent}`));
      throw e;
    });
    return page.evaluate(() => ({
      text: document.querySelector('#detail .steps').innerText,
      bold: [...document.querySelectorAll('#detail .steps .goal')].map((g) => [g.textContent, getComputedStyle(g).fontWeight]),
      lines: document.querySelectorAll('#detail .steps .step').length,
    }));
  };
  const mm0 = async () => {
    await page.click('#detail-tab-mm0');
    await page.waitForSelector('#detail:not([hidden]) pre.mm0', { timeout: 60_000 });
    const t = await page.textContent('#detail pre.mm0');
    await page.click('#detail-tab-steps');
    return t;
  };

  // 1. rev-rev's steps and MM0
  await settled('mm0-c accepted'); // (the example the page loads first)
  await setText(text1);
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'app-nil'));
  await settled('mm0-c accepted');
  check(Object.values(await page.evaluate(() => Object.fromEntries(window.provableEditor.items().items.map((e) => [e.name, e.state])))).every((s) => s === 'accepted'), 'every item is proved and accepted');
  check(await page.isHidden('#detail'), 'the details are hidden until asked for');
  await clickMarker('rev-rev');
  const s1 = await steps();
  console.log(`rev-rev's steps: ${s1.lines} steps; ${s1.text.split('\n').length} lines`);
  check(/^proof rev-rev/.test(s1.text), 'the record of rev-rev');
  check(/induct \*1\b/.test(s1.text) && /on \(rev xs\)/.test(s1.text), 'the induction *1 on (rev xs)');
  check(/case Subgoal \*1\/1/.test(s1.text) && /ih \(\(= \(rev \(rev t\)\) t\)\)/.test(s1.text), 'its step case, with the induction hypothesis');
  check(/push \*1\.1/.test(s1.text) && /from Subgoal \*1\/1'/.test(s1.text), 'the clause pushed as *1.1 from Subgoal *1/1\'');
  check(/fertilize/.test(s1.text) && /use \(= \(rev \(rev t\)\) t\)/.test(s1.text), 'the fertilization with the induction hypothesis');
  check(/generalize \(rev t\) to rv/.test(s1.text), 'the generalization of (rev t) to rv');
  check(/induct \*1\.1/.test(s1.text) && /case Subgoal \*1\.1\/1/.test(s1.text), 'the nested induction *1.1 and its cases');
  check(/Q\.E\.D\. \*1\.1/.test(s1.text) && /Q\.E\.D\. \*1\b/.test(s1.text), 'Q.E.D. for *1.1 and *1');
  check(/summary/.test(s1.text) && /definitions \(app rev\)/.test(s1.text), 'the summary');
  const bold = new Map(s1.bold);
  check(['Subgoal *1/1', '*1.1', "Subgoal *1/1'"].every((g) => bold.has(g) && Number(bold.get(g)) >= 600), 'goal names in bold');
  const m1 = await mm0();
  check(m1.includes('theorem t_rev_rev (v_xs: obj) {w: obj}:') && m1.includes('$ holds (IMPLIES (p_List__ v_xs) (EQUAL (c_rev (c_rev v_xs)) v_xs)) $;'), "the MM0 tab shows rev-rev's statement");
  check(/t_pushed_\d+/.test(m1) && /-- proof of t_rev_rev/.test(m1), 'and the pushed clause it added, and its proof');

  // 2. an edit to the later theorem: rev-rev is kept, and so are its details
  await setText(text2);
  await settled('mm0-c accepted');
  const status = await page.textContent('#status');
  check(/\(3 of 4 forms kept\)/.test(status), `the check is incremental: ${status}`);
  // (the open panel asked again for the kept form's details; ask once more, by a click)
  await page.click('#detail-close');
  await clickMarker('rev-rev');
  const s2 = await steps();
  check(s2.text === s1.text, "rev-rev's steps after the incremental check are the same");
  const m2 = await mm0();
  check(m2 === m1, "and so is its MM0, statement and all");
  await page.click('#detail-close');
  await clickMarker('app-nil');
  const s3 = await steps();
  check(/goal Goal \(= \(app nil xs\) xs\)/.test(s3.text), "the edited theorem's steps are its new ones");
  const m3 = await mm0();
  check(m3.includes('theorem t_app_nil (v_xs: obj) {w: obj}:') && m3.includes('(EQUAL (c_app NIL v_xs) v_xs)'), "and its MM0 its new statement");
  // a def: the MM0 tab only
  await page.click('#detail-close');
  await clickMarker('app');
  await page.waitForSelector('#detail:not([hidden]) pre.mm0', { timeout: 60_000 });
  check(await page.isHidden('#detail-tab-steps') && (await page.textContent('#detail pre.mm0')).includes('def c_app (xs: obj) (ys: obj): obj ='), "a def's marker opens its MM0: its term definition");
} finally {
  await browser.close();
}
console.log(failed ? `${failed} check(s) FAILED` : 'proof steps and MM0 are shown on the page, after incremental checks too');
process.exit(failed ? 1 : 0);
