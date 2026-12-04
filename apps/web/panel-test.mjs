// The editor's side panel: Problems, Browse and Console.
//
// Without a URL, in Node: the pieces that need no page (apps/web/render.js's
// layout, apps/web/library.js's definitions and search, apps/web/report.js's one-line
// reasons, apps/web/query.js's queries). With the page's URL, in headless
// Chromium: the tabs, the items and an item's inspector, the browser of
// definitions and going to a definition from the code, and the console.
//
//   node apps/web/panel-test.mjs
//   node apps/web/serve.js 8795 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/panel-test.mjs http://127.0.0.1:8795/

import { readFileSync } from 'node:fs';
import { pretty } from './render.js';
import { declarations, library, search, rulesAbout, wordAt } from './library.js';
import { summary, bindings } from './report.js';
import { queryOf, complete, atInInput, remember } from './query.js';

let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
const eq = (a, b, what) => check(JSON.stringify(a) === JSON.stringify(b), `${what}${JSON.stringify(a) === JSON.stringify(b) ? '' : `: ${JSON.stringify(a)} is not ${JSON.stringify(b)}`}`);

// ---------------------------------------------------------------------------
// Layout of printed forms

eq(pretty('(checkpoint t :goal (= (f x) (g x)) :hyps ((p x)))', 80), '(checkpoint t :goal (= (f x) (g x)) :hyps ((p x)))', 'a form that fits stays on its line');
eq(pretty('(checkpoint thm :goal (= (length (rv t (cons head nil))) (+ 1 (length t))) :hyps ((= (length (rv t nil)) (length t))))', 60),
  '(checkpoint thm\n  :goal (= (length (rv t (cons head nil))) (+ 1 (length t)))\n  :hyps ((= (length (rv t nil)) (length t))))', 'a keyword and its value on a line each');
eq(pretty('(((length (rv t (cons head nil))) :waits-on (rv t (cons head nil)) :because (variable t)))', 40),
  '(((length (rv t (cons head nil)))\n  :waits-on (rv t (cons head nil))\n  :because (variable t)))', 'a list of lists is broken too');

// ---------------------------------------------------------------------------
// Definitions

const file = `; Append two lists.
(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(deftype Tree leaf (node (l Tree) (r Tree)))
(defalias Trees (List Tree))
(mutual
  (defun ev ((n Nat)) Bool (if (= n 0) true (od (- n 1))))
  (defun od ((n Nat)) Bool (if (= n 0) false (ev (- n 1)))))
(defthm app-nil ((xs (List A))) (= (app xs nil) xs))
(defthm app-len ((xs (List A)) (ys (List A))) (implies (= ys nil) (= (len (app xs ys)) (len xs))))`;
const ds = declarations(file);
eq(ds.map((d) => [d.kind, d.name]), [['function', 'app'], ['type', 'Tree'], ['constructor', 'leaf'], ['constructor', 'node'], ['alias', 'Trees'], ['function', 'ev'], ['function', 'od'], ['theorem', 'app-nil'], ['theorem', 'app-len']], "a file's declarations, a mutual group's members each on their own");
eq(ds[0].sig, '(app (xs (List A)) (ys (List A))) → (List A)', "a def's signature");
eq(ds[0].doc, 'Append two lists.', 'the comment above a form is its doc');
eq(ds[1].sig, 'Tree = leaf | (node (l Tree) (r Tree))', "a type's constructors");
eq(ds[3].sig, '(node (l Tree) (r Tree)) : Tree', "a constructor's fields");
eq([ds[7].of, ds[8].of], ['app', 'len'], 'the def a theorem is about: the head of its conclusion, under implies');
const base = readFileSync(new URL('../../src/lib/base.provable', import.meta.url), 'utf8');
const all = library(file, base);
check(['len', 'append', 'nth', 'Order', 'NatOrder'].every((n) => all.some((d) => d.group === 'base' && d.name === n)), "Base's defs, interface and impl are listed");
check(['Nat', 'List', 'cons', '+', 'match'].every((n) => all.some((d) => d.group === 'builtin' && d.name === n)), 'the built-in types, constructors, operators and forms are listed');
eq(search(all, 'app').map((d) => d.name).slice(0, 3), ['app', 'app-nil', 'app-len'], 'a search puts the exact name first, then names that start with it');
eq(search(all, 'List', new Set(['type'])).map((d) => d.name), ['List'], 'a search of one kind');
eq(rulesAbout(all, 'len').map((d) => d.name), ['app-len'], 'the theorems about a def');
eq([wordAt('(app xs ys)', 3), wordAt('(app xs ys)', 0), wordAt('(app  ys)', 5)], ['app', null, null], 'the name at a position');

// ---------------------------------------------------------------------------
// One-line reasons

eq(summary({ lines: ['(false p :counterexample ((xs (list 0)) (ys (list 1))))'] }), 'false: xs = (list 0), ys = (list 1)', 'a counterexample');
eq(summary({ lines: ['(open p :code E021)', '(checkpoint p :goal-name "Goal" :goal (= (f x) x))', '(checkpoint p :goal-name "Subgoal *1/2\'" :goal (= (f (g x)) x))'] }), "stuck at Subgoal *1/2': (= (f (g x)) x)", 'a stuck theorem: its last key checkpoint');
eq(summary({ lines: ['(error f :code E002 "unknown function lenn" :at (3 4))'] }), 'E002 · unknown function lenn', 'an error');
eq(summary({ lines: ['(proven p :uses (a b))'] }), 'proved, using a, b', 'the rules a proof used');
eq(bindings('((xs (list 0 1)) (n 3))'), [['xs', '(list 0 1)'], ['n', '3']], "a counterexample's values");

// ---------------------------------------------------------------------------
// Queries

eq(queryOf('(rev (list 1 2))'), { query: '(eval (rev (list 1 2)))', mode: 'eval' }, 'an expression runs in the mode, eval');
eq(queryOf('(test (= (rev (rev xs)) xs))', 'eval'), { query: '(test (= (rev (rev xs)) xs))', mode: 'test' }, 'a query written out runs as written');
eq(queryOf('app', 'rules'), { query: '(rules app)', mode: 'rules' }, 'a name in rules mode');
eq(queryOf('(rev').incomplete, true, 'an unclosed list is incomplete');
eq([complete('(rev (list 1'), complete('(rev (list 1))')], [false, true], 'Enter runs only a complete query');
eq(atInInput({ line: 1, col: 12 }, '(rev 1)', '(eval (rev 1))'), { line: 1, col: 6 }, "an error's position in what was typed");
eq(remember(['a', 'b', 'c'], 'a'), ['b', 'c', 'a'], 'the history keeps an input once, newest last');

const url = process.argv[2];
if (!url) {
  console.log(failed ? `${failed} check(s) FAILED` : 'the panel\'s pieces work (no page URL given)');
  process.exit(failed ? 1 : 0);
}

// ---------------------------------------------------------------------------
// The page

const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
try {
  const page = await browser.newPage({ viewport: { width: 1300, height: 860 } });
  page.on('pageerror', (e) => { console.log('page error:', e.message); failed++; });
  await page.goto(url);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  const settled = () => page.waitForFunction(() => !/Edited|checking|Checking/.test(document.getElementById('status').textContent)
    && window.provableEditor.items().items.length && !window.provableEditor.items().items.some((e) => e.state === 'running' || e.state === 'proved'), null, { timeout: 300_000 });
  await page.selectOption('#examples', 'examples/broken.provable');
  await settled();

  // Problems: every item, with why the failed ones failed; a click opens the inspector
  const rows = await page.$$eval('#items-list .item', (rs) => rs.map((r) => r.textContent));
  check(rows.length === 2, `the Problems tab lists the file's 2 problems, and nothing proved (${rows.length})`);
  check(rows.some((r) => /app-comm.*false: xs = \(list 0\), ys = \(list 1\)/.test(r)), 'a false theorem says its counterexample');
  check(rows.some((r) => /length-rv-nil.*stuck at Subgoal \*1\/1'/.test(r)), 'a stuck theorem says where it stopped');
  check((await page.textContent('#problems-count')) === '2', 'the tab counts the 2 problems');
  check((await page.$$('#items-list button.item')).length === 2, 'each row is a button (the keyboard reaches it)');
  const mac = await page.evaluate(() => /Mac|iPhone|iPad/.test(navigator.platform));
  const tabKey = (k) => page.keyboard.press(`${mac ? 'Control' : 'Alt'}+Digit${k}`);
  await page.waitForFunction(() => /^Checked: 0 of 2 theorems proved, 2 problems\./.test(document.getElementById('announce').textContent), null, { timeout: 60_000 }).catch(() => {});
  check(/^Checked: 0 of 2 theorems proved, 2 problems\./.test(await page.textContent('#announce')), `the finished check is said to a screen reader: ${await page.textContent('#announce')}`);
  check(/^\s*verified\s*$/.test(await page.textContent('#verified')), 'the header says that the file is verified');
  await page.focus('#items-list button.item:has-text("length-rv-nil")');
  await page.keyboard.press('Enter');
  await page.waitForSelector('#inspector:not([hidden])');
  const rep = await page.textContent('#inspector-report');
  check(/Stuck at Subgoal \*1\/1'/.test(rep) && /can’t open: t is unknown/.test(rep), `the inspector says where it is stuck, and on what: ${rep.slice(0, 160)}`);
  check(await page.evaluate(() => document.activeElement.id === 'inspector-back'), 'Enter on a row opens it, and the focus follows into the inspector');
  check((await page.$$('#inspector-more-body .report.r-checkpoint')).length === 2, 'the checkpoints as printed are under Details');
  const sel = await page.evaluate(() => { const { view } = window.provableEditor; return view.state.doc.lineAt(view.state.selection.main.head).text; });
  check(/defthm length-rv-nil/.test(sel), 'the code shows the item opened');
  await page.waitForSelector('#suggest:not([hidden]) .card button', { timeout: 300_000 });
  check((await page.$$('#suggest .card')).length > 0, 'its suggestions are in the inspector');
  await page.keyboard.press('Escape');
  check(await page.isVisible('#items-list') && await page.evaluate(() => document.activeElement.dataset.key === 'defthm length-rv-nil'), 'Esc goes back to the list, to the row');
  check(!(await page.$('#summary')) && !(await page.$('#pane-problems button:text-is("All 5")')), 'no All / Problems switch: the tab lists the problems');

  // F8 in the code: the next problem, opened and said
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ selection: { anchor: 0 } }); view.focus(); });
  await page.keyboard.press('F8');
  const f8 = await page.evaluate(() => { const { view } = window.provableEditor; return view.state.doc.lineAt(view.state.selection.main.head).text; });
  check(/defthm app-comm/.test(f8) && /app-comm: false/.test(await page.textContent('#announce')), `F8 moves to the first problem and says it (${await page.textContent('#announce')})`);
  await page.keyboard.press('F8');
  check(/length-rv-nil/.test(await page.evaluate(() => window.provableEditor.selected()?.name)), 'F8 again: the next one');

  // the tabs: one Tab stop, arrows move between them
  await page.focus('#tab-problems');
  await page.keyboard.press('ArrowRight');
  check(await page.isVisible('#pane-browse') && await page.evaluate(() => document.activeElement.id === 'tab-browse'), 'ArrowRight on a tab moves to the next tab');
  check((await page.$$eval('[role=tab]', (ts) => ts.filter((t) => t.tabIndex === 0).length)) === 1, 'only the selected tab is a Tab stop');
  await page.keyboard.press('ArrowLeft');

  // the panel's width from the keyboard
  const w0 = await page.evaluate(() => document.getElementById('side').getBoundingClientRect().width);
  await page.focus('#resize');
  await page.keyboard.press('ArrowLeft');
  const w1 = await page.evaluate(() => document.getElementById('side').getBoundingClientRect().width);
  check(w1 > w0 && (await page.getAttribute('#resize', 'aria-valuenow')) === String(Math.round(w1)), `ArrowLeft on the edge widens the panel (${w0} → ${w1})`);

  // Browse: search, a def's rules, going to it
  await tabKey(2);
  check(await page.isVisible('#pane-browse') && !(await page.isVisible('#pane-problems')), 'Ctrl-2 (Mac) or Alt-2 shows Browse in place of Problems');
  const groups = await page.$$eval('#browse-list .group > summary', (s) => s.map((x) => x.textContent));
  check(groups.length === 3 && /This file/.test(groups[0]) && /Base/.test(groups[1]) && /Built in/.test(groups[2]), `the file's, Base's and the built-in definitions (${groups.join('; ')})`);
  await page.fill('#browse-q', 'length');
  await page.waitForTimeout(100);
  const names = await page.$$eval('#browse-list .def .name', (ns) => ns.map((n) => n.textContent));
  check(names[0] === 'length' && names.includes('length-rv-nil'), `a search finds length first (${names.join(' ')})`);
  await page.click('#browse-list .def .line >> nth=0');
  check(/Rules about it:\s*length-rv-nil/.test(await page.textContent('#browse-list .def.open')), "an open def lists the theorems about it");
  check(await page.getAttribute('#browse-list .def.open > .line', 'aria-expanded') === 'true', 'an entry is a button that says it is expanded');
  await page.click('#browse-list .def.open button:has-text("Go to")');
  const at = await page.evaluate(() => { const { view } = window.provableEditor; return view.state.doc.lineAt(view.state.selection.main.head).text; });
  check(/defun length/.test(at), 'Go to puts the cursor on the def');

  // F12 on a name in the code: Base's `len` opens in Browse; a file def is gone to
  await page.evaluate(() => {
    const { view } = window.provableEditor;
    const t = view.state.doc.toString();
    view.dispatch({ changes: { from: t.length, insert: '\n(defun two ((xs (List Nat))) Nat (+ (len xs) (length xs)))\n' } });
  });
  await settled();
  const put = (word) => page.evaluate((w) => { const { view } = window.provableEditor; const p = view.state.doc.toString().lastIndexOf(w) + 1; view.dispatch({ selection: { anchor: p } }); view.focus(); }, word);
  await put('(len xs)');
  await page.keyboard.press('F12');
  await page.waitForSelector('#browse-list .def.open');
  check(/len/.test(await page.textContent('#browse-list .def.open .name')) && (await page.inputValue('#browse-q')) === 'len', "F12 on Base's len opens it in Browse");
  await put('(length xs)))');
  await page.keyboard.press('F12');
  const at2 = await page.evaluate(() => { const { view } = window.provableEditor; return view.state.doc.lineAt(view.state.selection.main.head).text; });
  check(/defun length/.test(at2), "F12 on the file's length goes to its def");

  // Console: an expression, an error with its place, a test, the history, Ctrl/Cmd-E
  await tabKey(3);
  await page.fill('#query', '(rv (list 1 2 3) nil)');
  await page.keyboard.press('Enter');
  await page.waitForFunction(() => window.provableEditor.console().length === 1 && window.provableEditor.console()[0].ok !== null);
  check(/\(list 3 2 1\)/.test(await page.textContent('#console-log .entry >> nth=0')), 'an expression is evaluated: (list 3 2 1)');
  await page.fill('#query', '(length 1)');
  await page.keyboard.press('Enter');
  await page.waitForFunction(() => window.provableEditor.console().length === 2 && window.provableEditor.console()[1].ok !== null);
  check(/E003/.test(await page.textContent('#console-log .entry >> nth=1')) && (await page.textContent('#console-log .entry >> nth=1 >> .err')) === '1', "an error names its code and underlines the 1 in what was typed");
  await page.click('#console-modes button:has-text("test")');
  await page.fill('#query', '(= (app xs ys) (app ys xs))');
  await page.keyboard.press('Enter');
  await page.waitForFunction(() => window.provableEditor.console().length === 3 && window.provableEditor.console()[2].ok !== null);
  check(/Fails.*counterexample/s.test(await page.textContent('#console-log .entry >> nth=2')), 'a test in test mode shows its counterexample');
  await page.click('#query');
  await page.keyboard.press('ArrowUp');
  check((await page.inputValue('#query')) === '(= (app xs ys) (app ys xs))', '↑ recalls the last query');
  await page.fill('#query', '(rv (list 1');
  await page.keyboard.press('Enter');
  check((await page.inputValue('#query')).includes('\n') && (await page.evaluate(() => window.provableEditor.console().length)) === 3, 'Enter in an open list is a new line');
  await page.fill('#query', '');
  await page.click('#console-modes button:has-text("eval")');
  await page.evaluate(() => { const { view } = window.provableEditor; const t = view.state.doc.toString(); const p = t.indexOf('(rv xs nil)'); view.dispatch({ selection: { anchor: p, head: p + '(rv xs nil)'.length } }); view.focus(); });
  await page.keyboard.press('ControlOrMeta+e');
  await page.waitForFunction(() => window.provableEditor.console().length === 4 && window.provableEditor.console()[3].ok !== null);
  const last = await page.evaluate(() => window.provableEditor.console()[3]);
  check(last.input === '(rv xs nil)' && last.query === '(eval (rv xs nil))', 'Ctrl/Cmd-E runs the selection from the code');

  // Tab in the code: indents the selected lines, Shift-Tab takes it back; Esc, then Tab, leaves
  const lines2 = () => page.evaluate(() => { const d = window.provableEditor.view.state.doc; return [d.line(1).text, d.line(2).text]; });
  const before2 = await lines2();
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ selection: { anchor: 0, head: view.state.doc.line(2).to } }); view.focus(); });
  await page.keyboard.press('Tab');
  const tabbed = await lines2();
  check(tabbed[0] === '  ' + before2[0] && tabbed[1] === '  ' + before2[1] && await page.evaluate(() => !!document.activeElement.closest('.cm-editor')), 'Tab indents the selected lines, and the focus stays in the code');
  await page.keyboard.press('Shift+Tab');
  check(JSON.stringify(await lines2()) === JSON.stringify(before2), 'Shift-Tab takes the indent back');
  await page.keyboard.press('Escape');
  await page.keyboard.press('Tab');
  check(await page.evaluate(() => !document.activeElement.closest('.cm-editor')) && JSON.stringify(await lines2()) === JSON.stringify(before2), 'Esc, then Tab, leaves the code without indenting');

  // Browse marks only problems; an opened item that a paste removes leaves the inspector
  await tabKey(2);
  await page.fill('#browse-q', '');
  await page.waitForTimeout(100);
  check((await page.$$('#browse-list .dot.s-accepted')).length === 0 && (await page.$$('#browse-list .dot.s-failed')).length === 2, 'Browse marks the 2 problems, and no proved item');
  await page.click('#tab-problems');
  if (await page.isVisible('#inspector')) await page.click('#inspector-back');
  await page.click('#items-list .item:has-text("length-rv-nil")');
  await page.waitForSelector('#inspector:not([hidden])');
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: '(defun one () Nat 1)\n' } }); });
  await settled();
  check(await page.isHidden('#inspector') && !(await page.textContent('#pane-problems')).includes('no longer in the file') && /No problems\./.test(await page.textContent('#items-list')), 'after a paste of a clean file, the inspector gives way to "No problems."');
  await page.click('#tab-console');

  // a theorem that proves with a warning is listed, with the warning; the badge is not red
  await page.evaluate(() => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: '(defthm len-cons-any ((y Nat) (z Nat) (xs (List Nat)))\n  (= (len (cons y xs)) (len (cons z xs))))\n' } }); });
  await settled();
  await page.click('#tab-problems');
  const wrows = await page.$$eval('#items-list .item', (rs) => rs.map((r) => r.textContent));
  check(wrows.length === 1 && /len-cons-any.*warning W003/.test(wrows[0]) && (await page.$$('#items-list .dot.s-warn')).length === 1, `a theorem proved with a warning is listed, with it: ${JSON.stringify(wrows)}`);
  check((await page.textContent('#problems-count')) === '1' && await page.$eval('#problems-count', (b) => b.classList.contains('warn')), 'the badge counts the warning, and is not red');
  await page.click('#items-list .item');
  check(/Warning/.test(await page.textContent('#inspector-report')) && /W003/.test(await page.textContent('#inspector-report')), 'its inspector shows the warning');
  await page.click('#inspector-back');
  await page.click('#tab-console');

  // the panel hides and comes back; the tab is kept across a reload
  await page.click('#toggle-side');
  check(!(await page.isVisible('#side')), 'the panel hides');
  await tabKey(0);
  check(await page.isVisible('#side'), 'Ctrl-0 (Mac) or Alt-0 shows it again');
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  check(await page.isVisible('#pane-console') && (await page.$$('#console-log .entry')).length === 4, 'after a reload: the Console tab, with its entries');
} finally {
  await browser.close();
}
console.log(failed ? `${failed} check(s) FAILED` : 'the panel works');
process.exit(failed ? 1 : 0);
