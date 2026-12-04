// Errors in the editor: an error's :at underlines the expression it is
// about (apps/web/editor.js), first as the reading of :at in Node (apps/web/forms.js),
// then on the page in headless Chromium: the wrong branch of a match, an
// unknown function (a token), and a reading error; hovering the underline
// shows the error. Errors found while proving (in a hint) are underlined
// too, and stay on their expression when an edit above the form keeps it
// (its :at moved, apps/web/worker.js); a theorem the waterfall could not prove
// (E021) and a def whose measure is open (E030) have their names
// underlined. An error in an imported file is on its import. An error that
// names a part of its form (a constructor that clashes with another type's,
// an impl's method, an in-theory's unknown name) fails that form and is
// underlined there (lineTargets), and an import of a file the page does not
// have fails the import.
//
//   node apps/web/errors-test.mjs                  the reading only
//   node apps/web/serve.js 8794 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/errors-test.mjs http://127.0.0.1:8794/
import { errorAt, extentAt, fileItems, moveAt, movePos, importsOf, lineTargets } from './forms.js';

let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
const eq = (a, b, what) => check(JSON.stringify(a) === JSON.stringify(b), what + (JSON.stringify(a) === JSON.stringify(b) ? '' : `\n  got:      ${JSON.stringify(a)}\n  expected: ${JSON.stringify(b)}`));

// ---------------------------------------------------------------------------
// Reading :at

eq(errorAt('(error f\n  :code E003\n  "x has type Nat, but f must return Bool."\n  :at (1 25))'), { file: null, line: 1, col: 25 }, ':at (LINE COL)');
eq(errorAt('(error k :code E003 "..." :at ("lib.provable" 2 3))'), { file: 'lib.provable', line: 2, col: 3 }, ':at ("FILE" LINE COL)');
eq(errorAt('(error f :code E004 "..." :missing nil)'), null, 'no :at');
const src = '(defun f ((x Nat)) Nat\n  (+ (g x) 1))';
eq(extentAt(src, src.indexOf('(g x)')), src.indexOf('(g x)') + 5, 'the extent of a list');
eq(extentAt(src, src.indexOf('g x')), src.indexOf('g x') + 1, 'the extent of a token');
eq(extentAt('(a "b c" d)', 3), 8, 'the extent of a string');

// ---------------------------------------------------------------------------
// A kept form's :at, moved to the text after an edit that kept it (ADR 0005)

const before = '(defthm p ((x Nat))\n  (= x x)\n  :hints (("Goal" :use ((nope x)))))';
const after = ';; a comment\n\n(defthm p ((x Nat)) ; and one here\n      (= x x) :hints\n (("Goal" :use ((nope x)))))';
const line = '(error p :code E020 "defthm p: :use (nope x): .." :at (3 25))';
eq(moveAt(line, before, after), '(error p :code E020 "defthm p: :use (nope x): .." :at (5 17))', 'an :at moved with its expression');
eq(moveAt('(error p :code E020 "x" :at ("lib.provable" 3 25))', before, after), '(error p :code E020 "x" :at ("lib.provable" 3 25))', 'an :at in another file is left');
eq(moveAt(line, before, before), line, 'an :at in the same text is left');
eq(movePos('(a (b c))', '(a\n  (b   c))', 6), 10, 'a token inside a list');
eq(movePos('(a (b c))', '(a b)', 6), null, 'a path no longer there');
eq(importsOf('(import "lib/lib.provable")\n(defun f () Nat 1)'), [{ file: 'lib.provable', from: 8, to: 26 }], 'the imports of a file');

// ---------------------------------------------------------------------------
// Items (each gets a gutter marker): a defalias is one, as a deftype is

const items = fileItems('(deftype (Entry K V) (entry (key K) (val V)))\n(defalias (Map K V) (List (Entry K V)))\n(defalias Env (Map Nat Nat))').items;
eq(items.map((e) => [e.head, e.name, e.form]), [['deftype', 'Entry', 0], ['defalias', 'Map', 1], ['defalias', 'Env', 2]], 'deftype and defalias items');

// ---------------------------------------------------------------------------
// Which items a line is noted on (lineTargets): an error that names a part of
// its form, not the form, is still on the form whose check printed it

const parts = fileItems(`(deftype Color (red) (green))
(deftype Light (red) (off))
(definterface (Sz T) (size ((x T)) Nat))
(defimpl NatSz (Sz Nat) (size ((x Int)) Nat 0))
(in-theory (disable nosuch))
(import "lib.provable")`).items;
const on = (name, unit, pos) => lineTargets(parts, name, unit, pos).map(({ e, named }) => `${e.form}${named ? '' : '*'}`);
eq(on('red', 1), ['1*'], 'a constructor that clashes with another type\'s (E011, named red): on the deftype that declares it');
eq(on('NatSz.size', 3), ['3'], 'an impl\'s method (E010, named NatSz.size): on the impl');
eq(on('in-theory', 4), ['4*'], 'an (in-theory ..) (E020, named in-theory): on that form, which has no name');
eq(on('NatSz.law', 3), ['3'], 'an impl\'s law (W002): on the impl');
eq(on('Color', 1), ['0', '1*'], 'a line printed by a form that names another form\'s item: on both');
eq(on('Light', 1), ['1'], 'a form\'s own error: on it alone');
eq(on('lib.provable', null, parts[5].from + 2), ['5*'], 'a file that does not load, named by the import (E002): on the form at its :at');
eq(on('red', null), [], 'no form and no :at: nowhere');

// ---------------------------------------------------------------------------
// The page

const url = process.argv[2];
if (!url) {
  console.log(failed ? `${failed} check(s) FAILED` : 'errors are read (no page URL given)');
  process.exit(failed ? 1 : 0);
}

const applyOp = `(defun apply-op ((op (-> Nat Nat Nat)) (a (Maybe Nat)) (b (Maybe Nat))) (Maybe Nat)
  (match a
         (none none)
         ((some a2) (match b
                           (none none)
                           ((some b2) (op a2 b2))))))

(defthm t1 ((x Nat)) (= (+ x 0) x))
`;
const unknown = `(defun total ((xs (List Nat))) Nat
  (+ (lenn xs) 1))
`;
const proving = `(defun app ((xs (List A)) (ys (List A))) (List A)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))

(defthm bad-use ((xs (List A)))
  (= (app xs nil) xs)
  :hints (("Goal" :use ((nope xs)))))

(defun rv ((xs (List A)) (acc (List A))) (List A)
  (match xs (nil acc) ((cons h t) (rv t (cons h acc)))))

(defthm rv-rv ((xs (List A))) (= (rv (rv xs nil) nil) xs))

(defun range ((lo Nat) (hi Nat)) (List Nat)
  :measure (* (- hi lo) (- hi lo))
  (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))
`;
const reading = `(defun f ((x Nat)) Nat x)
(defun g () 1))
`;

const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
try {
  const page = await browser.newPage();
  page.on('pageerror', (e) => { console.log('page error:', e.message); failed++; });
  await page.goto(url);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  // (the check of the text set, done: its items are there and none is running)
  const settled = (name) => page.waitForFunction((name) => !/Edited|checking|Checking/.test(document.getElementById('status').textContent)
    && window.provableEditor.items().items.some((e) => e.name === name)
    && !window.provableEditor.items().items.some((e) => e.state === 'running'), name, { timeout: 300_000 });
  const setText = (t) => page.evaluate((t) => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: t } }); }, t);
  const underlined = () => page.$$eval('.cm-content .cm-ev-error', (es) => es.map((e) => e.textContent));
  const hover = async (text) => {
    const xy = await page.evaluate((text) => {
      const { view } = window.provableEditor;
      const r = view.coordsAtPos(view.state.doc.toString().indexOf(text) + 1);
      return { x: r.left + 2, y: (r.top + r.bottom) / 2 };
    }, text);
    await page.mouse.move(0, 0);
    await page.mouse.move(xy.x, xy.y);
    await page.waitForSelector('.cm-ev-tip', { timeout: 5000 }).catch(() => null);
    return page.$eval('.cm-ev-tip', (e) => e.textContent).catch(() => '');
  };

  // 1. the wrong branch: the branch's body underlined, the error on hover
  await setText(applyOp);
  await settled('apply-op');
  const item = await page.evaluate(() => window.provableEditor.items().items.find((e) => e.name === 'apply-op'));
  check(item.state === 'failed', 'apply-op is not checked');
  eq(await underlined(), ['(op a2 b2)'], 'the branch\'s body (op a2 b2) is underlined, and nothing else');
  const tip = await hover('(op a2 b2)');
  check(/has type Nat, but the case \(some b2\) must return \(Maybe Nat\)/.test(tip) && /Did you mean \(some \(op a2 b2\)\)\?/.test(tip), `hovering it shows the error: ${JSON.stringify(tip.slice(0, 120))}`);

  // 2. an unknown function: its name underlined
  await setText(unknown);
  await settled('total');
  eq(await underlined(), ['lenn'], 'the unknown function\'s name is underlined');
  check(/unknown function lenn\. Did you mean len\?/.test(await hover('lenn')), 'hovering it shows the error');

  // 3. the fix: no underline left
  await setText(unknown.replace('lenn', 'len'));
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'total' && e.state === 'accepted'), null, { timeout: 300_000 });
  eq(await underlined(), [], 'fixed: nothing underlined');

  // 3b. edits faster than checks (good, broken, good, .. ending good):
  // whatever order the checks' messages arrive in, no underline is left
  const fixedOp = applyOp.replace('((some b2) (op a2 b2))', '((some b2) (some (op a2 b2)))');
  for (let i = 0; i < 12; i++) {
    await setText(i % 2 ? fixedOp : applyOp);
    await page.waitForTimeout([40, 250, 700][i % 3]);
  }
  await setText(fixedOp);
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'apply-op' && e.state === 'accepted'), null, { timeout: 300_000 });
  await page.waitForTimeout(1500);
  eq(await underlined(), [], 'after edits faster than checks, ending fixed: nothing underlined');

  // 4. errors found while proving: the hint underlined; the theorem the
  // waterfall could not prove (E021) and the def whose measure is open
  // (E030) by their names
  await setText(proving);
  await settled('range');
  eq(await underlined(), ['(nope xs)', 'rv-rv', 'range'], 'the :use item, and the names of a stuck theorem and of a def with an open measure, are underlined');
  check(/expected a theorem name/.test(await hover('(nope xs)')), 'hovering the :use item shows the error');
  check(/E021/.test(await hover('rv-rv ')) , 'hovering the theorem\'s name shows that it is open');
  // 4b. a comment and blank lines above, and a line break in the form: every
  // form is kept, and the underline stays on the :use item
  await setText(';; comments\n;; above\n\n' + proving.replace('(defthm bad-use ((xs (List A)))', '(defthm bad-use ((xs (List A))) ; here\n'));
  await page.waitForFunction(() => /(\d+) of \1 forms kept/.test(document.getElementById('status').textContent), null, { timeout: 300_000 });
  eq(await underlined(), ['(nope xs)', 'rv-rv', 'range'], 'after an edit above that keeps every form, the same expressions are underlined');
  check(/expected a theorem name/.test(await hover('(nope xs)')), 'and hovering the :use item shows the error');

  // 4c. a form in error is left out: the forms before and after it are
  // checked and marked, and the console evaluates with them
  await setText('(defun inc ((n Nat)) Nat (+ n 1))\n\n(defun g ((n Nat)) Nat (+ n "x"))\n\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n\n(defthm g-pos ((n Nat)) (> (g n) 0))\n');
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.name === 'n-id' && e.state === 'accepted'), null, { timeout: 300_000 });
  const midStates = await page.evaluate(() => window.provableEditor.items().items.map((e) => `${e.name} ${e.state}`));
  eq(midStates, ['inc accepted', 'g failed', 'n-id accepted', 'g-pos failed'], 'a form in error: the forms before and after it are accepted');
  eq(await underlined(), ['"x"', 'g'], 'its error, and the use of what it would define, are underlined');
  await page.keyboard.press(`${await page.evaluate(() => /Mac|iPhone|iPad/.test(navigator.platform)) ? 'Control' : 'Alt'}+Digit3`);
  await page.fill('#query', '(inc 41)');
  await page.keyboard.press('Enter');
  await page.waitForFunction(() => window.provableEditor.console().length === 1 && window.provableEditor.console()[0].ok !== null);
  check(/42/.test(await page.textContent('#console-log .entry >> nth=0')), `the console evaluates with the forms that are accepted: ${await page.textContent('#console-log .entry >> nth=0')}`);

  // 5. a reading error: from its position to the end of the line
  await setText(reading);
  await page.waitForFunction(() => window.provableEditor.items().syntax, null, { timeout: 300_000 });
  eq(await underlined(), ['1', ')'], 'the stray ) is underlined, and the error of the form before it (g has no return type)');
  // 5b. an unclosed form, as while typing: the forms above it are checked and marked, and the console evaluates with them
  await setText('(defun inc ((n Nat)) Nat (+ n 1))\n\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n\n(defun h ((n Nat)) Nat (+ n\n');
  await page.waitForFunction(() => window.provableEditor.items().syntax && window.provableEditor.items().items.some((e) => e.name === 'n-id' && e.state === 'accepted'), null, { timeout: 300_000 });
  eq((await page.evaluate(() => window.provableEditor.items().items.map((e) => `${e.name} ${e.state}`))).slice(0, 2), ['inc accepted', 'n-id accepted'], 'above an unclosed form: the forms are accepted');
  await page.fill('#query', '(inc 1)');
  await page.keyboard.press('Enter');
  await page.waitForFunction(() => window.provableEditor.console().length === 2 && window.provableEditor.console()[1].ok !== null);
  check(/edit2/.test(await page.textContent('#console-log .entry >> nth=1')), `and the console evaluates with them: ${await page.textContent('#console-log .entry >> nth=1')}`);

  // 5. errors that name a part of a form: the form fails, where the error is
  // (a constructor clashing with another type's, an impl's method, an in-theory)
  await setText('(deftype Color (red) (green))\n(deftype Light (red) (off))\n(definterface (Sz T) (size ((x T)) Nat))\n(defimpl NatSz (Sz Nat) (size ((x Int)) Nat 0))\n(in-theory (disable nosuch))\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n');
  await page.waitForFunction(() => { const xs = window.provableEditor.items().items; return xs.some((e) => e.name === 'NatSz') && xs.some((e) => e.name === 'n-id' && e.state === 'accepted'); }, null, { timeout: 300_000 });
  eq(await page.evaluate(() => window.provableEditor.items().items.map((e) => `${e.head} ${e.name} ${e.state}`)),
    ['deftype Color accepted', 'deftype Light failed', 'definterface Sz accepted', 'defimpl NatSz failed', 'in-theory disable failed', 'defthm n-id accepted'],
    'a clashing constructor, an impl method\'s type and an in-theory\'s unknown name fail their forms');
  check((await underlined()).includes('red'), `the clashing constructor is underlined: ${JSON.stringify(await underlined())}`);
  const clashTip = await hover('red) (off)');
  check(/already defined as a constructor of Color/.test(clashTip), `hovering it shows the error: ${JSON.stringify(clashTip.slice(0, 160))}`);

  // 5b. an import of a file the page does not have: the import fails
  await setText('(import "lib.provable")\n(defthm n-id ((n Nat)) (= (+ n 0) n))\n');
  await page.waitForFunction(() => window.provableEditor.items().items.some((e) => e.head === 'import' && e.state === 'failed'), null, { timeout: 300_000 });
  check((await underlined()).some((u) => u.includes('import')), `the import is underlined: ${JSON.stringify(await underlined())}`);
} finally {
  await browser.close();
}
console.log(failed ? `${failed} check(s) FAILED` : 'errors are underlined on the page');
process.exit(failed ? 1 : 0);
