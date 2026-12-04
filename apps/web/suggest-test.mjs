// Accepting suggestions (apps/web/suggest.js), first as text edits in Node, then
// on the editor page in headless Chromium. Opening a failed theorem's panel
// checks its suggestions in a second worker; the test waits for that, then
//   - add-comm over a MyNat without add-succ-right: the top suggestion is
//     add-succ-right, which proves and makes add-comm prove; "Add lemma" makes
//     the file prove, mm0-c accepting it;
//   - apps/web/examples/rle.provable without decode-push: likewise decode-push, and
//     Ctrl/Cmd-Z takes it back out;
//   - a theorem whose :cases hint makes it prove: shown once checked, and
//     merged into the entry for the same goal in its :hints ("Add hint").
//
//   node apps/web/suggest-test.mjs                  the text edits only
//   node apps/web/serve.js 8792 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/suggest-test.mjs http://127.0.0.1:8792/
import { readFileSync } from 'node:fs';
import { readAll } from './forms.js';
import { suggestions, addLemma, addHint, apply, checkedText } from './suggest.js';

let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
const eq = (a, b, what) => check(a === b, what + (a === b ? '' : `\n  got:      ${JSON.stringify(a)}\n  expected: ${JSON.stringify(b)}`));

// ---------------------------------------------------------------------------
// The text edits

const line = `(checkpoint decode-encode
  :goal-name "Subgoal *1/1'"
  :where ((xs (cons h t)))
  :suggest ((lemma
              (defthm decode-push
                ((h Nat) (ys (List Run)))
                (= (decode (push h ys)) (cons h (decode ys)))
                :hints (("Goal" :in-theory (enable push))))
              :tested 2000)
             (hint ("Subgoal *1/1" :cases (t)))))`;
const { goalName, list } = suggestions(line);
eq(goalName, "Subgoal *1/1'", 'a checkpoint\'s goal name');
eq(list.length, 2, 'its two suggestions');
eq(list[0].defthm, '(defthm decode-push ((h Nat) (ys (List Run)))\n  (= (decode (push h ys)) (cons h (decode ys)))\n  :hints (("Goal" :in-theory (enable push))))', 'the lemma, readably: a line for the statement and for each option');
eq(list[0].tested, 2000, 'how many tests it passed');
eq(JSON.stringify([list[1].goal, list[1].key, list[1].value, list[1].entry]), JSON.stringify(['Subgoal *1/1', ':cases', '(t)', '("Subgoal *1/1" :cases (t))']), 'the hint: its goal, key, value and entry');

{
  const c = suggestions('(checkpoint t :goal-name "Goal" :suggest ((lemma (defthm l ((n Nat)) (= n n)) :tested 2000 :checked (proves makes-theorem-prove)) (hint ("Goal" :cases (n)) :checked (makes-theorem-prove))))').list;
  eq(JSON.stringify(c.map((x) => x.checked)), JSON.stringify([['proves', 'makes-theorem-prove'], ['makes-theorem-prove']]), 'what a full check found, as words');
  eq(checkedText(c[0], 'add-comm'), 'proves, and makes add-comm prove', 'said in words');
}

const thm = '; header\n(defun f ((x Nat)) Nat x)\n(defthm t1 ((xs (List Nat))) (= xs xs))\n';
const at = thm.indexOf('(defthm');
eq(apply(thm, addLemma(thm, at, '(defthm l ((n Nat))\n  (= n n))')), '; header\n(defun f ((x Nat)) Nat x)\n(defthm l ((n Nat))\n  (= n n))\n\n(defthm t1 ((xs (List Nat))) (= xs xs))\n', 'a lemma goes before the theorem, with a blank line after it');
const hint = (t, g, k, v) => { const e = addHint(t, t.indexOf('(defthm t1'), g, k, v); return e && apply(t, e); };
eq(hint(thm, 'Goal', ':cases', '(xs)'), '; header\n(defun f ((x Nat)) Nat x)\n(defthm t1 ((xs (List Nat))) (= xs xs) :hints (("Goal" :cases (xs))))\n', 'no :hints: a new option');
const two = '(defthm t1 ((xs (List Nat)))\n  (= xs xs)) ; after\n';
eq(hint(two, 'Goal', ':cases', '(xs)'), '(defthm t1 ((xs (List Nat)))\n  (= xs xs)\n  :hints (("Goal" :cases (xs)))) ; after\n', 'no :hints, on several lines: a new line for it');
const hs = '(defthm t1 ((xs (List Nat))) (= xs xs)\n  :hints (("goal" :do-not-induct t)  ("Subgoal *1/2" :cases (a))))';
eq(hint(hs, 'Goal', ':cases', '(xs)'), '(defthm t1 ((xs (List Nat))) (= xs xs)\n  :hints (("goal" :do-not-induct t :cases (xs))  ("Subgoal *1/2" :cases (a))))', 'an entry for the goal (its name ignoring case): a new key on it');
eq(hint(hs, 'Subgoal *1/2', ':cases', '(t)'), '(defthm t1 ((xs (List Nat))) (= xs xs)\n  :hints (("goal" :do-not-induct t)  ("Subgoal *1/2" :cases (a t))))', 'the key on the entry: the items added to its own');
eq(hint(hs, 'Subgoal *1/2', ':cases', '(a)'), null, 'an item there already: no edit');
eq(hint(hs, 'Subgoal *1/1', ':use', '((:instance O.total (a x) (b h)))'), '(defthm t1 ((xs (List Nat))) (= xs xs)\n  :hints (("goal" :do-not-induct t)  ("Subgoal *1/2" :cases (a)) ("Subgoal *1/1" :use ((:instance O.total (a x) (b h))))))', 'no entry for the goal: a new entry');
const one = '(defthm t1 ((xs (List Nat))) (= xs xs) :hints (("Goal" :use (:instance l (n 1)))))';
eq(hint(one, 'Goal', ':use', '(m)'), '(defthm t1 ((xs (List Nat))) (= xs xs) :hints (("Goal" :use ((:instance l (n 1)) m))))', 'a :use of one instance becomes a list');
const mutual = '(mutual\n  (defthm t0 ((n Nat)) (= n n))\n  (defthm t1 ((n Nat)) (= n n)))';
eq(hint(mutual, 'Goal', ':cases', '(n)'), '(mutual\n  (defthm t0 ((n Nat)) (= n n))\n  (defthm t1 ((n Nat)) (= n n) :hints (("Goal" :cases (n)))))', 'a theorem of a mutual group');

// ---------------------------------------------------------------------------
// The page

const url = process.argv[2];
if (!url) {
  console.log(failed ? `${failed} check(s) FAILED` : 'the text edits accept suggestions (no page URL given)');
  process.exit(failed ? 1 : 0);
}

const rle = readFileSync(new URL('./examples/rle.provable', import.meta.url), 'utf8');
const push = readAll(rle).find((f) => f.items?.[0]?.text === 'defthm' && f.items[1].text === 'decode-push');
const noPush = rle.slice(0, push.start) + rle.slice(push.end).replace(/^\n/, '');
// (17-port-07.provable's port-stuck-report-prints-nil: its checkpoint at Goal suggests :cases (xs))
const casesFile = `(defun app ((xs (List Nat)) (ys (List Nat))) (List Nat)
  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
(defun ln ((xs (List Nat))) Nat
  (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))

(defthm p ((xs (List Nat)) (ys (List Nat))) (implies (not (= ys nil)) (>= (ln (app xs ys)) 1))
  :hints (("Goal" :do-not-induct t)))
`;

const addComm = `(deftype MyNat zero (succ (n MyNat)))
(defun add ((a MyNat) (b MyNat)) MyNat
  (match a (zero b) ((succ a-prev) (succ (add a-prev b)))))
(defthm add-comm ((a MyNat) (b MyNat)) (= (add a b) (add b a)))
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
  const settled = (re) => page.waitForFunction((re) => new RegExp(re).test(document.getElementById('status').textContent) && !/Edited|checking/.test(document.getElementById('status').textContent)
    && !window.provableEditor.items().items.some((e) => e.state === 'running' || e.state === 'proved'), re, { timeout: 300_000 });
  const setText = (t) => page.evaluate((t) => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: t } }); }, t);
  const doc = () => page.evaluate(() => window.provableEditor.view.state.doc.toString());
  const states = () => page.evaluate(() => Object.fromEntries(window.provableEditor.items().items.map((e) => [e.name, e.state])));
  // a click on the theorem's gutter marker
  const clickMarker = async (name) => {
    const xy = await page.evaluate((name) => {
      const { view, items } = window.provableEditor;
      const e = items().items.find((x) => x.name === name && x.head === 'defthm');
      const y = view.coordsAtPos(e.from);
      const g = document.querySelector('.cm-status-gutter').getBoundingClientRect();
      return { x: g.left + g.width / 2, y: (y.top + y.bottom) / 2 };
    }, name);
    await page.mouse.click(xy.x, xy.y);
  };

  const verified = (name) => page.waitForFunction((name) => { const v = window.provableEditor.verifying(); return v && v.name === name && v.phase === 'done'; }, name, { timeout: 300_000 });
  const cardsOf = () => page.$$eval('#suggest .card', (cs) => cs.map((c) => c.textContent));

  // 0. add-comm without add-succ-right: the checked top suggestion, accepted
  await setText(addComm);
  await settled('not proved');
  await clickMarker('add-comm');
  await page.waitForSelector('#suggest:not([hidden])');
  check(/Checking the suggestions/.test(await page.textContent('#suggest-body')), 'the panel shows the suggestions being checked');
  await verified('add-comm');
  const acards = await cardsOf();
  console.log(`the panel: ${await page.textContent('#suggest-title')}; ${acards.length} suggestions, checked`);
  check(/defthm add-succ-right/.test(acards[0]) && /proves, and makes add-comm prove/.test(acards[0]), `the top suggestion is add-succ-right: proves, and makes add-comm prove (${acards[0]})`);
  await page.click('#suggest .card:first-of-type button');
  await settled('mm0-c accepted');
  const s0 = await states();
  check(s0['add-succ-right'] === 'accepted' && s0['add-comm'] === 'accepted' && Object.values(s0).every((x) => x === 'accepted'), `with it, every item is proved and accepted by mm0-c: ${await page.textContent('#status')}`);
  await page.click('#suggest-close');

  // 1. rle.provable without decode-push: "Add lemma"
  await setText(noPush);
  await settled('not proved');
  check((await states())['decode-encode'] === 'failed', 'decode-encode is not proved without decode-push');
  await clickMarker('decode-encode');
  await page.waitForSelector('#suggest:not([hidden]) .card button');
  await verified('decode-encode');
  const cards = await cardsOf();
  console.log(`the panel: ${await page.textContent('#suggest-title')}; ${cards.length} suggestions`);
  check(/decode-push/.test(cards[0]) && /Add lemma/.test(cards[0]) && /proves, and makes decode-encode prove/.test(cards[0]), 'the first is the lemma decode-push, which proves and makes decode-encode prove, with an Add lemma button');
  check(!cards.some((c) => /:cases/.test(c)), 'no hint that does not make it prove');
  const before = await doc();
  await page.click('#suggest .card:first-of-type button');
  const after = await doc();
  const lemma = '(defthm decode-push ((n Nat) (xs (List Run)))\n  (= (decode (push n xs)) (cons n (decode xs)))\n  :hints (("Goal" :in-theory (enable push))))\n\n(defthm decode-encode';
  check(after.includes(lemma) && after.replace(lemma, '(defthm decode-encode') === before, 'Add lemma puts the defthm before the theorem, readably, with a blank line after it, and changes nothing else');
  check(/Added the lemma decode-push before decode-encode/.test(await page.textContent('#suggest .applied')), 'the panel says which suggestion was applied');
  await settled('mm0-c accepted');
  const s1 = await states();
  check(s1['decode-push'] === 'accepted' && s1['decode-encode'] === 'accepted', `decode-push and decode-encode are proved, and mm0-c accepts the file: ${await page.textContent('#status')}`);
  check(Object.values(s1).every((s) => s === 'accepted'), 'every item accepted');
  check(/is proved, and accepted by mm0-c/.test(await page.textContent('#suggest-body')), 'the panel says the theorem is proved now');
  // undo: one transaction
  await page.click('.cm-content');
  await page.keyboard.press(process.platform === 'darwin' ? 'Meta+z' : 'Control+z');
  check(await doc() === before, 'one undo takes the lemma back out');

  // 2. a :cases hint merged into the theorem's :hints
  await page.click('#suggest-close');
  await setText(casesFile);
  await settled('not proved');
  await clickMarker('p');
  await page.waitForSelector('#suggest:not([hidden])');
  await verified('p');
  const hcards = await cardsOf();
  check(/\("Goal" :cases \(xs\)\)/.test(hcards[0]) && /makes p prove/.test(hcards[0]) && /Add hint/.test(hcards[0]) && hcards.every((c) => /makes p prove/.test(c)), 'p\'s first checked suggestion is ("Goal" :cases (xs)), which makes p prove, with an Add hint button; each one shown makes p prove');
  await page.click('#suggest .card button');
  check((await doc()).includes(':hints (("Goal" :do-not-induct t :cases (xs)))'), 'Add hint merges :cases (xs) into the "Goal" entry of its :hints');
  check(/Added :cases \(xs\) on "Goal" to the hints of p/.test(await page.textContent('#suggest .applied')), 'the panel says which hint was added');
  await settled('mm0-c accepted');
  check((await states()).p === 'accepted', `p is proved with the hint, and mm0-c accepts it: ${await page.textContent('#status')}`);
} finally {
  await browser.close();
}
console.log(failed ? `${failed} check(s) FAILED` : 'suggestions are accepted on the page');
process.exit(failed ? 1 : 0);
