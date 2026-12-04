// A rule that loops, in the editor page in headless Chromium. In the browser
// the stack is far smaller than provable's on the command line, so the prover
// runs out of it before its step limit stops the loop. The theorem being
// checked must then fail with that reason and the status say the check
// stopped; it used to stay "checking" (pending) for good.
//
//   node apps/web/serve.js 8790 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/loop-test.mjs http://127.0.0.1:8790/
const url = process.argv[2] ?? 'http://127.0.0.1:8000/';
const { chromium } = await import(process.env.PLAYWRIGHT ?? 'playwright');
const browser = await chromium.launch(process.env.CHROMIUM ? { executablePath: process.env.CHROMIUM } : {});
let failed = 0;
const check = (ok, what) => { console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`); if (!ok) failed++; };
try {
  const page = await browser.newPage();
  await page.goto(url);
  await page.evaluate(() => localStorage.clear());
  await page.reload();
  await page.waitForFunction(() => window.provableEditor);
  const text = [
    '(defun f ((n Nat)) Nat (+ n 1))',
    '(defun g ((n Nat)) Nat (+ n 1))',
    '(defthm fg ((n Nat)) (= (f n) (g n)))',
    '(defthm gf ((n Nat)) (= (g n) (f n)))',
    '(in-theory (disable f g))',
    '(defthm uses ((n Nat)) (= (f (+ n 1)) (g (+ 1 n))))',
    '(defthm after ((n Nat)) (= (+ n 0) n))',
  ].join('\n');
  await page.evaluate((t) => { const { view } = window.provableEditor; view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: t } }); }, text);
  // (until this text's check is over: uses is decided and nothing is running)
  await page.waitForFunction(() => {
    const items = window.provableEditor.items().items;
    const u = items.find((e) => e.name === 'uses');
    return u && !['running', 'pending'].includes(u.state) && !items.some((e) => e.state === 'running');
  }, null, { timeout: 60_000 });
  await page.waitForTimeout(300);
  const status = await page.textContent('#status');
  const items = await page.evaluate(() => window.provableEditor.items().items.map((e) => ({ name: e.name, state: e.state, lines: e.lines })));
  const uses = items.find((e) => e.name === 'uses');
  const after = items.find((e) => e.name === 'after');
  if (/^stopped/.test(status)) {
    check(uses?.state === 'failed' && /ran out of stack/.test(uses.lines.join(' ')), `the looping theorem failed, with the reason (${uses?.state}: ${uses?.lines?.[0]})`);
    check(/a rule probably loops/.test(status) && /1 items below it not checked/.test(status), `the status says the check stopped (${status})`);
    check(after?.state === 'pending', `what is below it is not checked (${after?.state})`);
  } else {
    // (a browser with a stack big enough: the prover's own limit stops the loop)
    check(uses?.state === 'failed' && after?.state !== 'pending', `the prover's step limit stopped the loop (${status})`);
  }
} catch (e) {
  console.log('FAIL', e.message);
  failed++;
} finally {
  await browser.close();
}
console.log(failed ? `${failed} failed` : 'a looping rule stops the check with a reason');
process.exit(failed ? 1 : 0);
