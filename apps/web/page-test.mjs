// The editor page in headless Chromium: load an example, wait for mm0-c to
// accept it, edit near the bottom, and check that the items above keep their
// accepted markers throughout the re-check (they are not checked again) and
// that the status line says what was kept. Then a comment-only edit, which
// keeps every form.
//
//   node apps/web/serve.js 8790 &
//   PLAYWRIGHT=.../playwright/index.mjs CHROMIUM=.../Chromium node apps/web/page-test.mjs http://127.0.0.1:8790/ [EXAMPLE]
//
// EXAMPLE is a value of the example menu (default examples/store-types.provable).
const url = process.argv[2] ?? 'http://127.0.0.1:8000/';
const example = process.argv[3] ?? 'examples/store-types.provable';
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
  await page.selectOption('#examples', example);
  const accepted = () => page.waitForFunction(() => /mm0-c accepted/.test(document.getElementById('status').textContent), null, { timeout: 300_000 });
  await accepted();
  const states = () => page.evaluate(() => window.provableEditor.items().items.map((e) => ({ name: e.name, head: e.head, form: e.form, state: e.state })));
  const first = await states();
  console.log(`loaded ${example}: ${first.length} items; status: ${await page.textContent('#status')}`);
  check(first.every((e) => e.state === 'accepted'), 'every item accepted after the first check');
  const dots = await page.$$eval('.cm-status-gutter .dot.s-accepted', (d) => d.length);
  check(dots > 0, `the gutter shows accepted markers (${dots})`);

  // edit the last theorem's statement: (and BODY true)
  const t0 = Date.now();
  const lastForm = await page.evaluate(async () => {
    const { readAll } = await import('./forms.js');
    const { view } = window.provableEditor;
    const forms = readAll(view.state.doc.toString());
    const k = forms.findLastIndex((f) => f.kind === 'list' && f.items[0]?.text === 'defthm');
    const body = forms[k].items[3];
    view.dispatch({ changes: [{ from: body.start, insert: '(and ' }, { from: body.end, insert: ' true)' }] });
    return k;
  });
  const above = first.filter((e) => e.form < lastForm).map((e) => e.name);
  // sample the markers while it re-checks: the items above never leave "accepted"
  let left = new Set(), samples = 0, sawRunning = false;
  for (;;) {
    const s = await states();
    samples++;
    for (const e of s) if (above.includes(e.name) && e.state !== 'accepted') left.add(`${e.name}:${e.state}`);
    if (s.some((e) => e.state === 'running')) sawRunning = true;
    const st = await page.textContent('#status');
    if (/mm0-c accepted|REJECTED|not proved/.test(st) && !s.some((e) => e.state === 'running' || e.state === 'proved')) break;
    if (Date.now() - t0 > 300_000) { check(false, 'the re-check finished'); break; }
    await page.waitForTimeout(25);
  }
  const status = await page.textContent('#status');
  console.log(`after the edit (${((Date.now() - t0) / 1000).toFixed(1)} s, ${samples} samples): ${status}`);
  check(left.size === 0, `the ${above.length} items above the edit kept their accepted markers${left.size ? ': ' + [...left].join(' ') : ''}`);
  const m = /\((\d+) of (\d+) forms kept\)/.exec(status);
  check(m && Number(m[1]) === lastForm, `the status line says the forms above were kept (${m?.[0]}, edited form ${lastForm})`);
  check(/theorems proved/.test(status) && /mm0-c accepted the proof/.test(status), 'the status line has the theorems proved and mm0-c\'s verdict');

  // a comment-only edit near the top keeps every form
  await page.evaluate(() => {
    const { view, items } = window.provableEditor;
    const e = items().items[1];
    view.dispatch({ changes: [{ from: e.from, insert: ';; a comment\n' }] });
  });
  await page.waitForFunction(() => /forms kept/.test(document.getElementById('status').textContent) && /mm0-c accepted/.test(document.getElementById('status').textContent) && !/Edited/.test(document.getElementById('status').textContent), null, { timeout: 60_000 });
  const st2 = await page.textContent('#status');
  const m2 = /\((\d+) of (\d+) forms kept\)/.exec(st2);
  console.log(`after a comment edit: ${st2}`);
  check(m2 && m2[1] === m2[2], 'a comment-only edit keeps every form');
  check((await states()).every((e) => e.state === 'accepted'), 'every item accepted after the comment edit');

  // an edit while a check runs: the first theorem changed, then (while the
  // forms after it are checked) the last one; the second takes effect at the
  // next form boundary, and the check ends with every item accepted
  const wrap = (which) => page.evaluate(async (which) => {
    const { readAll } = await import('./forms.js');
    const { view } = window.provableEditor;
    const forms = readAll(view.state.doc.toString());
    const thm = (f) => f.kind === 'list' && f.items[0]?.text === 'defthm';
    const k = which === 'first' ? forms.findIndex(thm) : forms.findLastIndex(thm);
    const body = forms[k].items[3];
    view.dispatch({ changes: [{ from: body.start, insert: '(and ' }, { from: body.end, insert: ' true)' }] });
    return k;
  }, which);
  const k1 = await wrap('first');
  await page.waitForFunction(() => /checking…/.test(document.getElementById('status').textContent), null, { timeout: 60_000 });
  await page.waitForTimeout(500);
  await wrap('last');
  await page.waitForFunction(() => /mm0-c accepted|REJECTED/.test(document.getElementById('status').textContent) && !window.provableEditor.items().items.some((e) => e.state === 'running' || e.state === 'proved'), null, { timeout: 300_000 });
  const st3 = await page.textContent('#status');
  console.log(`after an edit during a check (first theorem: form ${k1}): ${st3}`);
  check((await states()).every((e) => e.state === 'accepted'), 'every item accepted after an edit during a check');
  const m3 = /\((\d+) of (\d+) forms kept\)/.exec(st3);
  check(m3 && Number(m3[1]) >= k1, `the second edit kept what the first check had done (${m3?.[0]})`);
} finally {
  await browser.close();
}
console.log(failed ? `${failed} page check(s) FAILED` : 'the page keeps the items above an edit');
process.exit(failed ? 1 : 0);
