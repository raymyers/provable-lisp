#!/usr/bin/env node
// Browserless transcript tests: node test/transcript.mjs [file.lsp ...]
//
// A transcript is a sequence of top-level forms (events or terms to
// evaluate), each optionally followed by an expectation comment:
//
//   (app '(a b c) 27)
//   ;=> (A B C . 27)          the printed value (case-insensitive)
//   ;=> ok                    the event/evaluation succeeds
//   ;=> error                 the prover reports an error
//   ;=> ok  ; xfail: reason   a known failure (reported, not counted)
//
// A line `; logic: acl2` selects the logic (a transcript without one is in the Nqthm logic); `;; == Title` starts a section.
// After every successful form the whole session is re-checked by mm0-c, so
// "ok" and values both mean "accepted by the verifier".
// Exit status is 1 if any expectation that is not marked xfail fails.

import { readFileSync, readdirSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join, basename } from 'node:path';
import { readMMB, writeMMB } from '../src/mmb.js';
import { Env } from '../src/env.js';
import { Session, runEvents, ProverError } from '../src/prover.js';
import { getLogic } from '../src/logic/index.js';
import { checkMMB } from '../src/check.js';
import { readEvents, ParseError } from '../src/sexp.js';
import { preloadBooks, nodeLoader } from '../src/books.js';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const verbose = process.argv.includes('-v');
let files = process.argv.slice(2).filter((a) => !a.startsWith('-'));
if (!files.length) files = readdirSync(join(root, 'test/transcripts')).filter((f) => f.endsWith('.lsp')).map((f) => join(root, 'test/transcripts', f));

const norm = (s) => s.trim().replace(/\s+/g, ' ').toLowerCase();
let failures = 0;

for (const file of files) {
  const text = readFileSync(file, 'utf8');
  const L = getLogic(/^;\s*logic:\s*(\S+)/m.exec(text)?.[1] ?? 'nqthm');
  const baseMM0 = readFileSync(join(root, `${L.base}.mm0`), 'utf8');
  const env = new Env(readMMB(readFileSync(join(root, `${L.base}.mmb`))));
  const session = new Session(env, L);
  await preloadBooks(session, [text], nodeLoader(root));
  const { events, error } = readEvents(text);
  const counts = { pass: 0, fail: 0, xfail: 0, xpass: 0 };
  console.log(`\n${basename(file)} (${L.title} logic)`);
  let section = null;
  for (let i = 0; i < events.length; i++) {
    const ev = events[i];
    const src = text.slice(ev.start, ev.end);
    // section titles before the form, expectation after it
    const before = text.slice(i ? events[i - 1].end : 0, ev.start);
    for (const m of before.matchAll(/^;;\s*==\s*(.*)$/gm)) section = m[1].trim();
    const after = text.slice(ev.end, i + 1 < events.length ? events[i + 1].start : text.length);
    // ;=> expected [; xfail: reason | ; other comment]
    const em = /^\s*;=>\s*([^;]*?)\s*(?:;\s*(?:xfail:?\s*(.*)|.*))?$/m.exec(after);
    const expect = em?.[1] ?? null, xfail = em?.[2] ?? null;
    // run it
    let got, ok;
    try {
      const out = runEvents(session, src);
      const { file: f, mm0 } = env.session(baseMM0);
      const r = await checkMMB(writeMMB(f), mm0);
      if (!r.ok) { got = `mm0-c rejected the session: ${r.output.split("\n").slice(0,8).join(" | ")}`; ok = false; }
      else { got = out.join('\n'); ok = true; }
    } catch (e) {
      if (!(e instanceof ProverError || e instanceof ParseError)) throw e;
      got = `error: ${e.message}`;
      ok = false;
    }
    if (expect === null) { if (verbose) console.log(`  ----   ${src.split('\n')[0]}`); continue; }
    const pass = expect === 'ok' ? ok : expect === 'error' ? !ok && !got.startsWith('mm0-c') : ok && norm(got) === norm(expect);
    const tag = pass ? (xfail ? 'XPASS' : 'PASS ') : (xfail ? 'XFAIL' : 'FAIL ');
    counts[pass ? (xfail ? 'xpass' : 'pass') : (xfail ? 'xfail' : 'fail')]++;
    if (!pass && !xfail) failures++;
    const label = src.replace(/\s+/g, ' ').slice(0, 70);
    if (verbose || !pass || xfail) {
      console.log(`  ${tag}  ${label}${section ? `   [${section}]` : ''}`);
      if (!pass) console.log(`         expected: ${expect}\n         got:      ${got.split('\n')[0].slice(0, 200)}`);
      if (xfail) console.log(`         xfail:    ${xfail}`);
    } else console.log(`  ${tag}  ${label}`);
  }
  if (error) { console.log(`  FAIL   syntax error: ${error.message}`); failures++; }
  console.log(`  ${counts.pass} passed, ${counts.fail} failed, ${counts.xfail} known failures, ${counts.xpass} unexpectedly passed`);
}
process.exit(failures ? 1 : 0);
