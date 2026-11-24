#!/usr/bin/env node
// Command-line REPL: node src/cli.js [--logic nqthm|acl2] [events.events]
// Each event is turned into MM0 declarations and the whole session is
// re-checked by mm0-c (wasm) after every event.

import { readFileSync, writeFileSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
import { readMMB, writeMMB } from './mmb.js';
import { Env } from './env.js';
import { Session, runEvents, ProverError } from './prover.js';
import { getLogic } from './logic/index.js';
import { preloadBooks, nodeLoader } from './books.js';
import { checkMMB } from './check.js';
import { ParseError } from './sexp.js';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const argv = process.argv.slice(2);
let logicName = process.env.NQTHM_LOGIC;
const li = argv.indexOf('--logic');
if (li >= 0) { logicName = argv[li + 1]; argv.splice(li, 2); }
const L = getLogic(logicName);
const baseMMB = readFileSync(join(root, `${L.base}.mmb`));
const baseMM0 = readFileSync(join(root, `${L.base}.mm0`), 'utf8');
const env = new Env(readMMB(baseMMB));
const session = new Session(env, L);
const outPrefix = process.env.NQTHM_OUT;

async function check() {
  const t0 = performance.now();
  const { file, mm0 } = env.session(baseMM0);
  const mmb = writeMMB(file);
  const t1 = performance.now();
  const r = await checkMMB(mmb, mm0);
  const t2 = performance.now();
  if (outPrefix) { writeFileSync(outPrefix + '.mmb', mmb); writeFileSync(outPrefix + '.mm0', mm0); }
  return { ...r, size: mmb.length, genMs: t1 - t0, checkMs: t2 - t1 };
}

async function step(text) {
  await preloadBooks(session, [text], nodeLoader(root));
  const t0 = performance.now();
  let msgs;
  try {
    msgs = runEvents(session, text);
  } catch (e) {
    if (e instanceof ProverError || e instanceof ParseError) return console.log(`*** ${e.message}`);
    throw e;
  }
  const t1 = performance.now();
  for (const m of msgs) console.log(m);
  const r = await check();
  if (r.ok) console.log(`  [mm0-c: checked ${(r.size / 1024).toFixed(0)} KB; events ${(t1 - t0).toFixed(0)} ms, check ${r.checkMs.toFixed(0)} ms]`);
  else console.log(`*** mm0-c REJECTED the session:\n${r.output}`);
}

const file = argv[0];
if (file) {
  // run each top-level event separately so errors point at the event
  const text = readFileSync(file, 'utf8');
  const { readEvents } = await import('./sexp.js');
  const { events, error } = readEvents(text);
  for (const ev of events) {
    const src = text.slice(ev.start, ev.end);
    console.log(`> ${src.replace(/\s+/g, ' ').slice(0, 100)}`);
    await step(src);
  }
  if (error) console.log(`*** syntax error: ${error.message}`);
} else {
  const rl = createInterface({ input: process.stdin, output: process.stdout, prompt: L.prompt });
  let buf = '';
  const depth = (s) => [...s].reduce((d, ch) => d + (ch === '(' ? 1 : ch === ')' ? -1 : 0), 0);
  rl.prompt();
  for await (const line of rl) {
    buf += line + '\n';
    if (depth(buf) > 0) continue;
    if (buf.trim()) await step(buf);
    buf = '';
    rl.prompt();
  }
}
