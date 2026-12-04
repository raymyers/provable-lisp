// Run the wasm build like `provable check FILE --verdict`, in Node: the test
// that the browser build agrees with the CLI.  node apps/web/cli.mjs FILE [IMPORTS..]
import { readFile } from 'node:fs/promises';
import { basename } from 'node:path';
import { loadProvable } from './provable-wasm.js';
import { checkMMB } from './check.js';

const [file, ...more] = process.argv.slice(2);
const provable = await loadProvable(await readFile(new URL('./provable.wasm', import.meta.url)));
const files = {};
for (const f of [file, ...more]) files[basename(f)] = await readFile(f, 'utf8');
const main = basename(file);
const t0 = performance.now();
const r = provable.check(files, main, (l) => console.log(l));
const t1 = performance.now();
if (!r.mmb.length) process.exit(1);
const v = r.mmb.length ? await checkMMB(r.mmb, r.mm0) : { ok: false, output: 'no proof' };
console.log(v.ok ? `(verdict ${main} ${r.proven ? 'PROVEN' : 'OPEN'})` : `(verdict ${main} (rejected ${JSON.stringify(v.output.trim().slice(0, 300))}) OPEN)`);
console.error(`[wasm] prover ${(t1 - t0).toFixed(0)} ms, mm0-c ${(performance.now() - t1).toFixed(0)} ms, proof ${(r.mmb.length / 1024).toFixed(0)} KB`);
