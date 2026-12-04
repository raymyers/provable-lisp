// Writes the lessons the page serves, from the lessons as they are written
// (docs/lessons/typed/): node apps/web/lesson-build.mjs SRC OUT
//   OUT/NAME.md            the lesson in sexpr (its marks resolved)
//   OUT/NAME.pythonic.md   the lesson in pythonic (lesson-syntax.js)
//   OUT/index.json
// The code is converted by provable's wasm build (provable.wasm, built before this).
import { readFile, writeFile, readdir, copyFile } from 'node:fs/promises';
import { join } from 'node:path';
import { loadProvable } from './provable-wasm.js';
import { lessonIn } from './lesson-syntax.js';

const [src, out] = process.argv.slice(2);
const provable = await loadProvable(await readFile(new URL('./provable.wasm', import.meta.url)));
const convert = (text) => {
  const r = provable.convert(`#lang provable-lisp\n${text}\n`, 'pythonic');
  if (!r.ok) throw new Error(r.text.trim());
  return r.text.slice(r.text.indexOf('\n') + 1);
};
let failed = false;
for (const f of (await readdir(src)).filter((f) => f.endsWith('.md'))) {
  const md = await readFile(join(src, f), 'utf8');
  try {
    await writeFile(join(out, f), lessonIn(md, null));
    await writeFile(join(out, f.replace(/\.md$/, '.pythonic.md')), lessonIn(md, convert));
  } catch (e) { console.error(`apps/web/lesson-build.mjs: ${f}: ${e.message}`); failed = true; }
}
await copyFile(join(src, 'index.json'), join(out, 'index.json'));
process.exit(failed ? 1 : 0);
