import { readFileSync, writeFileSync } from 'node:fs';
const R='/Users/Apple/dev/mm0/cannon-lisp';
const { readMMB, writeMMB } = await import(R+'/src/mmb.js');
const { Env } = await import(R+'/src/env.js');
const { Session, runEvents } = await import(R+'/src/prover.js');
const { getLogic } = await import(R+'/src/logic/index.js');
const { readEvents } = await import(R+'/src/sexp.js');
const { preloadBooks, nodeLoader } = await import(R+'/src/books.js');
const text = readFileSync(process.argv[2], 'utf8');
const L = getLogic('acl2');
const baseMM0 = readFileSync(R+`/${L.base}.mm0`, 'utf8');
const env = new Env(readMMB(readFileSync(R+`/${L.base}.mmb`)));
const s = new Session(env, L);
await preloadBooks(s, [text], nodeLoader(R));
for (const ev of readEvents(text).events) {
  const src = text.slice(ev.start, ev.end);
  runEvents(s, src);
  if (src.startsWith(process.env.ONLY)) { const { file: f, mm0 } = env.session(baseMM0); writeFileSync(process.argv[3] + '.mmb', writeMMB(f)); writeFileSync(process.argv[3] + '.mm0', mm0); console.log('dumped'); break; }
}
