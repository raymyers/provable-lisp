import { readFileSync } from 'node:fs';
const R='/Users/Apple/dev/mm0/cannon-lisp';
const { readMMB } = await import(R+'/src/mmb.js');
const { Env } = await import(R+'/src/env.js');
const { Session, runEvents } = await import(R+'/src/prover.js');
const { getLogic } = await import(R+'/src/logic/index.js');
const { readEvents } = await import(R+'/src/sexp.js');
const { preloadBooks, nodeLoader } = await import(R+'/src/books.js');
const text = readFileSync(process.argv[2], 'utf8');
const L = getLogic('acl2');
const env = new Env(readMMB(readFileSync(R+`/${L.base}.mmb`)));
const s = new Session(env, L);
await preloadBooks(s, [text], nodeLoader(R));
for (const ev of readEvents(text).events) {
  const src = text.slice(ev.start, ev.end); const t=Date.now();
  try { const out = runEvents(s, src); console.log('OK', ((Date.now()-t)/1000).toFixed(1)+'s', src.split('\n')[0], '\n  ', out.join('\n   ').slice(0, +process.env.W || 600)); }
  catch (e) { console.log('ERR', src.split('\n')[0], '\n', e.message.slice(0, 4000)); break; }
}
