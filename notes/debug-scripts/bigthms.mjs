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
  const n0 = env.newStmts.length;
  runEvents(s, text.slice(ev.start, ev.end));
  for (const x of env.newStmts.slice(n0)) if ((x.body?.length ?? 0) > +(process.env.MIN ?? 200000)) console.log((x.body.length / 1e6).toFixed(2), 'MB', x.name ?? Object.keys(x).join(','), '  in', text.slice(ev.start, ev.end).split('\n')[0].slice(0, 50));
}
