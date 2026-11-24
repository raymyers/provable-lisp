import { readFileSync } from 'node:fs';
const R='/Users/Apple/dev/mm0/cannon-lisp';
const { readMMB, writeMMB } = await import(R+'/src/mmb.js');
const { Env } = await import(R+'/src/env.js');
const { Session, runEvents } = await import(R+'/src/prover.js');
const { getLogic } = await import(R+'/src/logic/index.js');
const { readEvents } = await import(R+'/src/sexp.js');
const { preloadBooks, nodeLoader } = await import(R+'/src/books.js');
const { checkMMB } = await import(R+'/src/check.js');
const text = readFileSync(process.argv[2], 'utf8');
const L = getLogic('acl2');
const baseMM0 = readFileSync(R+`/${L.base}.mm0`, 'utf8');
const env = new Env(readMMB(readFileSync(R+`/${L.base}.mmb`)));
const s = new Session(env, L);
await preloadBooks(s, [text], nodeLoader(R));
const mb = () => (process.memoryUsage().heapUsed / 1e6).toFixed(0);
for (const ev of readEvents(text).events) {
  const src = text.slice(ev.start, ev.end); let t = Date.now();
  runEvents(s, src); const tp = Date.now() - t; const h1 = mb();
  t = Date.now(); let ok = '-';
  if (process.env.CHECK && (!process.env.ONLY || src.startsWith(process.env.ONLY))) { const { file: f, mm0 } = env.session(baseMM0); const r = await checkMMB(writeMMB(f), mm0); ok = r.ok; }
  globalThis.gc?.();
  console.log(src.split('\n')[0].slice(0, 50).padEnd(50), 'prove', tp, 'heap', h1, 'check', Date.now() - t, ok, 'heap after gc', mb());
}
