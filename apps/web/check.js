// Run the wasm build of mm0-c on in-memory .mmb / .mm0 data.
// Works in Node and in the browser (the module is an emscripten ES6 module).

// (wasm/: mm0-c's wasm build, written here by the root build.sh)
import createMM0C from './wasm/mm0c-web.mjs';

/** Returns {ok, output}. A fresh module instance is used for each check,
 *  since mm0-c reports failure by exiting. */
export async function checkMMB(mmb, mm0Text, opts = {}) {
  const mm0 = new TextEncoder().encode(mm0Text);
  let pos = 0, output = '';
  const M = await createMM0C({
    stdin: () => (pos < mm0.length ? mm0[pos++] : null),
    print: (s) => { output += s + '\n'; },
    printErr: (s) => { output += s + '\n'; },
    ...opts,
  });
  M.FS.writeFile('/session.mmb', mmb);
  let code;
  try { code = M.callMain(['/session.mmb']); } catch (e) { code = e?.status ?? 1; }
  return { ok: code === 0 && !/error|failure/i.test(output), code, output };
}
