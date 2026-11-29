// The wasm build of canon (rust/src/web.rs), for a Web Worker or Node.
//   const canon = await loadCanon(bytes);
//   canon.check({'main.canon': text, ...}, 'main.canon', line => ...)
//     -> {proven, mmb: Uint8Array, mm0: string}
//   canon.ask(files, main, '(eval (f 3))', line => ...)
// The proof is checked by mm0-c's own wasm build (check.js), not here.

// `src` is the module's bytes or a compiled WebAssembly.Module.
export async function loadCanon(src) {
  let mem;
  const dec = new TextDecoder();
  let sink = () => {};
  const imports = {
    canon: {
      emit: (p, n) => sink(dec.decode(new Uint8Array(mem.buffer, p, n))),
      now_ms: () => performance.now(),
    },
  };
  const instance = src instanceof WebAssembly.Module
    ? await WebAssembly.instantiate(src, imports)
    : (await WebAssembly.instantiate(src, imports)).instance;
  const x = instance.exports;
  mem = x.memory;
  const enc = new TextEncoder();
  const put = (bytes) => {
    const p = x.canon_alloc(bytes.length);
    new Uint8Array(mem.buffer, p, bytes.length).set(bytes);
    return [p, bytes.length];
  };
  const pack = (files, main) => {
    const names = [main, ...Object.keys(files).filter((n) => n !== main)];
    return enc.encode(names.map((n) => `${n}\0${files[n]}`).join('\0'));
  };
  const result = (k) => new Uint8Array(mem.buffer, x.canon_result_ptr(k), x.canon_result_len(k)).slice();
  return {
    check(files, main, onLine) {
      sink = onLine;
      const [p, n] = put(pack(files, main));
      try {
        const proven = x.canon_check(p, n) === 1;
        return { proven, mmb: result(0), mm0: dec.decode(result(1)) };
      } finally { x.canon_free(p, n); }
    },
    ask(files, main, query, onLine) {
      sink = onLine;
      const [p, n] = put(pack(files, main));
      const [q, m] = put(enc.encode(query));
      try { return x.canon_ask(p, n, q, m) === 1; } finally { x.canon_free(p, n); x.canon_free(q, m); }
    },
  };
}
