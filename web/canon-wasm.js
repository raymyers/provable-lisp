// The wasm build of canon (rust/src/web.rs), for a Web Worker or Node.
//   const canon = await loadCanon(bytes);
//   canon.check({'main.canon': text, ...}, 'main.canon', line => ...)
//     -> {proven, mmb: Uint8Array, mm0: string}
//   canon.ask(files, main, '(eval (f 3))', line => ...)
// The incremental check (one instance kept across edits):
//   canon.update(files, main) -> {kept, units}   (top-level forms kept, of all)
//   canon.step() -> null | {printed: [line], status: [line]}   (one form)
//   canon.finish() -> {proven, lines, mmb, mm0}
//   canon.steps(name), canon.mm0(name) -> text | null   (an item of a form checked so far)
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
  // (a call on a name that emits one text, or returns 0)
  const named = (f, name) => {
    let out = null;
    sink = (l) => { out = l; };
    const [p, n] = put(enc.encode(name));
    try { return f(p, n) === 1 ? out : null; } finally { x.canon_free(p, n); }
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
    update(files, main) {
      const [p, n] = put(pack(files, main));
      try {
        const kept = x.canon_update(p, n);
        return { kept, units: x.canon_units() };
      } finally { x.canon_free(p, n); }
    },
    step() {
      const lines = [];
      sink = (l) => lines.push(l);
      const r = x.canon_step();
      if (r === 0) return null;
      const k = lines.length - (r - 1);
      return { printed: lines.slice(0, k), status: lines.slice(k) };
    },
    finish() {
      const lines = [];
      sink = (l) => lines.push(l);
      const proven = x.canon_finish() === 1;
      return { proven, lines, mmb: result(0), mm0: dec.decode(result(1)) };
    },
    /** A proved theorem's proof record (the text of its `(proof ..)`), or null. */
    steps(name) { return named(x.canon_steps, name); },
    /** The MM0 an item added (its statements and its proofs, cut), or null. */
    mm0(name) { return named(x.canon_mm0, name); },
    /** The instance's memory in bytes (it grows, and never shrinks). */
    memory: () => mem.buffer.byteLength,
    /** The bytes canon's allocator holds (freed memory is not counted). */
    heap: () => x.canon_heap(),
    /** The most bytes it held since the last call. */
    heapPeak: () => x.canon_heap_peak(),
    ask(files, main, query, onLine) {
      sink = onLine;
      const [p, n] = put(pack(files, main));
      const [q, m] = put(enc.encode(query));
      try { return x.canon_ask(p, n, q, m) === 1; } finally { x.canon_free(p, n); x.canon_free(q, m); }
    },
  };
}
