// The wasm build of provable (src/provable/src/web.rs), for a Web Worker or Node.
//   const provable = await loadProvable(bytes);
//   provable.check({'main.provable': text, ...}, 'main.provable', line => ...)
//     -> {proven, mmb: Uint8Array, mm0: string}
//   provable.ask(files, main, '(eval (f 3))', line => ...)
//   provable.convert(text, 'pythonic') -> {ok, text}   (ADR 0010)
// The incremental check (one instance kept across edits):
//   provable.update(files, main) -> {kept, units}   (top-level forms kept, of all)
//   provable.step() -> null | {printed: [line], status: [line]}   (one form)
//   provable.keptOutput(k) -> the same, for a kept form k < kept
//   provable.finish() -> {proven, lines, mmb, mm0}
//   provable.steps(name), provable.mm0(name) -> text | null   (an item of a form checked so far)
//   provable.base() -> Base's source; provable.codes() -> [{code, title, what}]   (for the editor's browser)
// The proof is checked by mm0-c's own wasm build (check.js), not here.

// `src` is the module's bytes or a compiled WebAssembly.Module.
export async function loadProvable(src) {
  let mem;
  const dec = new TextDecoder();
  let sink = () => {};
  const imports = {
    provable: {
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
    const p = x.provable_alloc(bytes.length);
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
    try { return f(p, n) === 1 ? out : null; } finally { x.provable_free(p, n); }
  };
  const result = (k) => new Uint8Array(mem.buffer, x.provable_result_ptr(k), x.provable_result_len(k)).slice();
  return {
    check(files, main, onLine) {
      sink = onLine;
      const [p, n] = put(pack(files, main));
      try {
        const proven = x.provable_check(p, n) === 1;
        return { proven, mmb: result(0), mm0: dec.decode(result(1)) };
      } finally { x.provable_free(p, n); }
    },
    update(files, main) {
      const [p, n] = put(pack(files, main));
      try {
        const kept = x.provable_update(p, n);
        return { kept, units: x.provable_units() };
      } finally { x.provable_free(p, n); }
    },
    step() {
      const lines = [];
      sink = (l) => lines.push(l);
      const r = x.provable_step();
      if (r === 0) return null;
      const k = lines.length - (r - 1);
      return { printed: lines.slice(0, k), status: lines.slice(k) };
    },
    // the output of kept form k, as step() gave it when it was checked
    keptOutput(k) {
      const lines = [];
      sink = (l) => lines.push(l);
      const r = x.provable_kept(k);
      if (r === 0) return null;
      const j = lines.length - (r - 1);
      return { printed: lines.slice(0, j), status: lines.slice(j) };
    },
    finish() {
      const lines = [];
      sink = (l) => lines.push(l);
      const proven = x.provable_finish() === 1;
      return { proven, lines, mmb: result(0), mm0: dec.decode(result(1)) };
    },
    /** A proved theorem's proof record (the text of its `(proof ..)`), or null. */
    steps(name) { return named(x.provable_steps, name); },
    /** The MM0 an item added (its statements and its proofs, cut), or null. */
    mm0(name) { return named(x.provable_mm0, name); },
    // The checker of suggestions (the editor's second worker, web.rs): check
    // in the full suggestion mode, move to just after a failed theorem, then
    // run its trials one at a time.
    setFull(on) { x.provable_set_full(on ? 1 : 0); },
    /** 'there' | 'stepped' (call again) | 'none'. */
    seek(name) {
      const [p, n] = put(enc.encode(name));
      try { return ['there', 'stepped', 'none'][x.provable_seek(p, n)]; } finally { x.provable_free(p, n); }
    },
    /** How many suggestions there are to try, or null. `steps`: the budget (0: the default). */
    verifyBegin(name, steps = 0) {
      const [p, n] = put(enc.encode(name));
      try { const k = x.provable_verify_begin(p, n, steps); return k ? k - 1 : null; } finally { x.provable_free(p, n); }
    },
    /** One trial: the suggestion with `:checked`, as text, or null when done. */
    verifyNext() {
      let out = null;
      sink = (l) => { out = l; };
      return x.provable_verify_next() === 1 ? out : null;
    },
    /** The theorem's checkpoints with what the trials found, as lines. */
    verifyEnd() {
      const lines = [];
      sink = (l) => lines.push(l);
      x.provable_verify_end();
      return lines;
    },
    /** Base's source (src/lib/base.provable), the library every file sees. */
    base() {
      let out = '';
      sink = (l) => { out += l; };
      x.provable_base();
      return out;
    },
    /** The error codes: [{code, title, what}], as `provable explain` gives them. */
    codes() {
      const out = [];
      sink = (l) => { const [code, title, what] = l.split('\t'); out.push({ code, title, what }); };
      x.provable_codes();
      return out;
    },
    /** The instance's memory in bytes (it grows, and never shrinks). */
    memory: () => mem.buffer.byteLength,
    /** The bytes provable's allocator holds (freed memory is not counted). */
    heap: () => x.provable_heap(),
    /** The most bytes it held since the last call. */
    heapPeak: () => x.provable_heap_peak(),
    /** `text` in the syntax `to` ('sexpr' | 'pythonic'): {ok, text} (not ok: text is the error's line). */
    convert(text, to) {
      let out = '';
      sink = (l) => { out += l; };
      const [p, n] = put(enc.encode(text));
      try { return { ok: x.provable_convert(p, n, to === 'pythonic' ? 1 : 0) === 1, text: out }; } finally { x.provable_free(p, n); }
    },
    ask(files, main, query, onLine) {
      sink = onLine;
      const [p, n] = put(pack(files, main));
      const [q, m] = put(enc.encode(query));
      try { return x.provable_ask(p, n, q, m) === 1; } finally { x.provable_free(p, n); x.provable_free(q, m); }
    },
  };
}
