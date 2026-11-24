// Reading and writing MMB files (see mm0-c/mmb.md).

export const MAGIC = 0x42304d4d;
export const STMT = { SORT: 0x04, TERM: 0x05, DEF: 0x05, AXIOM: 0x02, THM: 0x06, LOCAL_DEF: 0x0d, LOCAL_THM: 0x0e };
export const PROOF = {
  TERM: 0x10, TERM_SAVE: 0x11, REF: 0x12, DUMMY: 0x13, THM: 0x14, THM_SAVE: 0x15, HYP: 0x16,
  CONV: 0x17, REFL: 0x18, SYMM: 0x19, CONG: 0x1a, UNFOLD: 0x1b, CONV_CUT: 0x1c, CONV_SAVE: 0x1e,
  SAVE: 0x1f, SORRY: 0x20,
};
export const UNIFY = { TERM: 0x30, TERM_SAVE: 0x31, REF: 0x32, DUMMY: 0x33, HYP: 0x36 };

/** Read a (cmd, data) pair at byte offset `p`. */
export function readCmd(buf, p) {
  const b = buf[p];
  const cmd = b & 0x3f;
  switch (b & 0xc0) {
    case 0x00: return { cmd, data: 0, next: p + 1 };
    case 0x40: return { cmd, data: buf[p + 1], next: p + 2 };
    case 0x80: return { cmd, data: buf[p + 1] | (buf[p + 2] << 8), next: p + 3 };
    default:
      return { cmd, data: (buf[p + 1] | (buf[p + 2] << 8) | (buf[p + 3] << 16) | (buf[p + 4] << 24)) >>> 0, next: p + 5 };
  }
}

/** An argument type: sort, bound flag, dependency bit set (as a lo/hi pair of u32). */
export function decodeArg(lo, hi) {
  return { sort: (hi >>> 24) & 0x7f, bound: (hi >>> 31) === 1, depsLo: lo >>> 0, depsHi: hi & 0x7fffff };
}
export function encodeArg(a) {
  return [a.depsLo >>> 0, ((a.depsHi & 0x7fffff) | ((a.sort & 0x7f) << 24) | (a.bound ? 0x80000000 : 0)) >>> 0];
}

function cstr(buf, p) {
  let e = p;
  while (buf[e] !== 0) e++;
  return new TextDecoder().decode(buf.subarray(p, e));
}

/** Byte length of a unify stream starting at `p`, including the END. */
function unifyLen(buf, p) {
  let q = p;
  for (;;) {
    const c = readCmd(buf, q);
    q = c.next;
    if (c.cmd === 0) return q - p;
  }
}

/**
 * Parse an MMB file into a plain description:
 * sorts (modifier bytes), terms and thms (args, raw unify stream bytes),
 * the raw proof stream bytes (without the final END), and names if an index is present.
 */
export function readMMB(buf) {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const u16 = (i) => dv.getUint16(i, true);
  const u32 = (i) => dv.getUint32(i, true);
  if (u32(0) !== MAGIC) throw new Error('not an MMB file');
  const numSorts = buf[5], numTerms = u32(8), numThms = u32(12);
  const pTerms = u32(16), pThms = u32(20), pProof = u32(24);
  const pIndex = Number(dv.getBigUint64(32, true));
  const sorts = Array.from(buf.subarray(40, 40 + numSorts));
  const readArgs = (p, n) => {
    const out = [];
    for (let j = 0; j < n; j++) out.push(decodeArg(u32(p + 8 * j), u32(p + 8 * j + 4)));
    return out;
  };
  const terms = [];
  for (let i = 0; i < numTerms; i++) {
    const off = pTerms + 8 * i;
    const nargs = u16(off), rs = buf[off + 2], pData = u32(off + 4);
    const isDef = (rs & 0x80) !== 0;
    const args = readArgs(pData, nargs);
    const ret = readArgs(pData + 8 * nargs, 1)[0];
    let unify = null;
    if (isDef) {
      const pu = pData + 8 * nargs + 8; // unify stream is inline (as in mm0-c)
      unify = buf.slice(pu, pu + unifyLen(buf, pu));
    }
    terms.push({ args, ret, isDef, unify });
  }
  const thms = [];
  for (let i = 0; i < numThms; i++) {
    const off = pThms + 8 * i;
    const nargs = u16(off), pData = u32(off + 4);
    const args = readArgs(pData, nargs);
    const pu = pData + 8 * nargs; // inline unify stream
    thms.push({ args, unify: buf.slice(pu, pu + unifyLen(buf, pu)) });
  }
  // proof stream: walk statements until END
  let p = pProof;
  const stmts = [];
  for (;;) {
    const c = readCmd(buf, p);
    if (c.cmd === 0) break;
    stmts.push({ cmd: c.cmd, at: p });
    p += c.data;
  }
  const proof = buf.slice(pProof, p);
  // names
  let names = null, varNames = null;
  if (pIndex) {
    const n = Number(dv.getBigUint64(pIndex, true));
    for (let k = 0; k < n; k++) {
      const e = pIndex + 8 + 16 * k;
      const type = u32(e), ptr = Number(dv.getBigUint64(e + 8, true));
      if (type === 0x656d614e) {
        const nm = (j) => cstr(buf, Number(dv.getBigUint64(ptr + 16 * j + 8, true)));
        names = {
          sorts: sorts.map((_, j) => nm(j)),
          terms: terms.map((_, j) => nm(numSorts + j)),
          thms: thms.map((_, j) => nm(numSorts + numTerms + j)),
        };
      } else if (type === 0x4e726156) {
        const list = (q) => {
          if (!q) return [];
          const m = Number(dv.getBigUint64(q, true));
          const out = [];
          for (let j = 0; j < m; j++) out.push(cstr(buf, Number(dv.getBigUint64(q + 8 + 8 * j, true))));
          return out;
        };
        varNames = {
          terms: terms.map((_, j) => list(Number(dv.getBigUint64(ptr + 8 * j, true)))),
          thms: thms.map((_, j) => list(Number(dv.getBigUint64(ptr + 8 * (numTerms + j), true)))),
        };
      }
    }
  }
  return { sorts, terms, thms, proof, stmts, names, varNames };
}

/** A growable byte buffer. */
export class Bytes {
  constructor() { this.buf = new Uint8Array(1024); this.len = 0; }
  ensure(n) {
    if (this.len + n <= this.buf.length) return;
    let cap = this.buf.length * 2;
    while (cap < this.len + n) cap *= 2;
    const b = new Uint8Array(cap);
    b.set(this.buf.subarray(0, this.len));
    this.buf = b;
  }
  u8(x) { this.ensure(1); this.buf[this.len++] = x & 0xff; }
  u16(x) { this.u8(x); this.u8(x >>> 8); }
  u32(x) { this.u16(x & 0xffff); this.u16(x >>> 16); }
  bytes(b) { this.ensure(b.length); this.buf.set(b, this.len); this.len += b.length; }
  align(n) { while (this.len % n) this.u8(0); }
  patch32(at, x) { this.buf[at] = x & 0xff; this.buf[at + 1] = (x >>> 8) & 0xff; this.buf[at + 2] = (x >>> 16) & 0xff; this.buf[at + 3] = (x >>> 24) & 0xff; }
  /** Write a (cmd, data) pair using the smallest encoding. */
  cmd(cmd, data = 0) {
    if (data === 0) this.u8(cmd);
    else if (data < 0x100) { this.u8(cmd | 0x40); this.u8(data); }
    else if (data < 0x10000) { this.u8(cmd | 0x80); this.u16(data); }
    else { this.u8(cmd | 0xc0); this.u32(data); }
  }
  result() { return this.buf.slice(0, this.len); }
}

/**
 * Write an MMB file. `file` has the shape returned by `readMMB`, where
 * `proof` is the complete proof stream without the final END.
 * No debugging index is written.
 */
export function writeMMB(file) {
  const w = new Bytes();
  const { sorts, terms, thms } = file;
  w.u32(MAGIC); w.u8(1); w.u8(sorts.length); w.u16(0);
  w.u32(terms.length); w.u32(thms.length);
  const fixups = w.len; w.u32(0); w.u32(0); w.u32(0); w.u32(0); // p_terms p_thms p_proof reserved2
  w.u32(0); w.u32(0); // p_index
  for (const s of sorts) w.u8(s);
  w.align(8);
  const pTerms = w.len;
  for (let i = 0; i < terms.length; i++) { w.u32(0); w.u32(0); }
  const pThms = w.len;
  for (let i = 0; i < thms.length; i++) { w.u32(0); w.u32(0); }
  const writeArgs = (args) => { for (const a of args) { const [lo, hi] = encodeArg(a); w.u32(lo); w.u32(hi); } };
  terms.forEach((t, i) => {
    w.align(8);
    const pData = w.len;
    writeArgs(t.args); writeArgs([t.ret]);
    if (t.isDef) w.bytes(t.unify); // inline unify stream (as in mm0-c)
    const off = pTerms + 8 * i;
    w.buf[off] = t.args.length & 0xff; w.buf[off + 1] = t.args.length >>> 8;
    w.buf[off + 2] = (t.ret.sort & 0x7f) | (t.isDef ? 0x80 : 0);
    w.patch32(off + 4, pData);
  });
  thms.forEach((t, i) => {
    w.align(8);
    const pData = w.len;
    writeArgs(t.args);
    w.bytes(t.unify);
    const off = pThms + 8 * i;
    w.buf[off] = t.args.length & 0xff; w.buf[off + 1] = t.args.length >>> 8;
    w.patch32(off + 4, pData);
  });
  const pProof = w.len;
  w.bytes(file.proof);
  w.u8(0); // END of proof stream
  w.u32(0); // padding for read-ahead
  w.patch32(fixups, pTerms); w.patch32(fixups + 4, pThms); w.patch32(fixups + 8, pProof);
  return w.result();
}
