// A small s-expression reader with source positions, for the editor: the
// top-level forms of a Canon file and their names, and the items of the
// lines `canon check` prints. (canon's own reader is the one that counts.)

/** Read `text`: [{start, end, kind: 'list'|'atom'|'str', text?, items?}], or throws {pos, message}. */
export function readAll(text) {
  let i = 0;
  const skip = () => {
    for (;;) {
      while (i < text.length && /\s/.test(text[i])) i++;
      if (text[i] === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
      return;
    }
  };
  const one = () => {
    skip();
    const start = i;
    const c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw { pos: start, message: 'unclosed (' };
        if (text[i] === ')') { i++; return { kind: 'list', start, end: i, items }; }
        items.push(one());
      }
    }
    if (c === ')') { i++; throw { pos: start, message: 'unexpected )' }; }
    if (c === '"') {
      i++;
      while (i < text.length && text[i] !== '"') i += text[i] === '\\' ? 2 : 1;
      if (i >= text.length) throw { pos: start, message: 'unclosed string' };
      i++;
      return { kind: 'str', start, end: i, text: JSON.parse(text.slice(start, i).replace(/\n/g, '\\n')) };
    }
    while (i < text.length && !/[\s()";]/.test(text[i])) i++;
    return { kind: 'atom', start, end: i, text: text.slice(start, i) };
  };
  const out = [];
  for (;;) {
    skip();
    if (i >= text.length) return out;
    out.push(one());
  }
}

const atom = (x) => (x?.kind === 'atom' ? x.text : null);

/** The named items of a file: [{name, head, from, to, form}], members of a `mutual` group each on their own (form: the index of the top-level form). */
export function fileItems(text) {
  let forms, error = null;
  try { forms = readAll(text); } catch (e) { forms = []; error = e; }
  const items = [];
  const add = (f, form) => {
    const head = atom(f.items?.[0]);
    if (head === 'mutual') { f.items.slice(1).forEach((m) => add(m, form)); return; }
    let name = atom(f.items?.[1]);
    // (deftype (Bind E) ..), (defalias (Map K V) ..): the name is the head of its pattern
    if (!name && f.items?.[1]?.kind === 'list') name = atom(f.items[1].items[0]);
    if (head) items.push({ name, head, from: f.start, to: f.end, form });
  };
  forms.forEach((f, i) => f.kind === 'list' && add(f, i));
  return { items, error };
}

/** One printed line: {head, name, text, children} (children: the gate's results, as {head, name, text}). */
export function parseLine(text) {
  let x;
  try { [x] = readAll(text); } catch { return { head: null, name: null, text, children: [] }; }
  if (x?.kind !== 'list') return { head: null, name: null, text, children: [] };
  const head = atom(x.items[0]);
  const name = atom(x.items[1]);
  const children = head === 'gate' ? x.items.slice(2).filter((c) => c.kind === 'list').map((c) => ({ head: atom(c.items[0]), name: atom(c.items[1]), text: text.slice(c.start, c.end) })) : [];
  const verdict = head === 'gate' || head === 'verdict' ? atom(x.items[x.items.length - 1]) : null;
  return { head, name, text, children, verdict };
}

/** An error line's `:at`: {file?, line, col} (from 1), or null. */
export function errorAt(text) {
  let x;
  try { [x] = readAll(text); } catch { return null; }
  const i = x?.items?.findIndex((y) => y.kind === 'atom' && y.text === ':at') ?? -1;
  const a = i >= 0 ? x.items[i + 1] : null;
  if (a?.kind !== 'list') return null;
  const nums = a.items.filter((y) => y.kind === 'atom').map((y) => Number(y.text));
  const file = a.items[0]?.kind === 'str' ? a.items[0].text : null;
  return nums.length === 2 && nums.every(Number.isInteger) ? { file, line: nums[0], col: nums[1] } : null;
}

/** The end of the expression of `text` that starts at offset `pos` (a list,
 * a string or a token), or of the token there if none starts there. */
export function extentAt(text, pos) {
  let forms;
  try { forms = readAll(text); } catch { forms = null; }
  const find = (xs) => {
    for (const f of xs ?? []) {
      if (f.start === pos) return f;
      if (f.kind === 'list' && f.start < pos && pos < f.end) return find(f.items);
    }
    return null;
  };
  const f = forms && find(forms);
  if (f) return f.end;
  let j = pos;
  while (j < text.length && !/[\s()";]/.test(text[j])) j++;
  return Math.max(j, Math.min(pos + 1, text.length));
}
