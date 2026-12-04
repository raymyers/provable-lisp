// How a typed Provable Lisp lesson runs (docs/lessons/typed/, the format of
// lesson-format.js): its cells in order, as one session. Shared by the
// checker (test/lessons.mjs --typed, on the Rust `provable`) and the lessons
// page (apps/web/lessons.js, on provable's wasm build), so that a cell means the same
// in both.
//
//   - A cell's top-level forms are events (defun, defthm, deftype, ...) or
//     expressions. Its events are checked after the session: the file is the
//     session's events, less those with the name of one of the cell's, then
//     the cell's (cellFile). Its expressions are evaluated with
//     `(eval e)` on that same file.
//   - A lesson shown in the pythonic syntax (ADR 0010, lesson-syntax.js) runs
//     by the same rules: a cell's text is converted to sexpr (by provable), and
//     that is what joins the session. Its forms are the same ones in the
//     same order, so a result is shown on the pythonic form of its index
//     (topForms(src, true)).
//   - A defthm (or defprop) is accepted when the gate says `(proven name ..)`;
//     any other event when the check printed no `(error ..)`; an expression
//     when its value is not an `(error ..)` (eventsAccepted, valueAccepted).
//   - Accepted events join the session, replacing an earlier event of the
//     same name; failed ones are dropped (nextSession).
//   - A run or predict cell must be accepted (all of its forms) unless it is
//     expect=fail; an exercise when its goal is accepted (cellPasses).

import { pyForms, pyHead } from './forms.js';

/** The first line of a pythonic file: before a cell's text, it makes the file provable converts. */
export const PY_LANG = '#lang provable-lisp :syntax pythonic\n';

export const EVENTS = new Set(['defun', 'defconstant', 'defthm', 'defprop', 'defproof', 'deftype', 'defalias', 'definterface', 'defimpl', 'in-theory', 'import']);

/**
 * The top-level forms of a cell: [{text, head, event, name, start, end}]
 * (offsets in `src`). `py`: the cell is in the pythonic syntax (a form starts
 * in the first column); heads and names are as sexpr has them, and provable's
 * output (`defthm`, `rev-app`).
 */
export function topForms(src, py = false) {
  if (py) {
    // (pyForms skips a file's #lang line: a cell has none)
    return pyForms(`\n${src}`).map((g) => {
      const { head, name } = pyHead(`\n${src}`, g);
      const event = EVENTS.has(head);
      return { text: src.slice(g.start - 1, g.end - 1), head, event, name: event && head !== 'in-theory' ? name : null, start: g.start - 1, end: g.end - 1 };
    });
  }
  const out = [];
  let i = 0, depth = 0, start = -1;
  for (; i < src.length; i++) {
    const ch = src[i];
    if (ch === ';') { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (ch === '"') { for (i++; i < src.length && src[i] !== '"'; i++) if (src[i] === '\\') i++; continue; }
    if (ch === '(') { if (depth++ === 0) start = i; }
    else if (ch === ')') { if (depth > 0 && --depth === 0) out.push([start, i + 1]); }
    else if (depth === 0 && !/\s/.test(ch)) { let j = i; while (j < src.length && !/[\s()";]/.test(src[j])) j++; out.push([i, j]); i = j - 1; }
  }
  return out.map(([s, e]) => {
    const text = src.slice(s, e);
    const m = /^\(\s*([^\s()]+)\s*\(?\s*([^\s()]+)?/.exec(text);
    const head = m ? m[1] : null;
    const event = EVENTS.has(head);
    return { text, head, event, name: event && head !== 'in-theory' ? m[2] : null, start: s, end: e };
  });
}

const isThm = (f) => f.head === 'defthm' || f.head === 'defprop';

/**
 * The file a cell's events are checked in, after `session` ([{name, text}]):
 * {text, kept, events} (`kept`: how many of the session's events come first,
 * so that the cell's k-th event is top-level form kept + k).
 */
export function cellFile(session, forms) {
  const names = new Set(forms.filter((f) => f.name).map((f) => f.name));
  const kept = session.filter((e) => !names.has(e.name)).map((e) => e.text);
  const events = forms.filter((f) => f.event);
  return { text: [...kept, ...events.map((f) => f.text)].join('\n\n') + '\n', kept: kept.length, events };
}

/**
 * Which of a cell's events were accepted, given the forms its check printed
 * (read with readSexps): the gate's `(proven name ..)` for a theorem, no
 * `(error ..)` anywhere for any other event.
 */
export function eventsAccepted(events, printed) {
  const gate = printed.find((f) => Array.isArray(f) && f[0] === 'gate') ?? [];
  const error = printed.some((f) => Array.isArray(f) && f[0] === 'error');
  return events.map((f) => (isThm(f) ? gate.some((it) => Array.isArray(it) && it[0] === 'proven' && it[1] === f.name) : !error));
}

/** Whether an expression's printed value (all of it, as text) is a value. */
export const valueAccepted = (out) => !/^\s*\(error\b/.test(out) && out.trim() !== '';

/**
 * Whether a cell did what the lesson says, given its forms' results
 * ([{name, ok}]): all accepted, or (expect=fail) not all, or (an exercise
 * with a goal) the goal accepted.
 */
export function cellPasses(cell, results) {
  const all = results.length > 0 && results.every((x) => x.ok);
  if (cell.expect === 'fail') return !all;
  if (cell.kind === 'exercise' && cell.goal) return results.some((x) => x.ok && x.name === cell.goal);
  return all;
}

/** The session after a cell: its accepted events added, replacing earlier ones of the same name. */
export function nextSession(session, results) {
  let s = session;
  for (const x of results) {
    if (!x.ok || !x.event) continue;
    if (x.name) s = s.filter((e) => e.name !== x.name);
    s = [...s, { name: x.name, text: x.text }];
  }
  return s;
}

/** provable's printed s-expressions: lists as arrays, strings as {str}, atoms as strings. Throws on a bad text. */
export function readSexps(text) {
  const out = [];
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
    const c = text[i];
    if (c === '(') {
      i++;
      const items = [];
      for (;;) {
        skip();
        if (i >= text.length) throw new Error('unclosed (');
        if (text[i] === ')') { i++; return items; }
        items.push(one());
      }
    }
    if (c === ')') throw new Error('unexpected )');
    if (c === '"') {
      let j = i + 1, s = '';
      while (j < text.length && text[j] !== '"') { if (text[j] === '\\') j++; s += text[j++]; }
      i = j + 1;
      return { str: s };
    }
    let j = i;
    while (j < text.length && !/[\s()";]/.test(text[j])) j++;
    const atom = text.slice(i, j);
    i = j;
    return atom;
  };
  for (;;) { skip(); if (i >= text.length) return out; out.push(one()); }
}
