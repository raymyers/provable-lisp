// Tab in a code editor (the editor's and the lessons' cells): the editor
// takes it. Tab indents the selected lines by two spaces, or puts two spaces
// at the cursor; Shift-Tab takes up to two spaces off the start of each line
// of the selection (or the cursor's line). The way out stays: Esc, then Tab,
// moves the focus on, as CodeMirror's own indentWithTab does (and F6 in the
// editor).

import { Prec, keymap } from './vendor/codemirror.js';

const UNIT = '  ';
let escaped = false; // (the key before was Esc: the next Tab leaves the editor)

/** The numbers of the lines the selection covers (a range that ends at a line's start leaves that line out). */
function selectedLines(state) {
  const ns = new Set();
  for (const r of state.selection.ranges) {
    const first = state.doc.lineAt(r.from).number;
    let last = state.doc.lineAt(r.to).number;
    if (last > first && state.doc.line(last).from === r.to) last--;
    for (let n = first; n <= last; n++) ns.add(n);
  }
  return [...ns];
}

export function indentMore(view) {
  if (escaped) { escaped = false; return false; }
  const { state } = view;
  if (state.readOnly) return false;
  if (state.selection.ranges.every((r) => r.empty)) {
    view.dispatch({ ...state.replaceSelection(UNIT), scrollIntoView: true, userEvent: 'input.indent' });
    return true;
  }
  const changes = selectedLines(state).map((n) => ({ from: state.doc.line(n).from, insert: UNIT }));
  view.dispatch({ changes, userEvent: 'input.indent' });
  return true;
}

export function indentLess(view) {
  if (escaped) { escaped = false; return false; }
  const { state } = view;
  if (state.readOnly) return false;
  const changes = [];
  for (const n of selectedLines(state)) {
    const line = state.doc.line(n);
    const k = /^( {0,2}|\t)/.exec(line.text)[0].length;
    if (k) changes.push({ from: line.from, to: line.from + k });
  }
  if (changes.length) view.dispatch({ changes, userEvent: 'delete.dedent' });
  return true;
}

// (the keys are watched before CodeMirror's own handlers, which take Esc)
if (typeof window !== 'undefined') {
  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') escaped = true;
    else if (e.key !== 'Tab' && e.key !== 'Shift') escaped = false;
  }, true);
}

/** The extension: Tab and Shift-Tab indent, and Esc then Tab leaves. */
export const tabIndent = [Prec.high(keymap.of([{ key: 'Tab', run: indentMore, shift: indentLess }]))];
