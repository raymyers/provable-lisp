// The code's language for CodeMirror, shared by the editor and the lessons page.

import { StreamLanguage, commonLisp } from './vendor/codemirror.js';

// The code's language: Lisp, or the pythonic syntax when the first line says
// so (ADR 0010). One mode for both: the #lang line is the first thing read.
const PY_KEYWORDS = new Set(['fun', 'thm', 'test', 'prop', 'type', 'alias', 'const', 'interface', 'impl', 'mutual', 'match', 'if', 'elif', 'else', 'let', 'fn']);
function pythonicToken(stream) {
  if (stream.eatSpace()) return null;
  const c = stream.peek();
  if (c === '#') { stream.skipToEnd(); return 'comment'; }
  if (c === '"') {
    stream.next();
    for (let d; (d = stream.next()) != null;) { if (d === '\\') stream.next(); else if (d === '"') break; }
    return 'string';
  }
  if ('()[]'.includes(c)) { stream.next(); return 'bracket'; }
  if (c === ',' || c === '|') { stream.next(); return 'punctuation'; }
  if (c === '`') { stream.next(); stream.eatWhile(/[^`]/); stream.next(); return 'variableName'; }
  // (an operator ends a name: a+b is a + b)
  if (stream.match(':=') || stream.match('??') || stream.match(/^[-+*\/%=<>]+/)) return stream.current() === '-' && stream.match(/^\d+/) ? 'number' : 'punctuation';
  while (!stream.eol() && !stream.match(/^(?:[\s()\[\],"#|`\-+*\/%=<>]|:=|\?\?)/, false)) stream.next();
  let w = stream.current();
  if (w.length > 1 && w.endsWith(':')) { stream.backUp(1); w = w.slice(0, -1); }
  if (w === ':' || w === ':=' || w === '->') return 'punctuation';
  if (w.startsWith(':')) return 'atom';
  if (/^-?\d+$/.test(w)) return 'number';
  return PY_KEYWORDS.has(w) ? 'keyword' : 'variableName';
}
const language = (py) => StreamLanguage.define({
  name: py ? 'provable-lisp-pythonic' : 'provable-lisp',
  startState: (unit) => ({ py, inner: commonLisp.startState(unit) }),
  copyState: (s) => ({ py: s.py, inner: { ...s.inner } }),
  token(stream, state) {
    if (!state.py && stream.sol() && stream.match(/#lang[ \t]+\S+.*:syntax[ \t]+pythonic\b.*/)) { state.py = true; return 'meta'; }
    return state.py ? pythonicToken(stream) : commonLisp.token(stream, state.inner);
  },
  // (pythonic: a new line starts where the line above does)
  indent: (state, after, cx) => (state.py ? null : commonLisp.indent(state.inner, after, cx)),
  languageData: commonLisp.languageData,
});
/** A file's language: by its #lang line. */
export const lisp = language(false);
/** Pythonic code with no #lang line (a lesson's cell). */
export const pythonic = language(true);
