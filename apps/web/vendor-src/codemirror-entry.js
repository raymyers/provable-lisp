// Everything the REPL page needs from CodeMirror, bundled into one module
// so that all packages share a single @codemirror/state instance.
export { basicSetup } from 'codemirror';
export { EditorState, StateField, StateEffect, RangeSet, RangeSetBuilder, Prec } from '@codemirror/state';
export { EditorView, Decoration, GutterMarker, gutter, hoverTooltip, keymap, ViewPlugin } from '@codemirror/view';
export { StreamLanguage } from '@codemirror/language';
export { commonLisp } from '@codemirror/legacy-modes/mode/commonlisp';
export { HighlightStyle, syntaxHighlighting } from '@codemirror/language';
export { tags } from '@lezer/highlight';

// The editor's setup: codemirror's basicSetup (its list, copied as its own
// doc says to), with the completion's options given, as basicSetup's own
// autocompletion() takes none and a second one with another delay conflicts.
import { lineNumbers, highlightActiveLineGutter, highlightSpecialChars, drawSelection, dropCursor, rectangularSelection, crosshairCursor, highlightActiveLine, keymap as keys } from '@codemirror/view';
import { EditorState as State } from '@codemirror/state';
import { foldGutter, indentOnInput, syntaxHighlighting as highlighting, defaultHighlightStyle, bracketMatching, foldKeymap } from '@codemirror/language';
import { history, defaultKeymap, historyKeymap } from '@codemirror/commands';
import { highlightSelectionMatches, searchKeymap } from '@codemirror/search';
import { closeBrackets, autocompletion, closeBracketsKeymap, completionKeymap } from '@codemirror/autocomplete';
import { lintKeymap } from '@codemirror/lint';
export const setup = (completion = {}) => [
  lineNumbers(), highlightActiveLineGutter(), highlightSpecialChars(), history(), foldGutter(), drawSelection(), dropCursor(),
  State.allowMultipleSelections.of(true), indentOnInput(), highlighting(defaultHighlightStyle, { fallback: true }),
  bracketMatching(), closeBrackets(), autocompletion(completion), rectangularSelection(), crosshairCursor(),
  highlightActiveLine(), highlightSelectionMatches(),
  keys.of([...closeBracketsKeymap, ...defaultKeymap, ...searchKeymap, ...historyKeymap, ...foldKeymap, ...completionKeymap, ...lintKeymap]),
];
