// Everything the REPL page needs from CodeMirror, bundled into one module
// so that all packages share a single @codemirror/state instance.
export { basicSetup } from 'codemirror';
export { EditorState, StateField, StateEffect, RangeSet, RangeSetBuilder, Prec } from '@codemirror/state';
export { EditorView, Decoration, GutterMarker, gutter, hoverTooltip, keymap, ViewPlugin } from '@codemirror/view';
export { StreamLanguage } from '@codemirror/language';
export { commonLisp } from '@codemirror/legacy-modes/mode/commonlisp';
export { HighlightStyle, syntaxHighlighting } from '@codemirror/language';
export { tags } from '@lezer/highlight';
