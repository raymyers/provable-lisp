// Syntax colours for the code editors, from CSS variables (--tok-*) so that
// they follow the page's light or dark scheme.
import { HighlightStyle, syntaxHighlighting, tags as t } from './vendor/codemirror.js';

export const highlight = syntaxHighlighting(HighlightStyle.define([
  { tag: [t.keyword, t.definitionKeyword, t.controlKeyword], color: 'var(--tok-kw)' },
  { tag: [t.atom, t.bool, t.number], color: 'var(--tok-num)' },
  { tag: [t.string, t.special(t.string)], color: 'var(--tok-str)' },
  { tag: t.comment, color: 'var(--muted)', fontStyle: 'italic' },
  { tag: [t.variableName, t.name], color: 'var(--fg)' },
  { tag: [t.bracket, t.punctuation], color: 'var(--tok-par, var(--muted))' },
]));
