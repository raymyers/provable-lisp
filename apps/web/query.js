// The console's queries (provable ask): what is typed, as the query provable
// runs. A query written out, `(eval ..)`, `(test ..)`, `(simp ..)` or
// `(rules f)`, runs as written; anything else is an expression or a name,
// run in the console's mode: `(rev (list 1 2))` in eval mode is
// `(eval (rev (list 1 2)))`, `app` in rules mode is `(rules app)`.

import { readAll } from './forms.js';

export const MODES = ['eval', 'test', 'simp', 'rules'];
export const MODE_HELP = {
  eval: 'run an expression: (rev (list 1 2 3))',
  test: 'test a statement on random values: (= (rev (rev xs)) xs), or a theorem by name',
  simp: "simplify a term with the file's theorems as rules: (app xs nil)",
  rules: 'the def and the theorems that rewrite its calls: app',
};

/** The query provable runs for `input` in `mode`: {query, mode} (mode: the query's own head), or {error}. */
export function queryOf(input, mode = 'eval') {
  const text = input.trim();
  if (!text) return { error: 'type an expression' };
  let forms;
  try { forms = readAll(text); } catch (e) { return { error: e.message ?? String(e), incomplete: /unclosed/.test(e.message ?? '') }; }
  if (forms.length !== 1) return { error: 'one expression at a time' };
  const f = forms[0];
  const head = f.kind === 'list' && f.items[0]?.kind === 'atom' ? f.items[0].text : null;
  if (MODES.includes(head) && f.items.length === 2) return { query: text, mode: head };
  return { query: `(${mode} ${text})`, mode };
}

/** Whether `text` reads as complete (Enter runs it) rather than with a list still open (Enter is a newline). */
export function complete(text) {
  try { readAll(text); return true; } catch (e) { return !/unclosed/.test(e.message ?? ''); }
}

/** A query error's :at, in the query provable ran, moved into what was typed (`query` wraps `input` with `(mode `). */
export function atInInput(at, input, query) {
  if (!at) return null;
  const shift = query === input.trim() ? 0 : query.indexOf(input.trim());
  if (at.line !== 1) return at;
  return at.col - shift >= 1 ? { ...at, col: at.col - shift } : { ...at, col: 1 };
}

/** A history of inputs, newest last, without repeats; at most `max`. */
export function remember(history, input, max = 100) {
  const h = history.filter((x) => x !== input);
  h.push(input);
  return h.slice(-max);
}
