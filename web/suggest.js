// The suggestions of a failed theorem's checkpoints, and the edits that
// accept them (the guide's Feedback: `:suggest`). Each suggestion is printed
// in the form to add to the file:
//   (lemma (defthm name ((v Type) ..) stmt ..) :tested 2000)
//     the defthm goes before the theorem;
//   (hint ("Subgoal *1/1" :cases (t)))
//     the entry goes in the theorem's :hints, merged with one for the same goal.
// An edit is {from, to, insert} on the file's text, as CodeMirror's changes.

import { readAll } from './forms.js';

const atom = (x) => (x?.kind === 'atom' ? x.text : null);

/** A form as one line: atoms and strings with single spaces. */
export function show(x, text) {
  if (x.kind === 'list') return `(${x.items.map((y) => show(y, text)).join(' ')})`;
  return x.kind === 'str' ? text.slice(x.start, x.end) : x.text;
}

/**
 * The suggestions of one printed checkpoint: [{kind: 'lemma', name, defthm,
 * tested} | {kind: 'hint', goal, key, value, entry}], with the goal name of
 * the checkpoint (`goalName`). defthm, value and entry are source text.
 */
export function suggestions(line) {
  let x;
  try { [x] = readAll(line); } catch { return { goalName: null, list: [] }; }
  if (x?.kind !== 'list' || atom(x.items[0]) !== 'checkpoint') return { goalName: null, list: [] };
  const get = (k) => { const i = x.items.findIndex((y) => atom(y) === k); return i < 0 ? null : x.items[i + 1]; };
  const goalName = get(':goal-name')?.text ?? null;
  const sug = get(':suggest');
  const list = [];
  for (const s of sug?.items ?? []) {
    const head = atom(s.items?.[0]);
    // (what a full check found: `:checked (proves makes-theorem-prove)`, as words; null when not tried)
    const ci = s.items?.findIndex((y) => atom(y) === ':checked') ?? -1;
    const checked = ci < 0 ? null : (s.items[ci + 1]?.items ?? []).map(atom);
    if (head === 'lemma' && s.items[1]?.kind === 'list') {
      const d = s.items[1];
      const ti = s.items.findIndex((y) => atom(y) === ':tested');
      list.push({ kind: 'lemma', name: atom(d.items[1]), defthm: formatDefthm(d, line), tested: ti < 0 ? null : Number(atom(s.items[ti + 1])), checked });
    } else if (head === 'hint' && s.items[1]?.kind === 'list') {
      const e = s.items[1];
      const [g, k, v] = e.items;
      if (g?.kind === 'str' && atom(k) && v) list.push({ kind: 'hint', goal: g.text, key: atom(k), value: show(v, line), entry: show(e, line), checked });
    }
  }
  return { goalName, list };
}

/** What a full check found, in words: "proves, and makes add-comm prove". */
export function checkedText(s, theorem) {
  const c = s.checked;
  if (!c) return s.kind === 'lemma' ? (s.tested ? `tested on ${s.tested} cases, not tried` : 'not tried') : 'not tried';
  const effect = c.includes('makes-theorem-prove') ? `makes ${theorem} prove` : c.includes('clears-checkpoint') ? 'clears this checkpoint' : `does not help ${theorem}`;
  if (c.includes('proves')) return `proves, and ${effect}`;
  if (c.includes('needs-proof')) return `needs its own proof; ${effect}`;
  return effect;
}

/** The rank of a suggestion by what was checked (smaller is better; untried last). */
export function checkedRank(s) {
  const c = s.checked;
  if (!c) return 9;
  return (c.includes('makes-theorem-prove') ? 0 : c.includes('clears-checkpoint') ? 2 : 4) + (c.includes('needs-proof') ? 1 : 0);
}

/** A parsed defthm, readably: its name and parameters, then the statement and each option on a line of its own. */
export function formatDefthm(d, text) {
  const [h, name, params, stmt, ...opts] = d.items;
  let s = `(${show(h, text)} ${show(name, text)} ${show(params, text)}\n  ${show(stmt, text)}`;
  for (let i = 0; i < opts.length; i++) {
    const kw = atom(opts[i])?.startsWith(':') && opts[i + 1];
    s += kw ? `\n  ${show(opts[i], text)} ${show(opts[++i], text)}` : ` ${show(opts[i], text)}`;
  }
  return s + ')';
}

/** The form that starts at `from` (top level, or a member of a `mutual` group). */
function formAt(text, from) {
  const find = (xs) => {
    for (const x of xs) {
      if (x.start === from && x.kind === 'list') return x;
      if (x.kind === 'list' && atom(x.items[0]) === 'mutual') { const y = find(x.items); if (y) return y; }
    }
    return null;
  };
  return find(readAll(text));
}

/** The edit that puts a lemma's defthm before the form at `from`, with a blank line after it. */
export function addLemma(text, from, defthm) {
  const lineStart = from === 0 || text[from - 1] === '\n';
  const indent = lineStart ? '' : text.slice(text.lastIndexOf('\n', from - 1) + 1, from).replace(/\S/g, ' ');
  const body = defthm.split('\n').join('\n' + indent);
  return { from, to: from, insert: `${lineStart ? '' : '\n' + indent}${body}\n\n${indent}` };
}

// Keys whose value is a list of items, to which an accepted hint adds its items.
const LISTED = new Set([':cases', ':use', ':expand']);

/**
 * The edit that adds `(goal key value)` to the :hints of the defthm at
 * `from`: a new :hints option, a new entry in it, a new key on the entry for
 * the same goal (goal names ignore case), or the value's items added to that
 * key's. null when the hint is there already, or the form has no place for it.
 */
export function addHint(text, from, goal, key, value) {
  const f = formAt(text, from);
  if (!f) return null;
  const entry = `(${JSON.stringify(goal)} ${key} ${value})`;
  const hi = f.items.findIndex((y) => atom(y)?.toLowerCase() === ':hints');
  const multiline = text.slice(f.start, f.end).includes('\n');
  if (hi < 0) return { from: f.end - 1, to: f.end - 1, insert: `${multiline ? '\n  ' : ' '}:hints (${entry})` };
  const hs = f.items[hi + 1];
  if (hs?.kind !== 'list') return null;
  const [v] = readAll(value);
  const items = v.kind === 'list' ? v.items.map((y) => show(y, value)) : [show(v, value)];
  for (const e of hs.items) {
    if (e.kind !== 'list' || e.items[0]?.kind !== 'str' || e.items[0].text.toLowerCase() !== goal.toLowerCase()) continue;
    const ki = e.items.findIndex((y) => atom(y)?.toLowerCase() === key.toLowerCase());
    if (ki < 0) return { from: e.end - 1, to: e.end - 1, insert: ` ${key} ${value}` };
    const old = e.items[ki + 1];
    if (!old) return { from: e.end - 1, to: e.end - 1, insert: ` ${value}` };
    if (!LISTED.has(key.toLowerCase())) return { from: old.start, to: old.end, insert: value };
    // (`:use thm` or `:use (:instance ..)` alone becomes a list of items)
    const single = old.kind !== 'list' || atom(old.items[0]) === ':instance' || (key === ':expand' && old.items[0]?.kind !== 'list');
    const have = single ? [show(old, text)] : old.items.map((y) => show(y, text));
    const add = items.filter((t) => !have.includes(t));
    if (!add.length) return null;
    if (single) return { from: old.start, to: old.end, insert: `(${have.concat(add).join(' ')})` };
    return { from: old.end - 1, to: old.end - 1, insert: `${old.items.length ? ' ' : ''}${add.join(' ')}` };
  }
  return { from: hs.end - 1, to: hs.end - 1, insert: `${hs.items.length ? ' ' : ''}${entry}` };
}

/** `text` with an edit applied. */
export function apply(text, e) { return text.slice(0, e.from) + e.insert + text.slice(e.to); }
