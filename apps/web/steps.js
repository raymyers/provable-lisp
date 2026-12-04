// A proof record (`provable check FILE --steps`, src/provable/src/steps.rs) as an
// indented outline for the editor's side panel: one line per step, its goal
// name in bold, its terms after it, the steps inside it (an induction's
// cases, what was done to a pushed clause) indented below.

import { readAll } from './forms.js';

// The heads of the record's steps.
const STEPS = new Set(['proof', 'goal', 'hints', 'simplify', 'induct', 'case', 'push', 'eliminate-destructors', 'substitute', 'fertilize', 'generalize', 'eliminate-irrelevance', 'qed', 'summary']);

const el = (tag, cls, text) => { const d = document.createElement(tag); if (cls) d.className = cls; if (text != null) d.textContent = text; return d; };

/** The steps of a record's text, as a DOM element. */
export function renderSteps(text) {
  let x;
  try { [x] = readAll(text); } catch { return el('pre', null, text); }
  const src = (y) => text.slice(y.start, y.end).replace(/\s+/g, ' ');
  const isStep = (y) => y.kind === 'list' && y.items[0]?.kind === 'atom' && STEPS.has(y.items[0].text);
  const step = (y) => {
    const d = el('div', 'step');
    const head = y.items[0].text;
    const line = el('div', 'line');
    line.append(el('span', head === 'qed' ? 'head qed' : 'head', head === 'qed' ? 'Q.E.D.' : head));
    const kids = [];
    const args = [];
    let i = 1;
    for (; i < y.items.length; i++) {
      const a = y.items[i];
      if (isStep(a) && head !== 'summary') { kids.push(a); continue; }
      if (a.kind === 'atom' && a.text.startsWith(':') && i + 1 < y.items.length && !isStep(y.items[i + 1])) {
        args.push([a.text.slice(1), y.items[++i]]);
        continue;
      }
      args.push([null, a]);
    }
    // (the goal name and plain terms stay on the line, and so do the keyword
    // arguments of a short step; a long one's go below, one a line)
    const short = !kids.length && src(y).length <= 90;
    const val = (a) => (a.kind === 'str' ? el('span', 'goal', a.text) : el('span', 'term', src(a)));
    const below = [];
    for (const [k, a] of args) {
      if (k === null || short) {
        line.append(' ');
        if (k) line.append(el('span', 'key', `${k} `));
        line.append(val(a));
      } else below.push([k, a]);
    }
    d.append(line);
    for (const [k, a] of below) {
      const r = el('span', 'arg');
      if (k) r.append(el('span', 'key', `${k} `));
      r.append(a.kind === 'str' ? el('span', 'goal', a.text) : el('span', 'term', src(a)));
      d.append(r);
    }
    if (kids.length) {
      const box = el('div', 'kids');
      for (const k of kids) box.append(step(k));
      d.append(box);
    }
    return d;
  };
  const root = el('div', 'steps');
  if (x && isStep(x)) root.append(step(x)); else root.append(el('pre', null, text));
  return root;
}
