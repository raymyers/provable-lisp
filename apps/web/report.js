// What provable printed about an item, read for the editor's Problems tab:
// `reading(line)` takes one printed line (a gate result, a checkpoint, an
// error, a warning) apart into its fields; `summary(item)` says in one line
// why an item is where it is; `renderLine` shows a line as a card (goal and
// hypotheses laid out, blocked calls as a list, a counterexample as a
// table), with the line itself as written one click away.

import { readAll } from './forms.js';
import { el, code, codeBlock, flat } from './render.js';

const atom = (x) => (x?.kind === 'atom' ? x.text : null);

/** A printed line's parts: {head, name, keys: {':key': text}, args: [text], strings: [text], text}. */
export function reading(text) {
  let x;
  try { [x] = readAll(text); } catch { return { head: null, name: null, keys: {}, args: [], strings: [], text }; }
  if (x?.kind !== 'list') return { head: null, name: null, keys: {}, args: [], strings: [], text };
  const s = (y) => text.slice(y.start, y.end);
  const keys = {}, args = [], strings = [];
  const xs = x.items;
  for (let i = 2; i < xs.length; i++) {
    const y = xs[i];
    if (y.kind === 'atom' && y.text.startsWith(':') && i + 1 < xs.length) { keys[y.text] = s(xs[++i]); continue; }
    if (y.kind === 'str') strings.push(y.text);
    else args.push(s(y));
  }
  return { head: atom(xs[0]), name: atom(xs[1]) ?? (xs[1]?.kind === 'str' ? xs[1].text : null), keys, args, strings, text };
}

/** The items of a list's text: [text]. */
export function listItems(text) {
  let x;
  try { [x] = readAll(text ?? ''); } catch { return []; }
  return x?.kind === 'list' ? x.items.map((y) => text.slice(y.start, y.end)) : [];
}

/** A counterexample's bindings `((xs (list 0)) (ys (list 1)))`: [[name, value]]. */
export function bindings(text) {
  return listItems(text).map((b) => {
    const [n, ...v] = listItems(b);
    return [n, v.join(' ')];
  }).filter(([n]) => n);
}

const clip = (s, n = 90) => (s.length > n ? s.slice(0, n - 1) + '…' : s);

/** The one-line reason an item is where it is, from its lines (or ''). */
export function summary(item) {
  const rs = item.lines.map(reading);
  const err = rs.find((r) => r.head === 'error');
  if (err) return clip(`${err.keys[':code'] ?? 'error'} · ${err.strings[0] ?? flat(err.text)}`);
  const f = rs.find((r) => r.head === 'false');
  if (f) return clip(`false: ${bindings(f.keys[':counterexample']).map(([n, v]) => `${n} = ${v}`).join(', ') || 'a counterexample'}`);
  const open = rs.find((r) => r.head === 'open');
  if (open) {
    const cps = rs.filter((r) => r.head === 'checkpoint');
    const key = cps[cps.length - 1];
    const code = open.keys[':code'];
    if (code === 'E030') return 'its measure is not proved to decrease (E030)';
    if (key) return clip(`stuck at ${key.keys[':goal-name']?.replace(/"/g, '') ?? 'a goal'}: ${flat(key.keys[':goal'] ?? '')}`);
    return clip(`not proved${code ? ` (${code})` : ''}`);
  }
  const w = rs.find((r) => r.head === 'warning');
  if (w) return clip(`warning ${w.keys[':code'] ?? ''} · ${w.strings[0] ?? flat(w.text)}`);
  const p = rs.find((r) => r.head === 'proven');
  if (p?.keys[':uses']) return clip(`proved, using ${listItems(p.keys[':uses']).join(', ')}`);
  return '';
}

// ---------------------------------------------------------------------------
// Cards

/**
 * A printed line as a card. `ctx`: {codes: Map code → {title, what},
 * goTo(line, col) (an :at link), width}.
 */
export function renderLine(text, ctx = {}) {
  const r = reading(text);
  const card = el('div', `report r-${r.head ?? 'other'}`);
  const width = ctx.width ?? 64;
  const row = (label, node) => {
    const d = el('div', 'rrow');
    d.append(el('span', 'rlabel', label), node);
    card.append(d);
  };
  const block = (t) => codeBlock(t, width, 'provable rcode');
  const chip = (c) => {
    const k = el('span', 'chip code', c);
    const info = ctx.codes?.get(c);
    if (info) k.title = `${c} ${info.title}: ${info.what}`;
    return k;
  };
  const title = (...parts) => { const h = el('div', 'rtitle'); h.append(...parts); card.append(h); return h; };
  if (r.head === 'checkpoint') {
    title(el('span', 'rkind', 'Checkpoint'), el('span', 'rgoal', (r.keys[':goal-name'] ?? '').replace(/"/g, '')));
    if (r.keys[':where'] && listItems(r.keys[':where']).length) row('where', code(listItems(r.keys[':where']).map((b) => listItems(b).join(' = ')).join(', ')));
    const hyps = listItems(r.keys[':hyps']);
    if (hyps.length) { const d = el('div', 'rlist'); hyps.forEach((h) => d.append(block(h))); row('given', d); }
    if (r.keys[':goal']) row('prove', block(r.keys[':goal']));
    const blocked = listItems(r.keys[':blocked']);
    if (blocked.length) {
      const ul = el('ul', 'rblocked');
      for (const b of blocked) {
        const parts = listItems(b);
        const br = reading(`(x ${b.slice(1)}`); // (the call, then :waits-on and :because)
        const li = el('li');
        li.append(code(flat(parts[0] ?? b)));
        if (br.keys[':waits-on']) li.append(' waits on ', code(flat(br.keys[':waits-on'])));
        if (br.keys[':because']) li.append(el('span', 'muted', ` (${flat(br.keys[':because']).replace(/^\(|\)$/g, '')})`));
        ul.append(li);
      }
      row('blocked', ul);
    }
    const nm = listItems(r.keys[':near-misses']);
    if (nm.length) { const d = el('div', 'rlist'); nm.forEach((h) => d.append(block(h))); row('near misses', d); }
    const cx = r.keys[':counterexample'];
    if (cx && !cx.startsWith('(none')) row('counterexample', table(bindings(cx)));
    else if (cx) row('tested', el('span', 'muted', `no counterexample in ${reading(`(x ${cx.slice(1)}`).keys[':tested'] ?? 'the'} tests`));
    const see = listItems(r.keys[':see']);
    if (see.length) row('see', el('span', 'muted', see.map((s) => s.replace(/"/g, '')).join(', ')));
  } else if (r.head === 'error' || r.head === 'warning') {
    const c = r.keys[':code'];
    const h = title(el('span', 'rkind', r.head === 'error' ? 'Error' : 'Warning'));
    if (c) h.append(chip(c));
    const at = r.keys[':at'] && listItems(r.keys[':at']);
    if (at?.length >= 2 && ctx.goTo) {
      const [l, col] = at.slice(-2).map(Number);
      const file = at.length > 2 ? at[0].replace(/"/g, '') + ' ' : '';
      const a = el('button', 'link', `${file}line ${l}:${col}`);
      a.onclick = () => ctx.goTo(l, col, file || null);
      h.append(a);
    }
    for (const s of r.strings) card.append(el('p', 'rmsg', s));
    if (!r.strings.length) card.append(block(r.text));
  } else if (r.head === 'false') {
    title(el('span', 'rkind bad', 'False'), el('span', 'muted', 'the tester found a counterexample, so the prover did not run'));
    card.append(table(bindings(r.keys[':counterexample'])));
  } else if (r.head === 'open') {
    const c = r.keys[':code'];
    const h = title(el('span', 'rkind bad', 'Not proved'));
    if (c) h.append(chip(c));
    const info = c && ctx.codes?.get(c);
    if (c === 'E021') card.append(el('p', 'muted', 'The waterfall stopped: the checkpoints below show the goals it could not prove.'));
    else if (info) card.append(el('p', 'muted', info.what));
  } else if (r.head === 'passed') {
    title(el('span', 'rkind ok', 'Passed'));
  } else if (r.head === 'proven') {
    const h = title(el('span', 'rkind ok', 'Proved'));
    const uses = listItems(r.keys[':uses']);
    if (uses.length) { h.append(el('span', 'muted', 'using')); uses.forEach((u) => h.append(el('span', 'chip', u))); }
  } else {
    card.append(block(text));
  }
  // (the line as provable printed it)
  if (r.head && r.head !== 'proven' && r.head !== 'passed') {
    const raw = el('details', 'raw');
    raw.append(el('summary', null, 'as printed'), el('pre', 'rawtext', text));
    card.append(raw);
  }
  return card;
}

/**
 * A query's answer (provable ask) as a card or a block: `(pass :tested N)`,
 * `(fail :counterexample ..)`, `(simp TERM :rules (..))`, `(rules f (defun f)
 * (defthm t) ..)`, an error; else the value, laid out. `ctx.name(n)`: a click
 * on a rule's name.
 */
export function renderAnswer(text, ctx = {}) {
  const r = reading(text);
  const width = ctx.width ?? 64;
  if (r.head === 'error' || r.head === 'warning') return renderLine(text, ctx);
  const card = el('div', 'answer');
  const named = (n) => {
    // (a button, so that the keyboard reaches it; it opens the name in Browse)
    const c = el('button', 'ref', n);
    if (ctx.name) c.onclick = () => ctx.name(n);
    return c;
  };
  if (r.head === 'pass' || r.head === 'fail') {
    // ((pass NAME :tested N): r.name is the theorem's name, or a keyword's absence)
    const line = el('div', 'rtitle');
    line.append(el('span', r.head === 'pass' ? 'rkind ok' : 'rkind bad', r.head === 'pass' ? 'Passed' : 'Fails'));
    const tested = r.keys[':tested'] ?? (r.name === ':tested' ? r.args[0] : null);
    if (r.name && !r.name.startsWith(':')) line.append(code(r.name));
    if (tested) line.append(el('span', 'muted', `${tested} random tests`));
    card.append(line);
    const cx = r.keys[':counterexample'] ?? (r.name === ':counterexample' ? r.args[0] : null);
    if (cx) { card.append(el('span', 'muted', 'counterexample:')); card.append(table(bindings(cx))); }
    return card;
  }
  if (r.head === 'simp') {
    let x;
    try { [x] = readAll(text); } catch { return codeBlock(text, width); }
    const term = x.items[1] ? text.slice(x.items[1].start, x.items[1].end) : '';
    card.append(codeBlock(term, width));
    const rules = listItems(r.keys[':rules']);
    const d = el('div', 'rtitle');
    d.append(el('span', 'muted', rules.length ? 'by' : 'no rule applied'));
    rules.forEach((n) => d.append(named(n)));
    card.append(d);
    return card;
  }
  if (r.head === 'rules') {
    const d = el('div', 'rtitle');
    const all = r.args.map(listItems);
    const thms = all.filter((a) => a[0] === 'defthm').map((a) => a[1]);
    d.append(el('span', 'muted', 'its definition'), named(r.name));
    card.append(d);
    const t = el('div', 'rtitle');
    t.append(el('span', 'muted', thms.length ? 'and the theorems that rewrite its calls' : 'and no theorem rewrites its calls'));
    thms.forEach((n) => t.append(named(n)));
    card.append(t);
    return card;
  }
  return codeBlock(text, width);
}

function table(rows) {
  const t = el('table', 'bindings');
  for (const [n, v] of rows) {
    const tr = el('tr');
    const a = el('td'), b = el('td');
    a.append(code(n)); b.append(code(v));
    tr.append(a, b);
    t.append(tr);
  }
  return t;
}
