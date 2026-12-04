// The Canon editor: a CodeMirror document, checked by canon (wasm) in a
// worker after each pause in typing, then re-checked by mm0-c. The worker
// keeps what it checked above the first changed top-level form. Each item
// (defun, deftype, defalias, defthm, ..) gets a gutter marker; a click on it
// shows what canon printed about it. An error's :at underlines the expression
// it is about, and a hover there shows the error; an item that is well has
// no tip.
//
// Beside the code, a panel with three tabs:
// - Problems: every problem with, in one line, why; an item's
//   inspector (a click on its row or its marker) shows what canon printed
//   about it as cards (apps/web/report.js), a failed theorem's suggestions, each
//   with a button that adds it to the file (apps/web/suggest.js), and a proved
//   item's proof steps and MM0 (apps/web/steps.js).
// - Browse: the definitions the file sees, its own, Base's and the
//   built-ins (apps/web/library.js), searchable; F12 or Ctrl/Cmd-click on a name
//   in the code goes to its definition. In the code, a hover on a name says
//   what it is, and completion offers the names the file sees.
// - Console: queries (canon ask) with their answers kept above; an
//   expression runs in the chosen mode, eval by default (apps/web/query.js).

import { setup, EditorState, Prec, EditorView, keymap, StreamLanguage, commonLisp, hoverTooltip } from './vendor/codemirror.js';
import { highlight } from './highlight.js';
import { tabIndent } from './indent.js';
import { fileItems, parseLine, errorAt, readAll, offsetOf, extentAt, isPythonic } from './forms.js';
import { setItems, itemsField, statusGutter as gutterOf, decorations, details as hoverOf, markTheme, PROVED, LABEL, applyUnit as applyUnitIn, noteLine as noteLineIn } from './marks.js';
import { suggestions, addLemma, addHint, checkedText, checkedRank } from './suggest.js';
import { renderSteps } from './steps.js';
import { el, code, codeBlock, flat } from './render.js';
import { summary, renderLine, renderAnswer, reading, listItems, bindings } from './report.js';
import { library, search, rulesAbout, wordAt, describe, lookup, FORMS } from './library.js';
import { MODES, MODE_HELP, queryOf, complete, atInInput, remember } from './query.js';

const $ = (id) => document.getElementById(id);
const MAIN = 'main.lisp';
const EXAMPLES = [
  ['examples/rev.lisp', 'rev-rev: no helper lemma'],
  ['examples/rev.pythonic.lisp', 'rev-rev, in the pythonic syntax'],
  ['examples/sort.lisp', 'insertion sort over an order'],
  ['examples/rle.lisp', 'run-length encoding'],
  ['examples/merge.lisp', 'merge of ordered lists'],
  ['examples/broken.lisp', 'a counterexample and a checkpoint'],
  ['examples/store-types.lisp', 'AVL store: type lemmas'],
  ['examples/compiler-01.lisp', 'compiler pass 01 (mutual recursion)'],
];
const SAVED = 'canon-editor-text';
const UI = 'canon-editor-ui'; // {tab, width, closed, mode, kinds, file}
const HISTORY = 'canon-editor-console';
const ui = { tab: 'problems', width: null, closed: false, mode: 'eval', kinds: 'all', ...JSON.parse(localStorage.getItem(UI) ?? '{}') };
const saveUi = () => localStorage.setItem(UI, JSON.stringify(ui));

// ---------------------------------------------------------------------------
// Editor state: the items (ranges mapped through edits) and their results.

// (the gutter, the underlines and the hover are apps/web/marks.js's; a click on a
// marker opens the item in the Problems tab)
const statusGutter = gutterOf((view, e) => { inspect(view, e, { from: 'gutter' }); return true; });

const details = hoverOf((e) => {
  const n = suggestionsOf(e).reduce((k, c) => k + c.list.length, 0);
  return n ? [`Click the marker for ${n === 1 ? 'the suggestion' : `the ${n} suggestions`}, with buttons that add ${n === 1 ? 'it' : 'them'} to the file.`]
    : [];
});

const theme = EditorView.theme({
  '&': { backgroundColor: 'var(--code)', color: 'var(--fg)', fontSize: '13px', height: '100%' },
  '.cm-content': { fontFamily: 'var(--mono)', caretColor: 'var(--fg)' },
  '.cm-gutters': { backgroundColor: 'var(--panel)', color: 'var(--muted)', borderRight: '1px solid var(--line)' },
  '.cm-activeLine': { backgroundColor: 'transparent' },
  '.cm-flash': { backgroundColor: 'var(--sel)', transition: 'background-color 0.6s' },
});

// ---------------------------------------------------------------------------
// Checking: one worker for the whole session. Each check sends the text; the
// worker keeps the top-level forms above the first changed one (their items
// keep their markers and output here) and checks the rest one form at a time.

const module = WebAssembly.compileStreaming
  ? WebAssembly.compileStreaming(fetch(new URL('./canon.wasm', import.meta.url)))
  : fetch(new URL('./canon.wasm', import.meta.url)).then((r) => r.arrayBuffer()).then((b) => WebAssembly.compile(b));
const newWorker = () => new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
let worker = null, run = null, seq = 0;
// What each top-level form printed, by form index (kept across checks).
let outs = [];

// The items of `text`; an item of the same form and name as before keeps its
// result until the worker says how many forms it kept.
function itemsOf(text, old) {
  const { items, error } = fileItems(text);
  return {
    items: items.map((e) => {
      const o = old.find((x) => x.form === e.form && x.name === e.name && x.head === e.head);
      return o ? { ...e, state: o.state, lines: o.lines.slice(), warned: o.warned, at: o.at } : { ...e, state: 'running', lines: [], warned: false, at: null };
    }),
    syntax: error ? { from: error.pos, to: error.pos + 1, message: error.message } : null,
  };
}

async function check(view) {
  const text = view.state.doc.toString();
  // (an edit stops a check of suggestions in progress: its text is gone)
  if (vstate && vstate.text !== text) { vworker?.postMessage({ type: 'cancel' }); vstate = null; }
  localStorage.setItem(SAVED, text);
  showSyntax(text);
  if (!worker) {
    worker = newWorker();
    worker.onmessage = (e) => onMessage(view, e.data);
  }
  const st = itemsOf(text, view.state.field(itemsField).items);
  view.dispatch({ effects: setItems.of(st) });
  run = { seq: ++seq, t0: performance.now(), gate: null, finished: null, proveMs: 0, size: 0, verdict: null, kept: null, units: null };
  $('status').textContent = 'Checking…';
  renderBrowse(view);
  worker.postMessage({ type: 'edit', seq: run.seq, module: await module, files: { [MAIN]: text }, main: MAIN });
}

function update(view, f) {
  const { items, syntax } = view.state.field(itemsField);
  const next = items.map((e) => ({ ...e, lines: e.lines.slice() }));
  const s = f(next, syntax) ?? syntax;
  view.dispatch({ effects: setItems.of({ items: next, syntax: s }) });
  // (the open panel's theorem failed: check its suggestions, for this text)
  if (panel && next.some((x) => x.name === panel.name && x.head === 'defthm' && x.state === 'failed')) startVerify(view, panel.name);
  renderProblems(view);
}

// ---------------------------------------------------------------------------
// The panel: tabs (the ARIA tab pattern: one Tab stop, arrows move), its
// width (drag its edge, or arrows on it), hiding it. F6 moves the focus
// between the code and the panel; Ctrl-1/2/3 on a Mac and Alt-1/2/3
// elsewhere pick a tab (never Option-digit on a Mac, which types).

const TABS = ['problems', 'browse', 'console'];
const MAC = /Mac|iPhone|iPad/.test(navigator.platform);
function showTab(tab, focus = false) {
  ui.tab = tab; saveUi();
  for (const t of TABS) {
    const b = $(`tab-${t}`);
    b.setAttribute('aria-selected', String(t === tab));
    b.tabIndex = t === tab ? 0 : -1;
    $(`pane-${t}`).hidden = t !== tab;
  }
  setClosed(false);
  if (tab === 'browse') renderBrowseNow(view);
  if (focus === 'tab') $(`tab-${tab}`).focus();
  else if (focus) (tab === 'browse' ? $('browse-q') : tab === 'console' ? $('query') : paneFocus())?.focus();
}
for (const t of TABS) $(`tab-${t}`).onclick = () => showTab(t);
document.querySelector('[role=tablist]').onkeydown = (e) => {
  const k = TABS.indexOf(ui.tab);
  const to = { ArrowRight: (k + 1) % 3, ArrowLeft: (k + 2) % 3, Home: 0, End: 2 }[e.key];
  if (to == null || !e.target.matches('[role=tab]')) return;
  e.preventDefault();
  showTab(TABS[to], 'tab');
};
/** The first thing to focus in the Problems tab. */
const paneFocus = () => (selected ? $('inspector-back') : $('items-list').querySelector('button') ?? $('tab-problems'));

function setClosed(closed) {
  ui.closed = closed; saveUi();
  document.body.classList.toggle('side-closed', closed);
}
$('toggle-side').onclick = () => { setClosed(true); view.focus(); };
$('open-side').onclick = () => { setClosed(false); $(`tab-${ui.tab}`).focus(); };
const MIN_SIDE = 300;
function setWidth(w) {
  ui.width = Math.round(Math.min(Math.max(w, MIN_SIDE), window.innerWidth * 0.75));
  document.documentElement.style.setProperty('--side', `${ui.width}px`);
  const r = $('resize');
  r.setAttribute('aria-valuemin', String(MIN_SIDE));
  r.setAttribute('aria-valuemax', String(Math.round(window.innerWidth * 0.75)));
  r.setAttribute('aria-valuenow', String(ui.width));
}
if (ui.width) setWidth(ui.width);
$('resize').onpointerdown = (e) => {
  const bar = e.currentTarget;
  bar.setPointerCapture(e.pointerId);
  bar.classList.add('on');
  bar.onpointermove = (m) => setWidth(window.innerWidth - m.clientX);
  bar.onpointerup = () => { bar.onpointermove = null; bar.classList.remove('on'); saveUi(); };
};
$('resize').onkeydown = (e) => {
  const now = $('side').getBoundingClientRect().width;
  const step = e.shiftKey ? 80 : 20;
  const to = { ArrowLeft: now + step, ArrowRight: now - step, Home: window.innerWidth * 0.75, End: MIN_SIDE }[e.key];
  if (to == null) return;
  e.preventDefault();
  setWidth(to); saveUi();
};

/** Say `text` to a screen reader (a polite live region), once. */
let said = '';
function announce(text) {
  if (!text || text === said) return;
  said = text;
  $('announce').textContent = text;
}

// ---------------------------------------------------------------------------
// Problems: the items, and one item's inspector

let selected = null; // {name, head, form} of the item in the inspector, or null
let here = null; // the item the cursor is in (its row is marked)
const itemKey = (e) => `${e.form} ${e.head} ${e.name}`;
const findItem = (view, s) => s && (view.state.field(itemsField).items.find((x) => x.name === s.name && x.head === s.head) ?? null);
const isBad = (e) => e.state === 'failed' || e.state === 'rejected';
/** What the Problems tab lists: what failed, and what proved with warnings. */
const isListed = (e) => isBad(e) || e.warned;
const HEADS = { defun: 'def', defconstant: 'constant', defthm: 'theorem', deftest: 'test', deftype: 'type', defalias: 'alias', definterface: 'interface', defimpl: 'impl', import: 'import', 'in-theory': 'theory' };
const STATE_WORDS = { pending: 'not checked', running: 'checking', proved: 'proved; mm0-c is checking', accepted: 'proved', failed: 'not proved', rejected: 'rejected by mm0-c' };

/** Open item `e` in the Problems tab: what stopped it and its suggestions, or its proof. */
function inspect(view, e, { from } = {}) {
  selected = { name: e.name, head: e.head, form: e.form };
  if (e.head === 'defthm' && !PROVED.includes(e.state)) openSuggestions(view, e.name);
  else if (PROVED.includes(e.state) && e.name) openDetail(view, e);
  else { panel = null; detail = null; }
  showTab('problems');
  if (from !== 'gutter' && from !== 'key') reveal(view, e.from, e.to, from === 'list');
  renderProblems(view);
  // (from the list, the focus follows into the inspector; Esc goes back to the row)
  if (from === 'list') $('inspector-back').focus();
}

function closeInspector(view) {
  const was = selected;
  selected = null; panel = null; detail = null;
  renderProblems(view);
  const row = was && [...$('items-list').querySelectorAll('button.item')].find((b) => b.dataset.key === `${was.head} ${was.name}`);
  (row ?? paneFocus()).focus();
}

function reveal(view, from, to, flash = false) {
  const doc = view.state.doc;
  from = Math.min(from, doc.length);
  view.dispatch({ selection: { anchor: from }, effects: EditorView.scrollIntoView(from, { y: 'start', yMargin: 48 }) });
  if (flash) {
    const line = view.domAtPos(from)?.node?.parentElement?.closest('.cm-line');
    if (line) { line.classList.add('cm-flash'); setTimeout(() => line.classList.remove('cm-flash'), 700); }
  }
}

function renderProblems(view) {
  const { items, syntax } = view.state.field(itemsField);
  // (the item opened is gone from the file, as after a paste over it: back to the list)
  if (selected && !findItem(view, selected)) {
    const inside = $('inspector').contains(document.activeElement);
    selected = null; panel = null; detail = null;
    if (inside) queueMicrotask(() => paneFocus().focus());
  }
  const nBad = items.filter(isBad).length + (syntax ? 1 : 0);
  const nWarn = items.filter((e) => e.warned && !isBad(e)).length;
  // (the badge counts both, and is red only when something failed)
  $('problems-count').textContent = nBad + nWarn ? String(nBad + nWarn) : '';
  $('problems-count').classList.toggle('warn', !nBad && nWarn > 0);
  $('tab-problems').setAttribute('aria-label', nBad + nWarn ? `Problems, ${[nBad && `${nBad} failed`, nWarn && `${nWarn} with warnings`].filter(Boolean).join(', ')}` : 'Problems');
  $('inspector').hidden = !selected;
  $('items-scroll').hidden = !!selected;
  $('raw').hidden = !!selected;
  $('proof-row').hidden = !!selected;
  if (selected) renderInspector(view);
  else renderItems(view, items, syntax);
}

function renderItems(view, items, syntax) {
  const list = $('items-list');
  const focusKey = document.activeElement?.closest?.('#items-list') ? document.activeElement.dataset.key : null;
  list.replaceChildren();
  // (the problems and the warnings: what is proved cleanly is marked in the gutter)
  const shown = items.filter(isListed);
  const row = (cls, state, name, head, why, key, onclick, label) => {
    const li = el('li');
    const b = el('button', `item${cls}`);
    b.dataset.key = key;
    const dot = el('span', `dot s-${state}`);
    dot.setAttribute('aria-hidden', 'true');
    b.append(dot, el('span', 'name', name), el('span', 'head', head));
    if (why) b.append(el('span', 'why', why));
    b.setAttribute('aria-label', label);
    b.onclick = onclick;
    li.append(b);
    list.append(li);
    if (key === focusKey) b.focus();
  };
  if (syntax) {
    const line = view.state.doc.lineAt(Math.min(syntax.from, view.state.doc.length)).number;
    const msg = syntax.message.split('\n')[0];
    row(' bad', 'syntax', 'syntax', `line ${line}`, msg, 'syntax', () => { reveal(view, syntax.from, syntax.to, true); view.focus(); }, `Syntax error, line ${line}: ${msg}`);
  }
  if (!shown.length && !syntax) {
    const running = items.some((e) => e.state === 'running' || e.state === 'pending');
    list.append(el('li', 'empty', !items.length ? 'Nothing to check yet: write a defun or a defthm.' : running ? 'Checking…' : 'No problems.'));
  }
  for (const e of shown) {
    const why = summary(e) || (e.state === 'running' ? 'checking…' : e.state === 'pending' ? 'not checked' : '');
    const words = `${STATE_WORDS[e.state]}${e.warned ? ', with warnings' : ''}`;
    row(`${isBad(e) ? ' bad' : ''}${here && itemKey(here) === itemKey(e) ? ' here' : ''}`, `${e.state}${e.warned ? ' s-warn' : ''}`,
      e.name ?? e.head, HEADS[e.head] ?? e.head, why, `${e.head} ${e.name}`, () => inspect(view, e, { from: 'list' }),
      `${HEADS[e.head] ?? e.head} ${e.name ?? ''}: ${words}${why && why !== words ? `. ${why}` : ''}`);
  }
}

const codes = new Map(); // error code → {title, what}
const reportCtx = (view) => ({
  codes,
  goTo: (line, col, file) => {
    if (file) return;
    const p = offsetOf(view.state.doc.toString(), line, col);
    if (p != null) { reveal(view, p, p, true); view.focus(); }
  },
});
const codeEl = (t) => code(flat(t));

/**
 * The inspector: what stopped the item, in a few lines (the key
 * checkpoint's goal, the call it is stuck on; an error's message; a
 * counterexample), then its suggestions or its proof; the rest of what
 * canon printed (earlier checkpoints, the gate's line, codes) under Details.
 */
function renderInspector(view) {
  const e = findItem(view, selected);
  $('inspector-title').textContent = selected.name ?? selected.head;
  $('inspector-dot').className = `dot s-${e?.state ?? 'none'}${e?.warned ? ' s-warn' : ''}`;
  const st = $('inspector-state');
  st.textContent = e ? STATE_WORDS[e.state] + (e.warned ? ', with warnings' : '') : 'no longer in the file';
  st.classList.toggle('bad', !!e && isBad(e));
  const rep = $('inspector-report');
  rep.replaceChildren();
  const more = [];
  if (!e) rep.append(el('p', 'note', 'The item is no longer in the file.'));
  else {
    const rs = e.lines.map((l) => ({ l, r: reading(l) }));
    const cps = rs.filter((x) => x.r.head === 'checkpoint');
    let shown = 0;
    for (const { l, r } of rs) {
      if (r.head === 'false') {
        const s = el('section');
        // (a deftest without parameters: the two sides of its equation, when it is one)
        if (r.keys[':left'] != null) s.append(el('h2', null, 'False: the two sides differ'), bindingsTable([['left', r.keys[':left']], ['right', r.keys[':right']]]));
        else if (r.keys[':counterexample'] == null) s.append(el('h2', null, 'False: the test evaluates to false'));
        else s.append(el('h2', null, 'False: the tester found a counterexample'), bindingsTable(bindings(r.keys[':counterexample'])));
        rep.append(s); shown++;
      } else if (r.head === 'error' || r.head === 'warning') {
        rep.append(problemBox(view, r)); shown++;
      } else if (r.head === 'proven' && r.keys[':uses']) {
        const p = el('p', 'note');
        p.append('Proved using ');
        listItems(r.keys[':uses']).forEach((u, i) => { if (i) p.append(', '); p.append(refButton(view, u)); });
        rep.append(p); shown++;
      } else if (r.head === 'passed') {
        rep.append(el('p', 'note', r.keys[':tested'] ? `Passed: ${r.keys[':tested']} random cases. A deftest is run, not proved.` : 'Passed: evaluated once. A deftest is run, not proved.')); shown++;
      } else if (r.head !== 'checkpoint' && r.head !== 'proven') more.push(l);
    }
    if (cps.length) {
      rep.append(keyCheckpoint(cps[cps.length - 1].r)); shown++;
      for (const c of cps.slice(0, -1)) more.push(c.l);
      more.push(cps[cps.length - 1].l);
    }
    if (!shown && !(detail && PROVED.includes(e.state))) {
      rep.append(el('p', 'note', e.state === 'running' || e.state === 'pending' ? 'Checking…' : isBad(e) ? 'Not checked: an item before it failed.' : 'Checked, with nothing to report.'));
    }
  }
  const box = $('inspector-more');
  box.hidden = !more.length;
  $('inspector-more-body').replaceChildren(...more.map((l) => renderLine(l, reportCtx(view))));
  renderSuggestions(view);
  renderDetail(view);
}

/** The key checkpoint: where it is stuck, the goal there, and the call it waits on. */
function keyCheckpoint(r) {
  const s = el('section');
  const h = el('h2', null, 'Stuck at ');
  h.append(el('code', null, (r.keys[':goal-name'] ?? '').replace(/"/g, '')));
  s.append(h);
  const g = el('div', 'box goal');
  const row = (label, node) => g.append(el('span', 'lab', label), node);
  const where = listItems(r.keys[':where']);
  if (where.length) row('where', code(where.map((b) => listItems(b).join(' = ')).join(', ')));
  for (const hyp of listItems(r.keys[':hyps'])) row('given', codeEl(hyp));
  if (r.keys[':goal']) row('prove', codeEl(r.keys[':goal']));
  s.append(g);
  const cx = r.keys[':counterexample'];
  if (cx && !cx.startsWith('(none')) { s.append(el('p', 'why-stuck', 'This goal is false:'), bindingsTable(bindings(cx))); return s; }
  const b = listItems(r.keys[':blocked'])[0];
  if (b) {
    const call = listItems(b)[0];
    const br = reading(`(x ${b.slice(1)}`);
    const w = br.keys[':waits-on'], why = br.keys[':because'];
    const p = el('p', 'why-stuck');
    // ((f (g t)) :waits-on (g t) :because (variable t): (g t) can't open, as t is unknown)
    const v = why && /^\(variable (\S+)\)$/.exec(flat(why))?.[1];
    const stuck = w && w !== v ? w : call;
    p.append(codeEl(stuck));
    if (v) p.append(' can’t open: ', code(v), ' is unknown.');
    else if (w) p.append(' waits on ', codeEl(w), '.');
    s.append(p);
  }
  return s;
}

/** An error or a warning: its message, its code (hover for what it means), and its place. */
function problemBox(view, r) {
  const d = el('div', 'box');
  const head = el('div', 'rtitle');
  if (r.head === 'warning') head.append(el('span', 'rkind', 'Warning'));
  const c = r.keys[':code'];
  if (c) {
    const chip = el('span', 'chip code', c);
    const info = codes.get(c);
    if (info) { chip.title = `${c} ${info.title}: ${info.what}`; chip.setAttribute('aria-label', `${c}, ${info.title}`); }
    head.append(chip);
  }
  const at = r.keys[':at'] && listItems(r.keys[':at']);
  if (at?.length >= 2) {
    const [l, col] = at.slice(-2).map(Number);
    const file = at.length > 2 ? at[0].replace(/"/g, '') : null;
    if (file) head.append(el('span', 'note', `in ${file}, line ${l}`));
    else { const a = el('button', 'link', `line ${l}:${col}`); a.onclick = () => reportCtx(view).goTo(l, col); head.append(a); }
  }
  d.append(head);
  for (const s of r.strings) d.append(el('p', 'msg', s));
  return d;
}

function bindingsTable(rows) {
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

/** A name as a link-styled button: opens it in Browse. */
function refButton(view, name) {
  const b = el('button', 'ref', name);
  b.onclick = () => browseTo(view, name);
  return b;
}

$('inspector-back').onclick = () => closeInspector(view);

/** Move to the next (or previous) problem in the code, open it, and say what it is. */
function nextProblem(v, dir = 1) {
  const { items, syntax } = v.state.field(itemsField);
  const spots = items.filter(isListed).map((e) => ({ pos: e.at?.from ?? e.from, e }));
  if (syntax) spots.push({ pos: syntax.from, syntax });
  if (!spots.length) { announce('No problems.'); return true; }
  spots.sort((a, b) => a.pos - b.pos);
  const head = v.state.selection.main.head;
  const s = dir > 0 ? spots.find((x) => x.pos > head) ?? spots[0] : [...spots].reverse().find((x) => x.pos < head) ?? spots[spots.length - 1];
  v.dispatch({ selection: { anchor: s.pos }, scrollIntoView: true });
  if (s.e) { inspect(v, s.e, { from: 'key' }); announce(`${HEADS[s.e.head] ?? s.e.head} ${s.e.name}: ${summary(s.e) || STATE_WORDS[s.e.state]}`); }
  else announce(`Syntax error: ${s.syntax.message.split('\n')[0]}`);
  return true;
}

// ---------------------------------------------------------------------------
// Suggestions: a failed theorem's checkpoints suggest lemmas and hints, each
// printed as the text to add (the guide's Feedback). The inspector lists
// them for the theorem; a button makes the edit, in one transaction (so
// Ctrl/Cmd-Z undoes it), and the edit is checked as any is.

let panel = null; // {name, applied: message or null}

// Checking suggestions, on demand: when a failed theorem's panel opens, a
// second worker (its own canon instance, in the full suggestion mode) checks
// the forms up to it and tries each suggestion, one trial at a time
// (suggest.rs): the lemma proved, then the theorem with it. On demand, not
// in the background after every check: a trial costs up to a few seconds,
// a file may have many failed theorems, and only the one whose panel is
// open is wanted; the main check and mm0-c's verdict never wait for it, and
// an edit cancels it. Its result is kept for that text and theorem.
let vworker = null, vseq = 0;
let vstate = null; // {seq, name, text, phase: 'seeking'|'trying'|'done', k, n, lines}

async function startVerify(view, name) {
  const text = view.state.doc.toString();
  if (vstate && vstate.name === name && vstate.text === text) return;
  if (!vworker) {
    vworker = newWorker();
    vworker.onmessage = (e) => onVerify(view, e.data);
  }
  vstate = { seq: ++vseq, name, text, phase: 'seeking', k: 0, n: 0, lines: null };
  vworker.postMessage({ type: 'verify', seq: vstate.seq, module: await module, files: { [MAIN]: text }, main: MAIN, name });
}

function onVerify(view, m) {
  if (!vstate || m.seq !== vstate.seq) return;
  if (m.type === 'trials') { vstate.phase = 'trying'; vstate.n = m.n; }
  else if (m.type === 'trial') { vstate.k = m.k; }
  else if (m.type === 'verified') { vstate.phase = 'done'; vstate.lines = m.lines; }
  else if (m.type === 'error') { vstate.phase = 'done'; vstate.lines = []; console.error(m.message); }
  renderSuggestions(view);
}

/** The checkpoints of an item with suggestions: [{goalName, list}]. */
function suggestionsOf(e) {
  return e.lines.filter((l) => l.startsWith('(checkpoint ')).map(suggestions).filter((c) => c.list.length);
}

function openSuggestions(view, name) {
  panel = { name, applied: panel?.name === name ? panel.applied : null };
  detail = null;
  const e = view.state.field(itemsField).items.find((x) => x.name === name && x.head === 'defthm');
  if (e?.state === 'failed') startVerify(view, name);
}

function renderSuggestions(view) {
  const box = $('suggest');
  if (!panel) { box.hidden = true; return; }
  box.hidden = false;
  const title = $('suggest-title');
  title.textContent = 'Suggestions';
  const body = $('suggest-body');
  body.replaceChildren();
  if (panel.applied) body.append(el('p', 'applied', panel.applied));
  const e = view.state.field(itemsField).items.find((x) => x.name === panel.name && x.head === 'defthm');
  if (!e) { body.append(el('p', 'note', 'The theorem is no longer in the file.')); return; }
  if (e.state === 'running' || e.state === 'pending') { body.append(el('p', 'note', 'Checking…')); return; }
  if (e.state !== 'failed') { body.append(el('p', 'note', `${panel.name} is ${LABEL[e.state]}.`)); return; }
  // (the checked suggestions, once the trials for this text are done; until then the tested ones)
  const text = view.state.doc.toString();
  const v = vstate && vstate.name === panel.name && vstate.text === text ? vstate : null;
  const checked = v?.phase === 'done' && v.lines;
  const cps = checked ? v.lines.map(suggestions).filter((c) => c.list.length) : suggestionsOf(e);
  // (one list, the best first: what was checked to make the theorem prove, then the rest in checkpoint order)
  let all = cps.flatMap((c) => c.list.map((s) => ({ ...s, goalName: c.goalName })));
  if (checked) all = all.map((s, i) => [s, i]).sort((a, b) => checkedRank(a[0]) - checkedRank(b[0]) || a[1] - b[1]).map(([s]) => s);
  if (v && v.phase !== 'done') {
    body.append(el('p', 'note progress', v.phase === 'seeking' ? 'Checking the suggestions: checking the forms up to the theorem…' : `Checking the suggestions: ${v.k} of ${v.n} tried…`));
  }
  if (!all.length) { body.append(el('p', 'note', checked ? 'No suggestion helps.' : 'Its checkpoints suggest nothing to add.')); return; }
  const best = all[0];
  if (checked && best.checked?.includes('makes-theorem-prove')) title.textContent = best.kind === 'lemma' ? 'This lemma makes it prove' : 'This hint makes it prove';
  else if (!checked) title.textContent = 'Suggestions, tested but not yet tried';
  const card = (s) => {
    const c = el('div', 'card');
    c.append(codeBlock(s.kind === 'lemma' ? s.defthm : s.entry, 60));
    const row = el('div', 'row');
    const b = el('button', s === best && checked && best.checked?.includes('makes-theorem-prove') ? 'primary' : null, s.kind === 'lemma' ? 'Add lemma' : 'Add hint');
    b.onclick = () => acceptSuggestion(view, e, s);
    row.append(b, el('span', 'what', (s.kind === 'hint' ? `on "${s.goal}": ` : '') + checkedText(s, panel.name)));
    c.append(row);
    return c;
  };
  body.append(card(best));
  if (all.length > 1) {
    const d = el('details', 'more');
    d.append(el('summary', null, `${all.length - 1} more suggestion${all.length > 2 ? 's' : ''}`));
    const l = el('div', 'list');
    all.slice(1).forEach((s) => l.append(card(s)));
    d.append(l);
    body.append(d);
  }
}

async function acceptSuggestion(view, e, s) {
  const shown = view.state.doc.toString();
  if (isPythonic(shown)) {
    // (a suggestion is sexpr: it is added to the file as sexpr, and the file shown as pythonic again)
    const sx = await convertText(shown, 'sexpr');
    const item = sx.ok && fileItems(sx.text).items.find((x) => x.name === e.name && x.head === 'defthm');
    const edit = item && (s.kind === 'lemma' ? addLemma(sx.text, item.from, s.defthm) : addHint(sx.text, item.from, s.goal, s.key, s.value));
    const py = edit && await convertText(sx.text.slice(0, edit.from) + edit.insert + sx.text.slice(edit.to), 'pythonic');
    if (view.state.doc.toString() !== shown) return;
    if (!py?.ok) {
      panel.applied = edit ? 'The suggestion could not be added to this file.' : `${s.entry ?? s.name} is in the file already.`;
      renderSuggestions(view);
      return;
    }
    panel.applied = s.kind === 'lemma'
      ? `Added the lemma ${s.name} before ${e.name}. Ctrl/Cmd-Z undoes it.`
      : `Added ${s.key} ${s.value} on "${s.goal}" to the hints of ${e.name}. Ctrl/Cmd-Z undoes it.`;
    view.dispatch({ changes: { from: 0, to: shown.length, insert: py.text }, userEvent: 'input.suggest' });
    view.focus();
    clearTimeout(timer);
    check(view);
    return;
  }
  const text = shown;
  // (the theorem's form where it is now)
  const item = fileItems(text).items.find((x) => x.name === e.name && x.head === 'defthm');
  if (!item) return;
  const edit = s.kind === 'lemma' ? addLemma(text, item.from, s.defthm) : addHint(text, item.from, s.goal, s.key, s.value);
  if (!edit) {
    panel.applied = `${s.entry ?? s.name} is in the file already.`;
    renderSuggestions(view);
    return;
  }
  panel.applied = s.kind === 'lemma'
    ? `Added the lemma ${s.name} before ${e.name}. Ctrl/Cmd-Z undoes it.`
    : `Added ${s.key} ${s.value} on "${s.goal}" to the hints of ${e.name}. Ctrl/Cmd-Z undoes it.`;
  view.dispatch({ changes: edit, userEvent: 'input.suggest', scrollIntoView: true, selection: { anchor: edit.from + edit.insert.length } });
  view.focus();
  clearTimeout(timer);
  check(view);
}
$('suggest-close').onclick = () => { panel = null; renderSuggestions(view); };

// ---------------------------------------------------------------------------
// A proved item's details, on demand: the steps by which the waterfall
// proved a theorem (its `canon check --steps` record) and the MM0 the item
// added (`--mm0`). The worker answers from the forms it has checked: after
// an edit, a kept form's are those it kept (ADR 0005), and a form checked
// again is asked again once it is proved.

let detail = null; // {name, head, tab, data: {steps, mm0} | null, asked}

function openDetail(view, e) {
  const tab = detail?.name === e.name ? detail.tab : (e.head === 'defthm' ? 'steps' : 'mm0');
  detail = { name: e.name, head: e.head, form: e.form, tab, data: detail?.name === e.name ? detail.data : null, asked: false };
  panel = null;
}

function renderDetail(view) {
  const box = $('detail');
  if (!detail) { box.hidden = true; return; }
  box.hidden = false;
  $('detail-title').textContent = detail.head === 'defthm' ? 'Proof' : 'MM0';
  for (const t of ['steps', 'mm0']) {
    const b = $(`detail-tab-${t}`);
    b.classList.toggle('on', detail.tab === t);
    b.hidden = t === 'steps' && detail.head !== 'defthm';
  }
  const body = $('detail-body');
  body.replaceChildren();
  const e = view.state.field(itemsField).items.find((x) => x.name === detail.name && x.head === detail.head);
  if (!e) { body.append(el('p', 'note', 'The item is no longer in the file.')); return; }
  if (!PROVED.includes(e.state)) {
    body.append(el('p', 'note', e.state === 'running' || e.state === 'pending' ? 'Checking…' : `${detail.name} is ${LABEL[e.state]}: there are no proof steps to show.`));
    return;
  }
  if (!detail.data) {
    if (!detail.asked && worker) { detail.asked = true; worker.postMessage({ type: 'detail', name: detail.name }); }
    body.append(el('p', 'note', 'Loading…'));
    return;
  }
  if (detail.tab === 'steps') {
    if (!detail.data.steps) { body.append(el('p', 'note', 'No proof record: the item is no theorem, or it was proved before this check began.')); return; }
    body.append(el('p', 'note', 'How the waterfall proved it, as ACL2 prints a proof: each goal by name, what simplification used, the inductions and their cases, the clauses pushed and what was done to them. The same as canon check FILE --steps.'));
    body.append(renderSteps(detail.data.steps));
  } else {
    if (!detail.data.mm0) { body.append(el('p', 'note', 'Nothing to show.')); return; }
    body.append(el('p', 'note', 'The statements its form added to the proof, as in the .mm0 text, and its proof, cut short. "Download proof" gives the whole .mmb and .mm0; canon check FILE --mm0 NAME prints this.'));
    body.append(el('pre', 'mm0', detail.data.mm0));
  }
}
for (const t of ['steps', 'mm0']) $(`detail-tab-${t}`).onclick = () => { if (detail) { detail.tab = t; renderDetail(view); } };
$('detail-close').onclick = () => { detail = null; renderDetail(view); };

function showOut() {
  const lines = [...outs.flat(), ...(run.finished ?? [])];
  if (run.verdict) lines.push(run.verdict.ok ? `(verdict ${MAIN} ${run.gate?.verdict === 'PROVEN' ? 'PROVEN' : 'OPEN'})` : `(verdict ${MAIN} (rejected ${JSON.stringify(run.verdict.output.trim().slice(0, 500))}) OPEN)`);
  $('out').textContent = lines.map((l) => l + '\n').join('');
}

// (a line canon printed, and one form's output, noted on the items: apps/web/marks.js)
const noteLine = (view, items, syntax, text) => noteLineIn(view, items, syntax, text, MAIN);
const applyUnit = (view, items, syntax, unit, printed, status) => applyUnitIn(view, items, syntax, unit, printed, status, MAIN);

function onMessage(view, m) {
  if (m.type === 'library') { onLibrary(view, m); return; }
  // (an older edit's messages are dropped: a resume carries the outputs of
  // the forms the worker kept, so nothing from an older check is needed)
  if (m.seq !== undefined && m.seq !== run.seq) return;
  if (m.type === 'detail') {
    if (detail?.name === m.name) { detail.data = { steps: m.steps, mm0: m.mm0 }; detail.asked = false; renderDetail(view); }
    return;
  }
  if (m.type === 'resume') {
    run.kept = m.kept; run.units = m.units;
    outs = (m.outputs ?? []).map((o) => (o ? [...o.printed] : []));
    // (an item whose form is checked again is asked again when it is proved)
    if (detail) {
      const e = view.state.field(itemsField).items.find((x) => x.name === detail.name && x.head === detail.head);
      if (!e || e.form >= m.kept) { detail.data = null; detail.asked = false; }
    }
    // (every item's result is rebuilt: the kept forms' from the checker's own
    // outputs, and the forms from the first changed one on are checked again)
    update(view, (items, syntax) => {
      const before = new Map(items.map((e) => [`${e.form} ${e.head} ${e.name}`, e.state]));
      for (const e of items) { e.state = 'running'; e.lines = []; e.warned = false; e.at = null; }
      (m.outputs ?? []).forEach((o, k) => { if (o) syntax = applyUnit(view, items, syntax, k, o.printed, o.status); });
      // (a kept form that was accepted stays accepted: mm0-c accepted the
      // proof it is part of, and it is unchanged; the new verdict follows)
      for (const e of items) if (e.form < m.kept && e.state === 'proved' && before.get(`${e.form} ${e.head} ${e.name}`) === 'accepted') e.state = 'accepted';
      return syntax;
    });
    showOut();
  } else if (m.type === 'step') {
    outs[m.unit] = [...m.printed];
    update(view, (items, syntax) => applyUnit(view, items, syntax, m.unit, m.printed, m.status));
    showOut();
  } else if (m.type === 'proved') {
    run.proveMs = m.ms; run.size = m.size; run.finished = m.lines;
    update(view, (items, syntax) => {
      for (const t of m.lines) {
        const l = parseLine(t);
        if (l.head === 'gate') run.gate = l;
        else syntax = noteLine(view, items, syntax, t);
      }
      // (a file that does not load lists no items: what it names failed, the rest is unchecked)
      for (const e of items) if (e.state === 'running') e.state = m.size ? 'proved' : 'pending';
      // (the check is complete: an underline stays only on an item this
      // check's output reports an error for; one left by an older check,
      // or by a step that arrived after an edit, is cleared. An item's own
      // error may name a part of it, as a constructor that clashes: the
      // item holds that error among its lines.)
      const errs = new Set([...outs.flat(), ...m.lines].map(parseLine).filter((l) => l.head === 'error').map((l) => l.name));
      const holdsError = (e) => e.lines.some((t) => /^\(error\b/.test(t));
      // (an item that failed with no error of its own keeps its name underlined)
      for (const e of items) if (e.at && !errs.has(e.name) && !holdsError(e) && !(e.at.name && e.state === 'failed')) e.at = null;
      return syntax;
    });
    showOut();
  } else if (m.type === 'verdict') {
    run.verdict = m;
    update(view, (items) => { for (const e of items) if (e.state === 'proved' || e.state === 'accepted') e.state = m.ok ? 'accepted' : 'rejected'; });
    showOut();
  } else if (m.type === 'error') {
    $('out').textContent += `internal error: ${m.message}\n`;
    console.error(m.message);
    // (the form being checked failed, with the reason, and the check stopped
    // there: what is below it is not checked. In the browser the stack is
    // far smaller than canon's on the command line, so a looping rule runs
    // out of it before the prover's own step limit stops it.)
    const stack = /Maximum call stack|too much recursion|stack overflow/i.test(m.message);
    const why = stack
      ? 'the prover ran out of stack in the browser: a rule probably loops (canon check on the command line reports where)'
      : `internal error: ${m.message.split('\n')[0]}`;
    update(view, (items) => {
      for (const e of items) {
        if (e.state !== 'running') continue;
        if (m.unit != null && e.form === m.unit) { e.state = 'failed'; e.lines = [`(error ${e.name ?? e.head} ${JSON.stringify(why)})`]; } else e.state = 'pending';
      }
    });
    run.stopped = why;
  } else if (m.type === 'session') {
    download('session.mm0', m.mm0, 'text/plain');
    if (m.mmb) download('session.mmb', m.mmb, 'application/octet-stream');
    return;
  }
  status(view);
}

function status(view) {
  const { items, syntax } = view.state.field(itemsField);
  const n = (s) => items.filter((e) => e.state === s).length;
  const thms = items.filter((e) => e.head === 'defthm');
  const parts = [];
  if (syntax) parts.push(`syntax error: ${syntax.message.split('\n')[0]}`);
  if (n('running')) parts.push(`checking… ${((performance.now() - run.t0) / 1000).toFixed(0)} s`);
  else if (run.stopped) parts.push(`stopped: ${run.stopped}${n('pending') ? `; ${n('pending')} items below it not checked` : ''}`);
  else if (run.gate) {
    const proved = thms.filter((e) => e.state === 'accepted' || e.state === 'proved').length;
    parts.push(`${proved} of ${thms.length} theorems proved`);
    if (n('failed')) parts.push(`${n('failed')} items not proved`);
    if (run.verdict) parts.push(run.verdict.ok ? `mm0-c accepted the proof (${(run.size / 1024).toFixed(0)} KB, ${(run.verdict.ms / 1000).toFixed(1)} s)` : 'mm0-c REJECTED the proof');
    else if (run.size) parts.push('mm0-c is checking…');
    parts.push(`prover ${(run.proveMs / 1000).toFixed(1)} s` + (run.kept ? ` (${run.kept} of ${run.units} forms kept)` : ''));
  }
  $('status').textContent = parts.join(' · ');
  updateVerified(n('running') > 0);
  // (a finished check, said once: how many proved, and mm0-c's verdict)
  if (!n('running') && run.gate && (run.verdict || !run.size) && run.said !== run.seq) {
    run.said = run.seq;
    const bad = items.filter(isBad).length + (syntax ? 1 : 0);
    const warned = items.filter((e) => e.warned && !isBad(e)).length;
    const proved = thms.filter((e) => PROVED.includes(e.state)).length;
    announce(`Checked: ${proved} of ${thms.length} theorems proved${bad ? `, ${bad} problem${bad === 1 ? '' : 's'}` : ''}${warned ? `, ${warned} with warnings` : ''}.${run.verdict ? (run.verdict.ok ? ' Verified by mm0-c.' : ' mm0-c rejected the proof.') : ''}`);
  }
}

/** The header's mark: verified, checking, or rejected (by mm0-c; the header does not name it, the panel and the status line do). */
function updateVerified(running) {
  const v = $('verified'), t = $('verified-text');
  v.classList.remove('checking', 'bad');
  if (!run || running || (run.size && !run.verdict)) { v.classList.add('checking'); t.textContent = 'checking'; }
  else if (run.verdict?.ok) t.textContent = 'verified';
  else if (run.verdict) { v.classList.add('bad'); t.textContent = 'proof rejected'; }
  else { v.classList.add('checking'); t.textContent = 'nothing verified'; }
}
setInterval(() => run && $('status').textContent.startsWith('checking') && status(view), 1000);

// ---------------------------------------------------------------------------
// Browse: the definitions the file sees. Read from the text after each
// edit (apps/web/library.js), so they are there before the check finishes; a
// file item's marker state is shown beside it.

let baseText = null; // Base's source, from the wasm canon
let openDefs = new Set(); // `${group} ${kind} ${name}` of the expanded entries
let browseQuery = '';
const KINDS = {
  all: null,
  types: new Set(['type', 'constructor', 'alias']),
  functions: new Set(['function', 'constant', 'method', 'operator', 'form']),
  theorems: new Set(['theorem']),
  interfaces: new Set(['interface', 'impl', 'method']),
};
const KIND_LABEL = { type: 'type', constructor: 'ctor', alias: 'alias', function: 'def', constant: 'const', theorem: 'thm', interface: 'iface', method: 'method', impl: 'impl', operator: 'op', form: 'form' };
const GROUPS = [['file', 'This file'], ['base', 'Base library'], ['builtin', 'Built in']];
const defKey = (d) => `${d.group} ${d.kind} ${d.name}`;

function onLibrary(view, m) {
  baseText = m.base;
  for (const c of m.codes) codes.set(c.code, c);
  renderBrowse(view);
  renderProblems(view);
}

for (const k of Object.keys(KINDS)) {
  const b = el('button', null, k[0].toUpperCase() + k.slice(1));
  b.dataset.kind = k;
  b.onclick = () => { ui.kinds = k; saveUi(); renderBrowse(view); };
  $('browse-kinds').append(b);
}
$('browse-q').oninput = () => { browseQuery = $('browse-q').value; renderBrowse(view); };
$('browse-q').onkeydown = (e) => {
  if (e.key === 'Enter') { const first = $('browse-list').querySelector('.def > .line'); first?.click(); }
  if (e.key === 'Escape') { $('browse-q').value = ''; browseQuery = ''; renderBrowse(view); }
};

let browseTimer = null;
function renderBrowse(view) {
  if (!view || $('pane-browse').hidden) return;
  clearTimeout(browseTimer);
  browseTimer = setTimeout(() => renderBrowseNow(view), 30);
}

function renderBrowseNow(view) {
  for (const b of $('browse-kinds').children) b.setAttribute('aria-pressed', String(b.dataset.kind === ui.kinds));
  const text = view.state.doc.toString();
  const all = library(text, baseText);
  const shown = search(all, browseQuery, KINDS[ui.kinds]);
  const items = view.state.field(itemsField).items;
  const list = $('browse-list');
  const scroll = list.scrollTop;
  list.replaceChildren();
  if (!shown.length) list.append(el('p', 'empty', browseQuery ? `Nothing matches “${browseQuery}”.` : 'Nothing here.'));
  for (const [g, label] of GROUPS) {
    const ds = shown.filter((d) => d.group === g);
    if (!ds.length) continue;
    const box = el('details', 'group');
    box.open = true;
    box.append(el('summary', null, `${label} · ${ds.length}`));
    const ul = el('ul', 'defs');
    for (const d of ds) ul.append(defRow(view, d, all, items));
    box.append(ul);
    list.append(box);
  }
  list.scrollTop = scroll;
}

function defRow(view, d, all, items) {
  const li = el('li', 'def');
  const open = openDefs.has(defKey(d));
  li.classList.toggle('open', open);
  const line = el('button', 'line');
  line.setAttribute('aria-expanded', String(open));
  const it = d.group === 'file' ? items.find((x) => x.name === d.name && x.from === d.from) ?? items.find((x) => x.name === (d.parent ?? d.name)) : null;
  // (only a problem is marked here: Problems and the gutter show the rest)
  const dot = el('span', `dot s-${it && isBad(it) ? it.state : 'none'}`);
  dot.setAttribute('aria-hidden', 'true');
  line.append(dot, el('span', 'kind', KIND_LABEL[d.kind] ?? d.kind), el('span', 'name', d.name ?? '?'));
  const sig = el('span', 'sig');
  sig.append(code(d.kind === 'function' || d.kind === 'method' ? d.sig.replace(/^\(\S+ ?/, '(') : d.sig));
  line.append(sig);
  line.setAttribute('aria-label', `${d.kind} ${d.name}${it ? `, ${STATE_WORDS[it.state]}` : ''}: ${d.sig}`);
  line.onclick = () => {
    if (open) openDefs.delete(defKey(d)); else openDefs.add(defKey(d));
    renderBrowseNow(view);
    [...$('browse-list').querySelectorAll('.def > .line')].find((b) => b.getAttribute('aria-label') === line.getAttribute('aria-label'))?.focus();
  };
  li.append(line);
  if (!open) return li;
  // (opened: its signature, its doc, the theorems about it, and where it is)
  const more = el('div', 'more');
  if (d.doc) more.append(el('p', null, d.doc));
  more.append(d.kind === 'theorem' && d.vars ? codeBlock(`(defthm ${d.name} (${d.vars}) ${d.sig})`, 56) : code(d.sig, 'pre'));
  const refs = el('div', 'refs');
  const related = d.kind === 'type' ? all.filter((x) => x.kind === 'constructor' && x.parent === d.name && x.group === d.group)
    : ['function', 'operator', 'method'].includes(d.kind) ? rulesAbout(all, d.name) : [];
  if (related.length) {
    refs.append(el('span', 'muted', d.kind === 'type' ? 'Constructors:' : 'Rules about it:'));
    for (const x of related) refs.append(refButton(view, x.name));
  }
  if (d.group === 'file') {
    refs.append(el('span', 'spacer'));
    const go = el('button', 'link', `Go to line ${view.state.doc.lineAt(Math.min(d.from, view.state.doc.length)).number}`);
    go.onclick = () => { reveal(view, d.from, d.to, true); view.focus(); };
    refs.append(go);
  }
  if (refs.childNodes.length) more.append(refs);
  if (d.src && d.group === 'base') {
    const s = el('details', 'more');
    s.append(el('summary', null, 'Source'), code(d.src, 'pre'));
    more.append(s);
  }
  li.append(more);
  return li;
}

/** Show definition `name` in the Browse tab (expanded), or go to it in the file. Returns whether it was found. */
function browseTo(view, name, group = null) {
  const all = library(view.state.doc.toString(), baseText);
  const d = all.find((x) => x.name === name && (!group || x.group === group) && x.kind !== 'constructor') ?? all.find((x) => x.name === name);
  if (!d) return false;
  openDefs.add(defKey(d));
  browseQuery = name; $('browse-q').value = name;
  ui.kinds = 'all';
  showTab('browse');
  renderBrowseNow(view);
  return true;
}

/** Go to the definition of the name at `pos`: in the file, or in Browse. */
function goToDefinition(view, pos) {
  const name = wordAt(view.state.doc.toString(), pos);
  if (!name) return false;
  const all = library(view.state.doc.toString(), baseText);
  const d = all.find((x) => x.name === name && x.group === 'file');
  if (d && !(pos >= d.from && pos <= d.to && d.kind !== 'constructor')) { reveal(view, d.from, d.to, true); return true; }
  return browseTo(view, name);
}

function insertAtCursor(view, text) {
  const { from, to } = view.state.selection.main;
  view.dispatch({ changes: { from, to, insert: text }, selection: { anchor: from + text.length } });
  view.focus();
}

// ---------------------------------------------------------------------------
// Console: queries on the current text, in a worker of their own (kept
// between queries; Stop ends it). The entries are kept in localStorage.

let log = JSON.parse(localStorage.getItem(HISTORY) ?? '[]'); // [{input, query, mode, lines, ok, ms}]
let history = log.map((x) => x.input);
let hpos = null; // the position in `history` while ↑/↓ walk it
let qworker = null, qid = 0, qrun = null; // qrun: the entry being answered
const saveLog = () => localStorage.setItem(HISTORY, JSON.stringify(log.slice(-50)));

for (const m of MODES) {
  const b = el('button', null, m);
  b.dataset.mode = m;
  b.title = MODE_HELP[m];
  b.onclick = () => { ui.mode = m; saveUi(); renderModes(); $('query').focus(); };
  $('console-modes').append(b);
}
function renderModes() {
  for (const b of $('console-modes').children) b.setAttribute('aria-pressed', String(b.dataset.mode === ui.mode));
  $('console-help').textContent = MODE_HELP[ui.mode];
}

/** Put `text` in the console's input in `mode` (the caret `caret` from its end). */
function toConsole(view, text, mode = ui.mode, caret = 0) {
  ui.mode = mode; saveUi(); renderModes();
  showTab('console');
  const q = $('query');
  q.value = text;
  grow();
  q.focus();
  q.setSelectionRange(text.length + caret, text.length + caret);
}

async function runQuery(view, input, mode = ui.mode) {
  const r = queryOf(input, mode);
  if (r.error) { $('query').classList.add('bad'); $('query').title = r.error; return; }
  $('query').classList.remove('bad'); $('query').title = '';
  showTab('console');
  history = remember(history, input.trim()); hpos = null;
  if (qrun) stopQuery();
  const entry = { input: input.trim(), query: r.query, mode: r.mode, lines: [], ok: null, ms: null, id: ++qid };
  log.push(entry);
  qrun = entry;
  renderConsole(view);
  if (!qworker) {
    qworker = newWorker();
    qworker.onmessage = (e) => onAnswer(view, e.data);
  }
  qworker.postMessage({ type: 'ask', id: entry.id, module: await module, files: { [MAIN]: view.state.doc.toString() }, main: MAIN, query: r.query });
}

function onAnswer(view, m) {
  const entry = qrun;
  if (!entry || (m.id !== undefined && m.id !== entry.id)) return;
  if (m.type === 'line') { entry.lines.push(m.text); return; }
  if (m.type === 'answered' || m.type === 'error') {
    entry.ok = m.type === 'answered' && m.ok;
    entry.ms = m.ms ?? null;
    if (m.type === 'error') entry.lines.push(`(error query :code E000 ${JSON.stringify(String(m.message).split('\n')[0])})`);
    qrun = null;
    saveLog();
    renderConsole(view);
  }
}

function stopQuery() {
  qworker?.terminate();
  qworker = null;
  if (qrun) { qrun.ok = false; qrun.lines.push('(stopped)'); qrun = null; }
}

function renderConsole(view) {
  const box = $('console-log');
  box.replaceChildren();
  if (!log.length) {
    const p = el('div', 'empty');
    p.append('Run an expression on the file: ', code('(rev (list 1 2 3))'), '. ', el('br'), 'Or test a statement, simplify a term, or list the rules about a def: pick the mode below.');
    box.append(p);
  }
  for (const entry of log) {
    const d = el('div', `entry${entry === qrun ? ' running' : ''}`);
    const q = el('div', 'q');
    q.append(el('span', 'prompt', '›'), el('span', 'chip', entry.mode), code(entry.input), el('span', 'spacer'));
    if (entry.ms != null) q.append(el('span', 'time', `${entry.ms < 1000 ? `${Math.round(entry.ms)} ms` : `${(entry.ms / 1000).toFixed(1)} s`}`));
    const acts = el('span', 'acts');
    const again = el('button', 'link', 'run again');
    again.onclick = () => runQuery(view, entry.input, entry.mode);
    const edit = el('button', 'link', 'edit');
    edit.onclick = () => toConsole(view, entry.input, entry.mode);
    acts.append(again, edit);
    q.append(acts);
    d.append(q);
    const a = el('div', 'a');
    if (entry === qrun) {
      a.append('running… ');
      const stop = el('button', 'link', 'stop');
      stop.onclick = () => { stopQuery(); renderConsole(view); };
      a.append(stop);
    } else {
      for (const l of entry.lines) {
        const p = parseLine(l);
        if (p.head === 'error') {
          const at = atInInput(errorAt(l), entry.input, entry.query);
          // (the expression the error is about, underlined in the query as typed)
          const pos = at && offsetOf(entry.input, at.line, at.col);
          if (pos != null) {
            const end = extentAt(entry.input, pos);
            const shown = el('code', 'canon');
            const bad = code(entry.input.slice(pos, end), 'span', 'err');
            shown.append(code(entry.input.slice(0, pos), 'span', ''), bad, code(entry.input.slice(end), 'span', ''));
            q.children[2].replaceWith(shown);
          }
          a.append(problemBox(view, reading(l.replace(/\s*:at \([^)]*\)/, ''))));
        } else a.append(renderAnswer(l, { codes, name: (n) => browseTo(view, n) }));
      }
      if (!entry.lines.length) a.append(el('span', 'note', entry.ok ? '(no answer)' : '(failed)'));
    }
    d.append(a);
    box.append(d);
  }
  if (log.length) {
    const clear = el('button', 'link', 'Clear the console');
    clear.style.margin = '8px 12px';
    clear.onclick = () => { log = []; saveLog(); renderConsole(view); };
    box.append(clear);
  }
  const s = $('console-scroll');
  s.scrollTop = s.scrollHeight;
}

function grow() {
  const q = $('query');
  q.style.height = 'auto';
  q.style.height = `${Math.min(q.scrollHeight + 2, 160)}px`;
}
$('query').oninput = () => { grow(); $('query').classList.remove('bad'); hpos = null; };
$('query').onkeydown = (e) => {
  const q = $('query');
  if (e.key === 'Enter' && !e.shiftKey) {
    // (a list still open: a new line, as in a REPL)
    if (!complete(q.value)) return;
    e.preventDefault();
    if (q.value.trim()) { runQuery(view, q.value); q.value = ''; grow(); }
  } else if (e.key === 'ArrowUp' && !q.value.slice(0, q.selectionStart).includes('\n') && history.length) {
    e.preventDefault();
    hpos = hpos == null ? history.length - 1 : Math.max(0, hpos - 1);
    q.value = history[hpos]; grow();
  } else if (e.key === 'ArrowDown' && hpos != null && !q.value.slice(q.selectionEnd).includes('\n')) {
    e.preventDefault();
    hpos++;
    q.value = hpos < history.length ? history[hpos] : '';
    if (hpos >= history.length) hpos = null;
    grow();
  } else if (e.key === 'Escape') { view.focus(); }
};
$('console-run').onclick = () => { const q = $('query'); if (q.value.trim()) { runQuery(view, q.value); q.value = ''; grow(); } };

/** The expression to run from the code: the selection, or the smallest list around the cursor. */
function expressionAt(view) {
  const { from, to } = view.state.selection.main;
  const text = view.state.doc.toString();
  if (to > from) return text.slice(from, to);
  let forms;
  try { forms = readAll(text); } catch { return null; }
  let best = null;
  const walk = (xs) => { for (const f of xs) if (f.kind === 'list' && f.start <= from && from <= f.end) { best = f; walk(f.items); } };
  walk(forms);
  return best && text.slice(best.start, best.end);
}

// ---------------------------------------------------------------------------
// The editor

let timer = null;
const schedule = (v, ms = 600) => { clearTimeout(timer); timer = setTimeout(() => check(v), ms); };

// (the item the cursor is in: its row in Problems is marked; on an
// underlined error, after a pause, the error is said)
let sayTimer = null;
function cursorMoved(v) {
  const pos = v.state.selection.main.head;
  const e = v.state.field(itemsField).items.find((x) => x.from <= pos && pos <= x.to) ?? null;
  clearTimeout(sayTimer);
  const under = v.state.field(itemsField).items.find((x) => x.at && x.at.from <= pos && pos <= x.at.to && isBad(x));
  if (under && v.hasFocus) sayTimer = setTimeout(() => announce(`${under.name}: ${summary(under) || STATE_WORDS[under.state]}`), 400);
  if ((e && itemKey(e)) !== (here && itemKey(here))) {
    here = e;
    if (!selected && !$('pane-problems').hidden) renderProblems(v);
  }
}

// ---------------------------------------------------------------------------
// Names in the code: a hover shows what a name is (its signature, where it is
// defined, its doc and, for a def, the theorems about it), and completion
// (Ctrl-Space, or as you type) offers every name the file sees, from the same
// reading as Browse (apps/web/library.js), so both work while the file does not
// check yet.

/** Whether offset `col` of `line` is in a comment or a string. */
function inCommentOrString(line, col) {
  let str = false;
  for (let i = 0; i < col && i < line.length; i++) {
    const c = line[i];
    if (str) { if (c === '\\') i++; else if (c === '"') str = false; }
    else if (c === '"') str = true;
    else if (c === ';') return true;
  }
  return str;
}

/** The names the file sees, with the forms and hint keys: the file's own first. */
function names(state) {
  const seen = new Set();
  return [...library(state.doc.toString(), baseText), ...FORMS].filter((e) => e.name && !seen.has(e.name) && seen.add(e.name));
}

/** A hover's or a completion's details for entry `e`. */
function describeDom(e, entries) {
  const d = describe(e, entries);
  const box = el('div', 'name-doc');
  box.append(code(d.sig, 'pre'), el('div', 'name-about', d.about));
  if (d.doc) box.append(el('div', 'name-text', d.doc));
  return box;
}

// (quiet: the list comes after a pause in typing, from a name's second
// character on, or at once on Ctrl-Space; a name's hover after the mouse
// has rested on it)
const COMPLETE_AFTER = 400, HOVER_AFTER = 700;

const nameHover = hoverTooltip((view, pos) => {
  const text = view.state.doc.toString();
  const line = view.state.doc.lineAt(pos);
  if (inCommentOrString(line.text, pos - line.from)) return null;
  const word = wordAt(text, pos);
  if (!word) return null;
  // (an item's own head and name: nothing, it is being defined right there)
  const { items } = view.state.field(itemsField);
  if (items.some((x) => pos >= x.from && pos <= x.to && view.state.doc.lineAt(x.from).number === line.number && (word === x.head || word === x.name))) return null;
  // (an underlined error: its tip alone, as a name's doc there, such as a
  // clashing constructor's "constructor of Color", would read as all is well)
  if (items.some((x) => x.at && pos >= x.at.from && pos <= x.at.to)) return null;
  const entries = library(text, baseText);
  const e = lookup(entries, word) ?? lookup(FORMS, word);
  if (!e) return null;
  let from = pos;
  while (from > line.from && !/[\s()";]/.test(text[from - 1])) from--;
  return { pos: from, above: true, create: () => ({ dom: Object.assign(describeDom(e, entries), { className: 'cm-ev-tip tip-name name-doc' }) }) };
}, { hoverTime: HOVER_AFTER });

const KIND_TYPE = { type: 'type', alias: 'type', constructor: 'enum', function: 'function', constant: 'constant', method: 'method', operator: 'function', form: 'keyword', theorem: 'variable', interface: 'class', impl: 'namespace' };

function completeNames(ctx) {
  const word = ctx.matchBefore(/[^\s()";]+/);
  if (!word || (word.to - word.from < 2 && !ctx.explicit)) return null;
  const line = ctx.state.doc.lineAt(ctx.pos);
  if (inCommentOrString(line.text, ctx.pos - line.from)) return null;
  const entries = names(ctx.state);
  const options = entries.map((e) => ({
    label: e.name,
    type: KIND_TYPE[e.kind] ?? 'variable',
    detail: e.sig.length > 60 ? `${e.sig.slice(0, 59)}…` : e.sig,
    info: () => describeDom(e, entries),
    // (the file's own names first, then Base's, then the built-ins)
    boost: e.group === 'file' ? 2 : e.group === 'base' ? 1 : 0,
  }));
  return { from: word.from, options, validFor: /^[^\s()";]*$/ };
}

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
const lisp = StreamLanguage.define({
  name: 'provable-lisp',
  startState: (unit) => ({ py: false, inner: commonLisp.startState(unit) }),
  copyState: (s) => ({ py: s.py, inner: { ...s.inner } }),
  token(stream, state) {
    if (!state.py && stream.sol() && stream.match(/#lang[ \t]+\S+.*:syntax[ \t]+pythonic\b.*/)) { state.py = true; return 'meta'; }
    return state.py ? pythonicToken(stream) : commonLisp.token(stream, state.inner);
  },
  // (pythonic: a new line starts where the line above does)
  indent: (state, after, cx) => (state.py ? null : commonLisp.indent(state.inner, after, cx)),
  languageData: commonLisp.languageData,
});
const view = new EditorView({
  parent: $('editor'),
  state: EditorState.create({
    doc: '',
    extensions: [
      Prec.high(keymap.of([
        { key: 'Mod-Enter', run: (v) => { clearTimeout(timer); check(v); return true; } },
        { key: 'Mod-e', run: (v) => { const x = expressionAt(v); if (x) runQuery(v, x); return true; } },
        { key: 'F12', run: (v) => goToDefinition(v, v.state.selection.main.head) },
        { key: 'F8', run: (v) => nextProblem(v, 1) },
        { key: 'Shift-F8', run: (v) => nextProblem(v, -1) },
      ])),
      tabIndent, setup({ activateOnTypingDelay: COMPLETE_AFTER }), lisp, highlight, lisp.data.of({ autocomplete: completeNames }), nameHover,
      itemsField, statusGutter, decorations, details, markTheme, theme,
      EditorView.domEventHandlers({
        mousedown(e, v) {
          if (!(e.metaKey || e.ctrlKey) || e.button !== 0) return false;
          const pos = v.posAtCoords({ x: e.clientX, y: e.clientY });
          if (pos == null || !goToDefinition(v, pos)) return false;
          e.preventDefault();
          return true;
        },
      }),
      EditorView.updateListener.of((u) => {
        if (u.selectionSet || u.docChanged) cursorMoved(u.view);
        if (!u.docChanged) return;
        $('status').textContent = 'Edited; checking shortly (Ctrl/Cmd-Enter to check now)…';
        schedule(u.view);
      }),
    ],
  }),
});
window.canonEditor = { view, items: () => view.state.field(itemsField), suggestions: () => panel, detail: () => detail, verifying: () => vstate, selected: () => selected, console: () => log, library: () => library(view.state.doc.toString(), baseText) };

// (panel keys, anywhere on the page: F6 moves between the code and the
// panel; Ctrl-digit on a Mac, Alt-digit elsewhere, picks a tab, 0 hides the
// panel; Esc leaves an item's inspector)
$('tab-keys').textContent = `${MAC ? 'Ctrl' : 'Alt'}-1, 2, 3: the tabs · ${MAC ? 'Ctrl' : 'Alt'}-0: hide the panel`;
document.addEventListener('keydown', (e) => {
  const mod = MAC ? e.ctrlKey && !e.altKey && !e.metaKey : e.altKey && !e.ctrlKey && !e.metaKey;
  if (mod && !e.shiftKey && /^Digit[0-3]$/.test(e.code)) {
    e.preventDefault();
    const k = Number(e.code.slice(5));
    if (k === 0) { setClosed(!ui.closed); if (ui.closed) view.focus(); } else showTab(TABS[k - 1], true);
  } else if (e.key === 'F6') {
    e.preventDefault();
    if ($('side').contains(document.activeElement) && !ui.closed) view.focus();
    else showTab(ui.tab, true);
  } else if (e.key === 'Escape' && selected && !$('pane-problems').hidden && !e.target.closest?.('.cm-editor, textarea, input')) {
    closeInspector(view);
  }
});

function setText(text) {
  view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } });
  clearTimeout(timer);
  check(view);
}

// (the file picker: your file, kept in this browser, or an example, which replaces it)
{
  const mine = el('option', null, MAIN);
  mine.value = '';
  mine.title = 'Your file, kept in this browser';
  $('examples').append(mine);
  const g = el('optgroup');
  g.label = 'Examples (replace the file)';
  for (const [path, label] of EXAMPLES) {
    const o = el('option', null, path.split('/').slice(-2).join('/').replace(/^examples\//, ''));
    o.value = path; o.title = label;
    g.append(o);
  }
  $('examples').append(g);
  $('examples').value = ui.file ?? '';
}
// (the examples' texts, fetched once: in the background after the page
// loads, so that picking one shows its code at once, without a download first)
const exampleTexts = new Map();
function exampleText(path) {
  if (!exampleTexts.has(path)) {
    const p = fetch(new URL(path, import.meta.url)).then((r) => { if (!r.ok) throw new Error(`${path}: ${r.status}`); return r.text(); });
    p.catch(() => exampleTexts.delete(path));
    exampleTexts.set(path, p);
  }
  return exampleTexts.get(path);
}
$('examples').onchange = async (e) => {
  const path = e.target.value;
  ui.file = path; saveUi();
  if (!path) return;
  $('status').textContent = 'Loading the example…';
  try { setText(await exampleText(path)); }
  catch (err) { $('status').textContent = `Could not load the example: ${err.message}`; }
};

// ---------------------------------------------------------------------------
// The two syntaxes (ADR 0010): the two buttons beside the file name show the file in either.
// A conversion keeps the forms and the comments, not the layout, so the text
// converted from is kept: converting back, with no edit between, gives it.

let cworker = null, cid = 0;
const cwaits = new Map();
/** `text` in the syntax `to`: {ok, text} (not ok: text is the error's line). */
async function convertText(text, to) {
  if (!cworker) {
    cworker = newWorker();
    cworker.onmessage = (e) => { const m = e.data, w = cwaits.get(m.id); if (!w) return; cwaits.delete(m.id); w(m.type === 'converted' ? m : { ok: false, text: m.message ?? '' }); };
  }
  const id = ++cid;
  const p = new Promise((r) => cwaits.set(id, r));
  cworker.postMessage({ type: 'convert', id, module: await module, text, to });
  return p;
}
let other = null; // {shown, kept}: the text the last conversion gave, and the text it was given
function showSyntax(text) {
  const py = isPythonic(text);
  $('syntax-sexpr').setAttribute('aria-pressed', String(!py));
  $('syntax-pythonic').setAttribute('aria-pressed', String(py));
}
// (the header's two buttons: the one that is not the file's syntax converts it)
$('syntax-sexpr').onclick = () => toSyntax(false);
$('syntax-pythonic').onclick = () => toSyntax(true);
async function toSyntax(py) {
  const text = view.state.doc.toString();
  if (isPythonic(text) === py) { view.focus(); return; }
  let next;
  if (other?.shown === text) next = other.kept;
  else {
    const r = await convertText(text, isPythonic(text) ? 'sexpr' : 'pythonic');
    if (view.state.doc.toString() !== text) return;
    if (!r.ok) {
      const msg = parseLine(r.text).text.match(/"((?:[^"\\]|\\.)*)"/)?.[1] ?? 'it does not read';
      const at = errorAt(r.text);
      $('status').textContent = `Not converted: ${msg}${at ? ` (line ${at.line})` : ''}`;
      return;
    }
    next = r.text;
  }
  other = { shown: next, kept: text };
  setText(next);
  view.focus();
}

$('download').onclick = () => worker?.postMessage({ type: 'session' });
function download(name, data, type) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([data], { type }));
  a.download = name;
  a.click();
}

renderModes();
setClosed(ui.closed);
showTab(TABS.includes(ui.tab) ? ui.tab : 'problems');
if (ui.closed) setClosed(true);
renderConsole(view);
setText(localStorage.getItem(SAVED) ?? await fetch(new URL(EXAMPLES[0][0], import.meta.url)).then((r) => r.text()));
// (Base's source and the error codes, for Browse and the error chips)
module.then((mod) => worker?.postMessage({ type: 'library', module: mod }));
setTimeout(() => { for (const [path] of EXAMPLES) exampleText(path).catch(() => {}); }, 1500);
