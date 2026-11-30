// The Canon editor: a CodeMirror document, checked by canon (wasm) in a
// worker after each pause in typing, then re-checked by mm0-c. The worker
// keeps what it checked above the first changed top-level form. Each item
// (defun, deftype, defalias, defthm, ..) gets a gutter marker; hover it for
// what canon printed about it. An error's :at underlines the expression it
// is about.
//
// Beside the code, a panel with three tabs:
// - Problems: every item with its state and, in one line, why; an item's
//   inspector (a click on its row or its marker) shows what canon printed
//   about it as cards (web/report.js), a failed theorem's suggestions, each
//   with a button that adds it to the file (web/suggest.js), and a proved
//   item's proof steps and MM0 (web/steps.js).
// - Browse: the definitions the file sees, its own, Base's and the
//   built-ins (web/library.js), searchable; F12 or Ctrl/Cmd-click on a name
//   in the code goes to its definition.
// - Console: queries (canon ask) with their answers kept above; an
//   expression runs in the chosen mode, eval by default (web/query.js).

import { basicSetup, EditorState, Prec, EditorView, keymap, StreamLanguage, commonLisp } from './vendor/codemirror.js';
import { highlight } from './highlight.js';
import { fileItems, parseLine, errorAt, readAll, offsetOf, extentAt } from './forms.js';
import { setItems, itemsField, statusGutter as gutterOf, decorations, details as hoverOf, markTheme, PROVED, LABEL, applyUnit as applyUnitIn, noteLine as noteLineIn } from './marks.js';
import { suggestions, addLemma, addHint, checkedText, checkedRank } from './suggest.js';
import { renderSteps } from './steps.js';
import { el, code, codeBlock } from './render.js';
import { summary, renderLine, renderAnswer } from './report.js';
import { library, search, rulesAbout, wordAt } from './library.js';
import { MODES, MODE_HELP, queryOf, complete, atInInput, remember } from './query.js';

const $ = (id) => document.getElementById(id);
const MAIN = 'main.canon';
const EXAMPLES = [
  ['examples/rev.canon', 'rev-rev: no helper lemma'],
  ['examples/sort.canon', 'insertion sort over an order'],
  ['examples/rle.canon', 'run-length encoding'],
  ['examples/merge.canon', 'merge of ordered lists'],
  ['examples/broken.canon', 'a counterexample and a checkpoint'],
  ['../bench/store/types.canon', 'AVL store: type lemmas'],
  ['../bench/compiler/01-remove-one-armed-if.canon', 'compiler pass 01 (mutual recursion)'],
];
const SAVED = 'canon-editor-text';
const UI = 'canon-editor-ui'; // {tab, width, closed, filter, mode, kinds}
const HISTORY = 'canon-editor-console';
const ui = { tab: 'problems', width: null, closed: false, filter: 'all', mode: 'eval', kinds: 'all', ...JSON.parse(localStorage.getItem(UI) ?? '{}') };
const saveUi = () => localStorage.setItem(UI, JSON.stringify(ui));

// ---------------------------------------------------------------------------
// Editor state: the items (ranges mapped through edits) and their results.

// (the gutter, the underlines and the hover are web/marks.js's; a click on a
// marker opens the item in the Problems tab)
const statusGutter = gutterOf((view, e) => { inspect(view, e, { from: 'gutter' }); return true; });

const details = hoverOf((e) => {
  const n = suggestionsOf(e).reduce((k, c) => k + c.list.length, 0);
  return n ? [`Click the marker for ${n === 1 ? 'the suggestion' : `the ${n} suggestions`}, with buttons that add ${n === 1 ? 'it' : 'them'} to the file.`]
    : PROVED.includes(e.state) && e.name ? [`Click the marker for ${e.head === 'defthm' ? 'its proof steps and ' : ''}the MM0 it added.`] : [];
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
// The panel: tabs, its width, hiding it

const TABS = ['problems', 'browse', 'console'];
function showTab(tab, focus = false) {
  ui.tab = tab; saveUi();
  for (const t of TABS) {
    $(`tab-${t}`).setAttribute('aria-selected', String(t === tab));
    $(`pane-${t}`).hidden = t !== tab;
  }
  setClosed(false);
  if (tab === 'browse') { renderBrowseNow(view); if (focus) $('browse-q').focus(); }
  if (tab === 'console' && focus) $('query').focus();
}
for (const t of TABS) $(`tab-${t}`).onclick = () => showTab(t, true);

function setClosed(closed) {
  ui.closed = closed; saveUi();
  document.body.classList.toggle('side-closed', closed);
}
$('toggle-side').onclick = () => { setClosed(true); view.focus(); };
$('open-side').onclick = () => setClosed(false);
if (ui.width) document.documentElement.style.setProperty('--side', `${ui.width}px`);
$('resize').onpointerdown = (e) => {
  const bar = e.currentTarget;
  bar.setPointerCapture(e.pointerId);
  bar.classList.add('on');
  bar.onpointermove = (m) => {
    ui.width = Math.round(Math.min(Math.max(window.innerWidth - m.clientX, 300), window.innerWidth * 0.75));
    document.documentElement.style.setProperty('--side', `${ui.width}px`);
  };
  bar.onpointerup = () => { bar.onpointermove = null; bar.classList.remove('on'); saveUi(); };
};

// ---------------------------------------------------------------------------
// Problems: the items, and one item's inspector

let selected = null; // {name, head, form} of the item in the inspector, or null
let here = null; // the item the cursor is in (its row is marked)
const itemKey = (e) => `${e.form} ${e.head} ${e.name}`;
const findItem = (view, s) => s && (view.state.field(itemsField).items.find((x) => x.name === s.name && x.head === s.head) ?? null);
const isBad = (e) => e.state === 'failed' || e.state === 'rejected';
const HEADS = { defun: 'def', defthm: 'theorem', deftype: 'type', defalias: 'alias', definterface: 'interface', defimpl: 'impl', import: 'import', 'in-theory': 'theory' };

/** Open item `e` in the Problems tab: its report, and its suggestions or its proof. */
function inspect(view, e, { from } = {}) {
  selected = { name: e.name, head: e.head, form: e.form };
  if (e.head === 'defthm' && !PROVED.includes(e.state)) openSuggestions(view, e.name);
  else if (PROVED.includes(e.state) && e.name) openDetail(view, e);
  showTab('problems');
  if (from !== 'gutter') reveal(view, e.from, e.to, from === 'list');
  renderProblems(view);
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
  const bad = items.filter(isBad);
  const nBad = bad.length + (syntax ? 1 : 0);
  $('problems-count').textContent = nBad ? String(nBad) : '';
  $('problems-count').classList.toggle('bad', nBad > 0);
  renderSummary(items, syntax, nBad);
  const insp = $('inspector');
  insp.hidden = !selected;
  $('items-scroll').hidden = !!selected;
  if (selected) renderInspector(view); else renderItems(view, items, syntax);
}

function renderSummary(items, syntax, nBad) {
  const box = $('summary');
  box.replaceChildren();
  const thms = items.filter((e) => e.head === 'defthm');
  const proved = thms.filter((e) => PROVED.includes(e.state)).length;
  const running = items.some((e) => e.state === 'running');
  if (syntax) box.append(el('span', 'big bad', 'Syntax error'));
  else if (running) box.append(el('span', 'big', 'Checking…'));
  else if (!nBad) box.append(el('span', 'big ok', thms.length ? `All ${thms.length === 1 ? 'one' : thms.length} theorem${thms.length === 1 ? '' : 's'} proved` : 'No problems'));
  else box.append(el('span', 'big bad', `${nBad} problem${nBad === 1 ? '' : 's'}`));
  if (!syntax && thms.length && (running || nBad)) box.append(el('span', 'muted', `${proved} of ${thms.length} theorems proved`));
  if (run?.verdict && !running) box.append(el('span', run.verdict.ok ? 'ok' : 'bad', run.verdict.ok ? (nBad ? '· mm0-c accepted the rest' : '· mm0-c accepted the proof') : '· mm0-c rejected the proof'));
  else if (run?.size && !running) box.append(el('span', 'muted', '· mm0-c checking…'));
  if (!selected) {
    const seg = el('span', 'seg');
    for (const [k, label] of [['all', `All ${items.length}`], ['problems', `Problems ${nBad}`]]) {
      const b = el('button', null, label);
      b.setAttribute('aria-pressed', String(ui.filter === k));
      b.onclick = () => { ui.filter = k; saveUi(); renderProblems(view); };
      seg.append(b);
    }
    box.append(seg);
  }
}

function renderItems(view, items, syntax) {
  const list = $('items-list');
  list.replaceChildren();
  const shown = ui.filter === 'problems' ? items.filter(isBad) : items;
  if (syntax) {
    const li = el('li', 'item bad');
    li.append(el('span', 'dot s-syntax'), el('span', 'name', 'syntax'), el('span', 'head', `line ${view.state.doc.lineAt(Math.min(syntax.from, view.state.doc.length)).number}`), el('span', 'why', syntax.message.split('\n')[0]));
    li.onclick = () => reveal(view, syntax.from, syntax.to, true);
    list.append(li);
  }
  if (!shown.length && !syntax) list.append(el('li', 'empty', items.length ? 'No problems: every item is checked.' : 'Nothing to check yet: write a defun or a defthm.'));
  for (const e of shown) {
    const li = el('li', `item${isBad(e) ? ' bad' : ''}${here && itemKey(here) === itemKey(e) ? ' here' : ''}`);
    li.append(el('span', `dot s-${e.state}${e.warned ? ' s-warn' : ''}`), el('span', 'name', e.name ?? e.head), el('span', 'head', HEADS[e.head] ?? e.head));
    const why = summary(e) || (e.state === 'running' ? 'checking…' : e.state === 'pending' ? 'not checked' : '');
    if (why) li.append(el('span', 'why', why));
    li.title = `${e.head} ${e.name ?? ''}: ${LABEL[e.state]}`;
    li.onclick = () => inspect(view, e, { from: 'list' });
    list.append(li);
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

function renderInspector(view) {
  const e = findItem(view, selected);
  $('inspector-title').textContent = selected.name ?? selected.head;
  $('inspector-dot').className = `dot s-${e?.state ?? 'none'}${e?.warned ? ' s-warn' : ''}`;
  $('inspector-state').textContent = e ? `${HEADS[e.head] ?? e.head} · ${LABEL[e.state]}` : 'no longer in the file';
  const rep = $('inspector-report');
  rep.replaceChildren();
  if (e) {
    // (the gate's line first, then the checkpoints, errors and warnings)
    const lines = e.lines.filter((l) => !(e.head === 'defthm' && PROVED.includes(e.state) && l.startsWith('(proven') && !l.includes(':uses')));
    for (const l of lines) rep.append(renderLine(l, reportCtx(view)));
    if (!lines.length) rep.append(el('p', 'note', e.state === 'running' || e.state === 'pending' ? 'Checking…' : isBad(e) ? 'Not checked: an item before it failed.' : `${e.head === 'defthm' ? 'Proved' : 'Checked'}, with nothing to report.`));
  }
  renderSuggestions(view);
  renderDetail(view);
}
$('inspector-back').onclick = () => { selected = null; panel = null; detail = null; renderProblems(view); };
$('inspector-goto').onclick = () => { const e = findItem(view, selected); if (e) { reveal(view, e.from, e.to, true); view.focus(); } };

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
  $('suggest-title').textContent = 'Suggestions';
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
  let cps = checked ? v.lines.map(suggestions).filter((c) => c.list.length) : suggestionsOf(e);
  if (checked) cps = cps.map((c) => ({ ...c, list: c.list.map((s, i) => [s, i]).sort((a, b) => checkedRank(a[0]) - checkedRank(b[0]) || a[1] - b[1]).map(([s]) => s) }));
  if (v) {
    const progress = el('p', 'note progress');
    if (v.phase === 'seeking') progress.textContent = 'Checking the suggestions: checking the forms up to the theorem…';
    else if (v.phase === 'trying') progress.textContent = `Checking the suggestions: ${v.k} of ${v.n} tried…`;
    else progress.textContent = `Checked: each suggestion was tried (the lemma proved, then ${panel.name} with it). A hint is shown only if it makes ${panel.name} prove.`;
    body.append(progress);
  }
  if (!cps.length) { body.append(el('p', 'note', checked ? 'No suggestion helps. The checkpoints above show where the proof stopped.' : 'Its checkpoints suggest nothing to add.')); return; }
  if (!checked) body.append(el('p', 'note', 'Each lemma passed the tests shown, but is not proved: once added, it is checked like any theorem.'));
  for (const c of cps) {
    body.append(el('h4', null, c.goalName));
    for (const s of c.list) {
      const card = el('div', 'card');
      card.append(codeBlock(s.kind === 'lemma' ? s.defthm : s.entry, 60));
      const row = el('div', 'row');
      const what = el('span', 'what');
      what.append(s.kind === 'lemma' ? 'lemma, before the theorem · ' : `hint on "${s.goal}", into :hints · `);
      what.append(el('span', 'tested', checkedText(s, panel.name)));
      const b = el('button', null, s.kind === 'lemma' ? 'Add lemma' : 'Add hint');
      b.onclick = () => acceptSuggestion(view, e, s);
      row.append(what, b);
      card.append(row);
      body.append(card);
    }
  }
}

function acceptSuggestion(view, e, s) {
  const text = view.state.doc.toString();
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

// (a line canon printed, and one form's output, noted on the items: web/marks.js)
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
      // or by a step that arrived after an edit, is cleared)
      const errs = new Set([...outs.flat(), ...m.lines].map(parseLine).filter((l) => l.head === 'error').map((l) => l.name));
      // (an item that failed with no error of its own keeps its name underlined)
      for (const e of items) if (e.at && !errs.has(e.name) && !(e.at.name && e.state === 'failed')) e.at = null;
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
    update(view, (items) => { for (const e of items) if (e.state === 'running') e.state = 'pending'; });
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
  else if (run.gate) {
    const proved = thms.filter((e) => e.state === 'accepted' || e.state === 'proved').length;
    parts.push(`${proved} of ${thms.length} theorems proved`);
    if (n('failed')) parts.push(`${n('failed')} items not proved`);
    if (run.verdict) parts.push(run.verdict.ok ? `mm0-c accepted the proof (${(run.size / 1024).toFixed(0)} KB, ${(run.verdict.ms / 1000).toFixed(1)} s)` : 'mm0-c REJECTED the proof');
    else if (run.size) parts.push('mm0-c is checking…');
    parts.push(`prover ${(run.proveMs / 1000).toFixed(1)} s` + (run.kept ? ` (${run.kept} of ${run.units} forms kept)` : ''));
  }
  $('status').textContent = parts.join(' · ');
}
setInterval(() => run && $('status').textContent.startsWith('checking') && status(view), 1000);

// ---------------------------------------------------------------------------
// Browse: the definitions the file sees. Read from the text after each
// edit (web/library.js), so they are there before the check finishes; a
// file item's marker state is shown beside it.

let baseText = null; // Base's source, from the wasm canon
let openDefs = new Set(); // `${group} ${kind} ${name}` of the expanded entries
let browseQuery = '';
const KINDS = {
  all: null,
  types: new Set(['type', 'constructor', 'alias']),
  functions: new Set(['function', 'method', 'operator', 'form']),
  theorems: new Set(['theorem']),
  interfaces: new Set(['interface', 'impl', 'method']),
};
const KIND_LABEL = { type: 'type', constructor: 'ctor', alias: 'alias', function: 'def', theorem: 'thm', interface: 'iface', method: 'method', impl: 'impl', operator: 'op', form: 'form' };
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
  const line = el('div', 'line');
  const it = d.group === 'file' ? items.find((x) => x.name === d.name && x.from === d.from) ?? items.find((x) => x.name === (d.parent ?? d.name)) : null;
  line.append(el('span', `dot s-${it ? it.state : 'none'}`), el('span', 'kind', KIND_LABEL[d.kind] ?? d.kind), el('span', 'name', d.name ?? '?'));
  const sig = el('span', 'sig');
  sig.append(code(d.kind === 'function' || d.kind === 'method' ? d.sig.replace(/^\(\S+ ?/, '(') : d.sig));
  line.append(sig);
  line.title = d.sig;
  line.onclick = () => { if (open) openDefs.delete(defKey(d)); else openDefs.add(defKey(d)); renderBrowseNow(view); };
  li.append(line);
  if (!open) return li;
  const more = el('div', 'more');
  if (d.doc) more.append(el('p', null, d.doc));
  more.append(d.kind === 'theorem' && d.vars ? codeBlock(`(defthm ${d.name} (${d.vars}) ${d.sig})`, 56) : code(d.sig, 'pre'));
  if (d.kind === 'type') {
    const ctors = all.filter((x) => x.kind === 'constructor' && x.parent === d.name && x.group === d.group);
    if (ctors.length) more.append(chips(view, 'constructors', ctors));
  }
  if (d.kind === 'function' || d.kind === 'operator' || d.kind === 'method') {
    const rs = rulesAbout(all, d.name);
    more.append(rs.length ? chips(view, 'rules about it', rs) : el('p', 'note', 'No theorem rewrites its calls yet.'));
  }
  if (d.kind === 'theorem' && it) more.append(el('p', 'note', LABEL[it.state]));
  if (d.src && d.group !== 'file') {
    const s = el('details');
    s.append(el('summary', 'note', 'source'), code(d.src, 'pre'));
    more.append(s);
  }
  const acts = el('div', 'actions');
  const act = (label, f, title) => { const b = el('button', null, label); b.onclick = f; if (title) b.title = title; acts.append(b); };
  if (d.group === 'file') act('Go to', () => { reveal(view, d.from, d.to, true); view.focus(); });
  if (d.group === 'file' && it) act('Problems', () => inspect(view, it, { from: 'list' }));
  if (d.kind === 'function') act('Try it', () => toConsole(view, `(${d.name} )`, 'eval', -1), 'Write a call in the console');
  if (d.kind === 'function') act('Rules', () => runQuery(view, d.name, 'rules'), `(rules ${d.name}) in the console`);
  if (d.kind === 'theorem' && d.group === 'file' && !d.parent) act('Test', () => runQuery(view, `(test ${d.name})`, 'test'), `(test ${d.name}) in the console`);
  if (d.name && d.group !== 'builtin') act('Insert name', () => insertAtCursor(view, d.name));
  more.append(acts);
  li.append(more);
  return li;
}

function chips(view, label, ds) {
  const d = el('div', 'rules');
  d.append(el('span', 'note', `${label}:`));
  for (const x of ds) {
    const c = el('span', 'chip', x.name);
    c.title = x.sig;
    c.onclick = () => browseTo(view, x.name, x.group);
    d.append(c);
  }
  return d;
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
          a.append(renderLine(l.replace(/\s*:at \([^)]*\)/, ''), { codes }));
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

// (the item the cursor is in: its row in Problems is marked)
function cursorMoved(v) {
  const pos = v.state.selection.main.head;
  const e = v.state.field(itemsField).items.find((x) => x.from <= pos && pos <= x.to) ?? null;
  if ((e && itemKey(e)) !== (here && itemKey(here))) {
    here = e;
    if (!selected && !$('pane-problems').hidden) renderProblems(v);
  }
}

const lisp = StreamLanguage.define(commonLisp);
const view = new EditorView({
  parent: $('editor'),
  state: EditorState.create({
    doc: '',
    extensions: [
      Prec.high(keymap.of([
        { key: 'Mod-Enter', run: (v) => { clearTimeout(timer); check(v); return true; } },
        { key: 'Mod-e', run: (v) => { const x = expressionAt(v); if (x) runQuery(v, x); return true; } },
        { key: 'F12', run: (v) => goToDefinition(v, v.state.selection.main.head) },
      ])),
      basicSetup, lisp, highlight,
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

// (panel keys, anywhere on the page)
document.addEventListener('keydown', (e) => {
  if (e.altKey && !e.metaKey && !e.ctrlKey && /^Digit[0-3]$/.test(e.code)) {
    e.preventDefault();
    const k = Number(e.code.slice(5));
    if (k === 0) { setClosed(!ui.closed); if (ui.closed) view.focus(); } else showTab(TABS[k - 1], true);
  } else if (e.key === 'Escape' && selected && !$('pane-problems').hidden && !e.target.closest?.('.cm-editor, textarea, input')) {
    selected = null; panel = null; detail = null; renderProblems(view);
  }
});

function setText(text) {
  view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } });
  clearTimeout(timer);
  check(view);
}

for (const [path, label] of EXAMPLES) {
  const o = document.createElement('option');
  o.value = path; o.textContent = label;
  $('examples').append(o);
}
$('examples').onchange = async (e) => {
  const path = e.target.value;
  e.target.value = '';
  if (path) setText(await fetch(new URL(path, import.meta.url)).then((r) => r.text()));
};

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
