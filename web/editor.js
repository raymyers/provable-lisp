// The Canon editor: a CodeMirror document, checked by canon (wasm) in a
// worker after each pause in typing, then re-checked by mm0-c. The worker
// keeps what it checked above the first changed top-level form. Each
// item (defun, deftype, defalias, defthm, ..) gets a gutter marker; hover it for what
// canon printed about it (checkpoints, counterexamples, warnings). An error's
// :at underlines the expression it is about; hover it for the error. Click a
// failed theorem's marker for its suggestions, each with a button that adds
// it to the file (web/suggest.js); click a proved item's marker for its
// proof steps and the MM0 it added (web/steps.js).

import {
  basicSetup, EditorState, StateField, StateEffect, RangeSet, Prec,
  EditorView, Decoration, GutterMarker, gutter, hoverTooltip, keymap,
  StreamLanguage, commonLisp,
} from './vendor/codemirror.js';
import { highlight } from './highlight.js';
import { fileItems, parseLine, errorAt, extentAt } from './forms.js';
import { suggestions, addLemma, addHint, checkedText, checkedRank } from './suggest.js';
import { renderSteps } from './steps.js';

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

// ---------------------------------------------------------------------------
// Editor state: the items (ranges mapped through edits) and their results.

const setItems = StateEffect.define(); // {items, syntax}
const itemsField = StateField.define({
  create: () => ({ items: [], syntax: null }),
  update(v, tr) {
    let { items, syntax } = v;
    if (tr.docChanged) {
      items = items.map((e) => ({ ...e, from: tr.changes.mapPos(e.from, 1), to: tr.changes.mapPos(e.to, -1), at: e.at && { from: tr.changes.mapPos(e.at.from, 1), to: tr.changes.mapPos(e.at.to, -1) } }));
      if (syntax) syntax = { ...syntax, from: tr.changes.mapPos(syntax.from, 1), to: tr.changes.mapPos(syntax.to, -1) };
    }
    for (const ef of tr.effects) if (ef.is(setItems)) ({ items, syntax } = ef.value);
    return { items, syntax };
  },
});

class StatusMarker extends GutterMarker {
  constructor(state, title) { super(); this.state = state; this.title = title; }
  eq(o) { return o.state === this.state && o.title === this.title; }
  toDOM() {
    const d = document.createElement('span');
    d.className = `dot s-${this.state}`;
    d.title = this.title;
    return d;
  }
}

const PROVED = ['proved', 'accepted'];
const LABEL = { pending: 'not checked', running: 'checking', proved: 'proved; mm0-c is checking the proof', accepted: 'proved, and accepted by mm0-c', failed: 'not proved', rejected: 'rejected by mm0-c' };

const statusGutter = gutter({
  class: 'cm-status-gutter',
  markers(view) {
    const { items, syntax } = view.state.field(itemsField);
    const doc = view.state.doc;
    const ms = items.map((e) => new StatusMarker(e.state + (e.warned ? ' s-warn' : ''), LABEL[e.state]).range(doc.lineAt(Math.min(e.from, doc.length)).from));
    if (syntax) ms.push(new StatusMarker('syntax', syntax.message).range(doc.lineAt(Math.min(syntax.from, doc.length)).from));
    ms.sort((a, b) => a.from - b.from);
    return RangeSet.of(ms.filter((m, i) => i === 0 || m.from !== ms[i - 1].from));
  },
  initialSpacer: () => new StatusMarker('pending', ''),
  domEventHandlers: {
    // (a click on a failed theorem's marker opens its suggestions; on a
    // proved item's, its proof steps and MM0)
    click(view, line) {
      const e = view.state.field(itemsField).items.find((x) => view.state.doc.lineAt(Math.min(x.from, view.state.doc.length)).from === line.from);
      if (!e) return false;
      if (PROVED.includes(e.state) && e.name) { openDetail(view, e); return true; }
      if (e.head !== 'defthm') return false;
      openSuggestions(view, e.name);
      return true;
    },
  },
});

const errMark = Decoration.mark({ class: 'cm-ev-error' });

// (the gutter markers carry the status; a reading error, and the expression
// an error is about, are marked in the text)
const decorations = EditorView.decorations.compute([itemsField], (state) => {
  const { items, syntax } = state.field(itemsField);
  const doc = state.doc, ds = [];
  if (syntax && syntax.to > syntax.from) ds.push(errMark.range(syntax.from, Math.min(syntax.to, doc.length)));
  for (const e of items) if (e.at && e.at.to > e.at.from && e.at.to <= doc.length) ds.push(errMark.range(e.at.from, e.at.to));
  return Decoration.set(ds, true);
});

const details = hoverTooltip((view, pos) => {
  const { items, syntax } = view.state.field(itemsField);
  if (syntax && pos >= syntax.from && pos <= syntax.to) return tip(syntax.from, 'syntax', syntax.message);
  // (an underlined expression: its item's report; else only near the item's
  // first line, so that hovering inside a long body stays quiet)
  const under = items.find((x) => x.at && pos >= x.at.from && pos <= x.at.to);
  if (under) return tip(under.at.from, under.state, [`${under.head} ${under.name ?? ''}: ${LABEL[under.state]}`, ...under.lines].join('\n\n'));
  const e = items.find((x) => pos >= x.from && pos <= x.to && view.state.doc.lineAt(pos).number === view.state.doc.lineAt(x.from).number);
  if (!e) return null;
  const n = suggestionsOf(e).reduce((k, c) => k + c.list.length, 0);
  const more = n ? [`Click the marker for ${n === 1 ? 'the suggestion' : `the ${n} suggestions`}, with buttons that add ${n === 1 ? 'it' : 'them'} to the file.`]
    : PROVED.includes(e.state) && e.name ? [`Click the marker for ${e.head === 'defthm' ? 'its proof steps and ' : ''}the MM0 it added.`] : [];
  const text = [`${e.head} ${e.name ?? ''}: ${LABEL[e.state]}`, ...e.lines, ...more].join('\n\n');
  return tip(e.from, e.state, text);
});
function tip(pos, state, text) {
  return {
    pos, above: true,
    create() {
      const d = document.createElement('div');
      d.className = `cm-ev-tip tip-${state}`;
      d.textContent = text;
      return { dom: d };
    },
  };
}

const theme = EditorView.theme({
  '&': { backgroundColor: 'var(--code)', color: 'var(--fg)', fontSize: '13px', height: '100%' },
  '.cm-content': { fontFamily: 'ui-monospace, Menlo, monospace', caretColor: 'var(--fg)' },
  '.cm-gutters': { backgroundColor: 'var(--panel)', color: 'var(--muted)', borderRight: '1px solid var(--line)' },
  '.cm-status-gutter .cm-gutterElement': { padding: '0 4px 0 6px', display: 'flex', alignItems: 'center' },
  '.cm-ev-error': { textDecoration: 'underline wavy var(--err)' },
  '.cm-activeLine': { backgroundColor: 'transparent' },
  '.cm-tooltip': { border: '1px solid var(--line)', backgroundColor: 'var(--panel)', color: 'var(--fg)' },
  '.cm-ev-tip': { whiteSpace: 'pre-wrap', fontFamily: 'ui-monospace, Menlo, monospace', fontSize: '12px', padding: '6px 10px', maxWidth: '680px', maxHeight: '420px', overflow: 'auto' },
  '.tip-accepted': { borderLeft: '3px solid var(--ok)' },
  '.tip-failed, .tip-rejected, .tip-syntax': { borderLeft: '3px solid var(--err)' },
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
  worker.postMessage({ type: 'edit', seq: run.seq, module: await module, files: { [MAIN]: text }, main: MAIN });
}

function update(view, f) {
  const { items, syntax } = view.state.field(itemsField);
  const next = items.map((e) => ({ ...e, lines: e.lines.slice() }));
  const s = f(next, syntax) ?? syntax;
  view.dispatch({ effects: setItems.of({ items: next, syntax: s }) });
  // (the open panel's theorem failed: check its suggestions, for this text)
  if (panel && next.some((x) => x.name === panel.name && x.head === 'defthm' && x.state === 'failed')) startVerify(view, panel.name);
  renderSuggestions(view);
  renderDetail(view);
}

// ---------------------------------------------------------------------------
// Suggestions: a failed theorem's checkpoints suggest lemmas and hints, each
// printed as the text to add (the guide's Feedback). The panel lists them for
// the theorem whose marker was clicked; a button makes the edit, in one
// transaction (so Ctrl/Cmd-Z undoes it), and the edit is checked as any is.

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
  $('side').classList.remove('closed');
  const e = view.state.field(itemsField).items.find((x) => x.name === name && x.head === 'defthm');
  if (e?.state === 'failed') startVerify(view, name);
  renderSuggestions(view);
}

const el = (tag, cls, text) => { const d = document.createElement(tag); if (cls) d.className = cls; if (text != null) d.textContent = text; return d; };

function renderSuggestions(view) {
  const box = $('suggest');
  if (!panel) { box.hidden = true; return; }
  box.hidden = false;
  $('suggest-title').textContent = `Suggestions for ${panel.name}`;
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
  const progress = el('p', 'note progress');
  if (!v) progress.textContent = '';
  else if (v.phase === 'seeking') progress.textContent = 'Checking the suggestions: checking the forms up to the theorem…';
  else if (v.phase === 'trying') progress.textContent = `Checking the suggestions: ${v.k} of ${v.n} tried…`;
  else progress.textContent = `Checked: each suggestion was tried (the lemma proved, then ${panel.name} with it). A hint is shown only if it makes ${panel.name} prove.`;
  if (v) body.append(progress);
  if (!cps.length) { body.append(el('p', 'note', checked ? 'No suggestion helps. Hover the marker for the checkpoints.' : 'Its checkpoints suggest nothing to add. Hover the marker for them.')); return; }
  if (!checked) body.append(el('p', 'note', 'Each lemma passed the tests shown, but is not proved: once added, it is checked like any theorem.'));
  for (const c of cps) {
    body.append(el('h3', null, c.goalName));
    for (const s of c.list) {
      const card = el('div', 'card');
      card.append(el('pre', null, s.kind === 'lemma' ? s.defthm : s.entry));
      const row = el('div', 'row');
      const what = el('span', 'what');
      if (s.kind === 'lemma') {
        what.append('lemma, before the theorem · ');
        what.append(el('span', 'tested', checkedText(s, panel.name)));
      } else {
        what.append(`hint on "${s.goal}", into :hints · `);
        what.append(el('span', 'tested', checkedText(s, panel.name)));
      }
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
  $('side').classList.remove('closed');
  renderDetail(view);
}

function renderDetail(view) {
  const box = $('detail');
  if (!detail) { box.hidden = true; return; }
  box.hidden = false;
  $('detail-title').textContent = detail.name;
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

// Where in the document an error's :at points (in this file, not in one it
// imports): the extent of the expression there, {from, to}, or null.
function atRange(view, text) {
  const at = errorAt(text);
  if (!at || (at.file && at.file !== MAIN)) return null;
  const doc = view.state.doc;
  if (at.line < 1 || at.line > doc.lines) return null;
  const line = doc.line(at.line);
  const from = Math.min(line.from + at.col - 1, line.to);
  return { from, to: extentAt(doc.toString(), from) };
}

// A line canon printed about an item (a report, an error, a warning).
function noteLine(view, items, syntax, text) {
  const l = parseLine(text);
  if (l.head === 'error' && l.name === MAIN) {
    // (E001: a reading error, at :at; marked to the end of its line)
    const r = atRange(view, l.text);
    if (r) return { from: r.from, to: Math.max(view.state.doc.lineAt(r.from).to, r.from + 1), message: l.text };
    return syntax;
  }
  const at = l.head === 'error' ? atRange(view, l.text) : null;
  for (const e of items.filter((x) => x.name === l.name)) {
    e.lines.push(l.text);
    if (l.head === 'warning') e.warned = true;
    if (l.head === 'error') e.state = 'failed';
    if (at) e.at = at;
  }
  return syntax;
}

// One form's output (a step's, or a kept form's): its items' results.
function applyUnit(view, items, syntax, unit, printed, status) {
  for (const e of items) if (e.form === unit) { e.state = 'running'; e.lines = []; e.warned = false; e.at = null; }
  for (const t of printed) syntax = noteLine(view, items, syntax, t);
  for (const t of status) {
    const c = parseLine(t);
    for (const e of items.filter((x) => x.name === c.name)) { e.state = c.head === 'proven' ? 'proved' : 'failed'; e.lines.unshift(c.text); }
  }
  // (a form with no gate line of its own, as a defun or a deftype, is done)
  for (const e of items) if (e.form === unit && e.state === 'running') e.state = 'proved';
  return syntax;
}

function onMessage(view, m) {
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
      for (const e of items) if (e.at && !errs.has(e.name)) e.at = null;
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
    if (n('failed')) parts.push(`${n('failed')} items not proved (hover a red marker; click a theorem's for its suggestions)`);
    if (run.verdict) parts.push(run.verdict.ok ? `mm0-c accepted the proof (${(run.size / 1024).toFixed(0)} KB, ${(run.verdict.ms / 1000).toFixed(1)} s)` : 'mm0-c REJECTED the proof');
    else if (run.size) parts.push('mm0-c is checking…');
    parts.push(`prover ${(run.proveMs / 1000).toFixed(1)} s` + (run.kept ? ` (${run.kept} of ${run.units} forms kept)` : ''));
  }
  $('status').textContent = parts.join(' · ');
}
setInterval(() => run && $('status').textContent.startsWith('checking') && status(view), 1000);

// ---------------------------------------------------------------------------
// The editor

let timer = null;
const schedule = (v, ms = 600) => { clearTimeout(timer); timer = setTimeout(() => check(v), ms); };

const lisp = StreamLanguage.define(commonLisp);
const view = new EditorView({
  parent: $('editor'),
  state: EditorState.create({
    doc: '',
    extensions: [
      Prec.high(keymap.of([{ key: 'Mod-Enter', run: (v) => { clearTimeout(timer); check(v); return true; } }])),
      basicSetup, lisp, highlight,
      itemsField, statusGutter, decorations, details, theme,
      EditorView.updateListener.of((u) => {
        if (!u.docChanged) return;
        $('status').textContent = 'Edited; checking shortly (Ctrl/Cmd-Enter to check now)…';
        schedule(u.view);
      }),
    ],
  }),
});
window.canonEditor = { view, items: () => view.state.field(itemsField), suggestions: () => panel, detail: () => detail, verifying: () => vstate };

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

// ---------------------------------------------------------------------------
// Queries: (eval ..), (test ..), (simp ..), (rules f), on the current text

$('query').onkeydown = async (e) => {
  if (e.key !== 'Enter') return;
  const q = $('query').value.trim();
  if (!q) return;
  const w = newWorker();
  $('answer').textContent = '…';
  let out = '';
  w.onmessage = (m) => {
    if (m.data.type === 'line') out += m.data.text + '\n';
    else if (m.data.type === 'answered' || m.data.type === 'error') {
      $('answer').textContent = out || m.data.message || '(no answer)';
      w.terminate();
    }
  };
  w.postMessage({ type: 'ask', module: await module, files: { [MAIN]: view.state.doc.toString() }, main: MAIN, query: q });
};

$('download').onclick = () => worker?.postMessage({ type: 'session' });
function download(name, data, type) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([data], { type }));
  a.download = name;
  a.click();
}

setText(localStorage.getItem(SAVED) ?? await fetch(new URL(EXAMPLES[0][0], import.meta.url)).then((r) => r.text()));
