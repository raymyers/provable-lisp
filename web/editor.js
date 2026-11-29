// The Canon editor: a CodeMirror document, checked by canon (wasm) in a
// worker after each pause in typing, then re-checked by mm0-c. The worker
// keeps what it checked above the first changed top-level form. Each
// item (defun, deftype, defthm, ..) gets a gutter marker; hover it for what
// canon printed about it (checkpoints, counterexamples, warnings). Click a
// failed theorem's marker for its suggestions, each with a button that adds
// it to the file (web/suggest.js).

import {
  basicSetup, EditorState, StateField, StateEffect, RangeSet, Prec,
  EditorView, Decoration, GutterMarker, gutter, hoverTooltip, keymap,
  StreamLanguage, commonLisp,
} from './vendor/codemirror.js';
import { highlight } from './highlight.js';
import { fileItems, parseLine } from './forms.js';
import { suggestions, addLemma, addHint } from './suggest.js';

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
      items = items.map((e) => ({ ...e, from: tr.changes.mapPos(e.from, 1), to: tr.changes.mapPos(e.to, -1) }));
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
    // (a click on an item's marker opens its suggestions)
    click(view, line) {
      const e = view.state.field(itemsField).items.find((x) => view.state.doc.lineAt(Math.min(x.from, view.state.doc.length)).from === line.from);
      if (!e || e.head !== 'defthm') return false;
      openSuggestions(view, e.name);
      return true;
    },
  },
});

const errMark = Decoration.mark({ class: 'cm-ev-error' });

// (the gutter markers carry the status; only a reading error is marked in the text)
const decorations = EditorView.decorations.compute([itemsField], (state) => {
  const { syntax } = state.field(itemsField);
  const doc = state.doc, ds = [];
  if (syntax && syntax.to > syntax.from) ds.push(errMark.range(syntax.from, Math.min(syntax.to, doc.length)));
  return Decoration.set(ds, true);
});

const details = hoverTooltip((view, pos) => {
  const { items, syntax } = view.state.field(itemsField);
  if (syntax && pos >= syntax.from && pos <= syntax.to) return tip(syntax.from, 'syntax', syntax.message);
  // (only near the item's first line, so that hovering inside a long body stays quiet)
  const e = items.find((x) => pos >= x.from && pos <= x.to && view.state.doc.lineAt(pos).number === view.state.doc.lineAt(x.from).number);
  if (!e) return null;
  const n = suggestionsOf(e).reduce((k, c) => k + c.list.length, 0);
  const more = n ? [`Click the marker for ${n === 1 ? 'the suggestion' : `the ${n} suggestions`}, with buttons that add ${n === 1 ? 'it' : 'them'} to the file.`] : [];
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
      return o ? { ...e, state: o.state, lines: o.lines.slice(), warned: o.warned } : { ...e, state: 'running', lines: [], warned: false };
    }),
    syntax: error ? { from: error.pos, to: error.pos + 1, message: error.message } : null,
  };
}

async function check(view) {
  const text = view.state.doc.toString();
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
  renderSuggestions(view);
}

// ---------------------------------------------------------------------------
// Suggestions: a failed theorem's checkpoints suggest lemmas and hints, each
// printed as the text to add (the guide's Feedback). The panel lists them for
// the theorem whose marker was clicked; a button makes the edit, in one
// transaction (so Ctrl/Cmd-Z undoes it), and the edit is checked as any is.

let panel = null; // {name, applied: message or null}

/** The checkpoints of an item with suggestions: [{goalName, list}]. */
function suggestionsOf(e) {
  return e.lines.filter((l) => l.startsWith('(checkpoint ')).map(suggestions).filter((c) => c.list.length);
}

function openSuggestions(view, name) {
  panel = { name, applied: panel?.name === name ? panel.applied : null };
  $('side').classList.remove('closed');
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
  const cps = suggestionsOf(e);
  if (!cps.length) { body.append(el('p', 'note', 'Its checkpoints suggest nothing to add. Hover the marker for them.')); return; }
  body.append(el('p', 'note', 'Each lemma passed the tests shown, but is not proved: once added, it is checked like any theorem. A hint goes in the theorem\'s :hints.'));
  for (const c of cps) {
    body.append(el('h3', null, c.goalName));
    for (const s of c.list) {
      const card = el('div', 'card');
      card.append(el('pre', null, s.kind === 'lemma' ? s.defthm : s.entry));
      const row = el('div', 'row');
      const what = el('span', 'what');
      if (s.kind === 'lemma') {
        what.append('lemma, before the theorem · ');
        what.append(el('span', 'tested', s.tested ? `tested on ${s.tested} cases, not proved` : 'not proved'));
      } else what.textContent = `hint on "${s.goal}", into :hints`;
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

function showOut() {
  const lines = [...outs.flat(), ...(run.finished ?? [])];
  if (run.verdict) lines.push(run.verdict.ok ? `(verdict ${MAIN} ${run.gate?.verdict === 'PROVEN' ? 'PROVEN' : 'OPEN'})` : `(verdict ${MAIN} (rejected ${JSON.stringify(run.verdict.output.trim().slice(0, 500))}) OPEN)`);
  $('out').textContent = lines.map((l) => l + '\n').join('');
}

// A line canon printed about an item (a report, an error, a warning).
function noteLine(view, items, syntax, text) {
  const l = parseLine(text);
  if (l.head === 'error' && l.name === MAIN) {
    // (E001: a reading error, "... at line N")
    const n = /at line (\d+)/.exec(l.text)?.[1];
    if (n) {
      const line = view.state.doc.line(Math.min(Number(n), view.state.doc.lines));
      return { from: line.from, to: line.to, message: l.text };
    }
    return syntax;
  }
  for (const e of items.filter((x) => x.name === l.name)) {
    e.lines.push(l.text);
    if (l.head === 'warning') e.warned = true;
    if (l.head === 'error') e.state = 'failed';
  }
  return syntax;
}

function onMessage(view, m) {
  // (an older edit's messages are dropped, except its steps: the worker keeps
  // them, and the next edit may keep the forms they checked)
  if (m.seq !== undefined && m.seq !== run.seq && m.type !== 'step') return;
  if (m.type === 'resume') {
    run.kept = m.kept; run.units = m.units;
    outs = outs.slice(0, m.kept);
    // (the forms from the first changed one on are checked again)
    update(view, (items) => { for (const e of items) if (e.form >= m.kept) { e.state = 'running'; e.lines = []; e.warned = false; } });
    showOut();
  } else if (m.type === 'step') {
    outs[m.unit] = [...m.printed];
    update(view, (items, syntax) => {
      for (const t of m.printed) syntax = noteLine(view, items, syntax, t);
      for (const t of m.status) {
        const c = parseLine(t);
        for (const e of items.filter((x) => x.name === c.name)) { e.state = c.head === 'proven' ? 'proved' : 'failed'; e.lines.unshift(c.text); }
      }
      // (a form with no gate line of its own, as a defun or a deftype, is done)
      for (const e of items) if (e.form === m.unit && e.state === 'running') e.state = 'proved';
      return syntax;
    });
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
window.canonEditor = { view, items: () => view.state.field(itemsField), suggestions: () => panel };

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
