// The Canon editor: a CodeMirror document, checked as a whole by canon (wasm)
// in a worker after each pause in typing, then re-checked by mm0-c. Each
// item (defun, deftype, defthm, ..) gets a gutter marker; hover it for what
// canon printed about it (checkpoints, counterexamples, warnings).

import {
  basicSetup, EditorState, StateField, StateEffect, RangeSet, Prec,
  EditorView, Decoration, GutterMarker, gutter, hoverTooltip, keymap,
  StreamLanguage, commonLisp,
} from './vendor/codemirror.js';
import { highlight } from './highlight.js';
import { fileItems, parseLine } from './forms.js';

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
});

const lineDeco = {
  accepted: Decoration.line({ class: 'cm-ev-accepted' }),
  failed: Decoration.line({ class: 'cm-ev-failed' }),
  rejected: Decoration.line({ class: 'cm-ev-failed' }),
};
const errMark = Decoration.mark({ class: 'cm-ev-error' });

const decorations = EditorView.decorations.compute([itemsField], (state) => {
  const { items, syntax } = state.field(itemsField);
  const doc = state.doc, ds = [];
  for (const e of items) {
    const d = lineDeco[e.state];
    if (!d) continue;
    const l1 = doc.lineAt(Math.min(e.from, doc.length)).number, l2 = doc.lineAt(Math.min(e.to, doc.length)).number;
    for (let l = l1; l <= l2; l++) ds.push(d.range(doc.line(l).from));
  }
  if (syntax && syntax.to > syntax.from) ds.push(errMark.range(syntax.from, Math.min(syntax.to, doc.length)));
  return Decoration.set(ds, true);
});

const details = hoverTooltip((view, pos) => {
  const { items, syntax } = view.state.field(itemsField);
  if (syntax && pos >= syntax.from && pos <= syntax.to) return tip(syntax.from, 'syntax', syntax.message);
  // (only near the item's first line, so that hovering inside a long body stays quiet)
  const e = items.find((x) => pos >= x.from && pos <= x.to && view.state.doc.lineAt(pos).number === view.state.doc.lineAt(x.from).number);
  if (!e) return null;
  const text = [`${e.head} ${e.name ?? ''}: ${LABEL[e.state]}`, ...e.lines].join('\n\n');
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
  '.cm-ev-accepted': { backgroundColor: 'var(--ok-bg)' },
  '.cm-ev-failed': { backgroundColor: 'var(--err-bg)' },
  '.cm-ev-error': { textDecoration: 'underline wavy var(--err)' },
  '.cm-activeLine': { backgroundColor: 'transparent' },
  '.cm-tooltip': { border: '1px solid var(--line)', backgroundColor: 'var(--panel)', color: 'var(--fg)' },
  '.cm-ev-tip': { whiteSpace: 'pre-wrap', fontFamily: 'ui-monospace, Menlo, monospace', fontSize: '12px', padding: '6px 10px', maxWidth: '680px', maxHeight: '420px', overflow: 'auto' },
  '.tip-accepted': { borderLeft: '3px solid var(--ok)' },
  '.tip-failed, .tip-rejected, .tip-syntax': { borderLeft: '3px solid var(--err)' },
});

// ---------------------------------------------------------------------------
// Checking: a fresh worker per check (terminating the old one cancels it)

const module = WebAssembly.compileStreaming
  ? WebAssembly.compileStreaming(fetch(new URL('./canon.wasm', import.meta.url)))
  : fetch(new URL('./canon.wasm', import.meta.url)).then((r) => r.arrayBuffer()).then((b) => WebAssembly.compile(b));
const newWorker = () => new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
let worker = null, run = null;

function itemsOf(text) {
  const { items, error } = fileItems(text);
  return {
    items: items.map((e) => ({ ...e, state: 'running', lines: [], warned: false })),
    syntax: error ? { from: error.pos, to: error.pos + 1, message: error.message } : null,
  };
}

async function check(view) {
  const text = view.state.doc.toString();
  localStorage.setItem(SAVED, text);
  worker?.terminate();
  const w = (worker = newWorker());
  const st = itemsOf(text);
  view.dispatch({ effects: setItems.of(st) });
  run = { t0: performance.now(), lines: [], gate: null, proveMs: 0, size: 0, verdict: null };
  $('out').textContent = '';
  $('status').textContent = 'Checking…';
  w.onmessage = (e) => onMessage(view, w, e.data);
  w.postMessage({ type: 'check', module: await module, files: { [MAIN]: text }, main: MAIN });
}

function update(view, f) {
  const { items, syntax } = view.state.field(itemsField);
  const next = items.map((e) => ({ ...e, lines: e.lines.slice() }));
  const s = f(next, syntax) ?? syntax;
  view.dispatch({ effects: setItems.of({ items: next, syntax: s }) });
}

function onMessage(view, w, m) {
  if (w !== worker) return;
  if (m.type === 'line') {
    run.lines.push(m.text);
    $('out').textContent += m.text + '\n';
    const l = parseLine(m.text);
    update(view, (items, syntax) => {
      const byName = (n) => items.filter((e) => e.name === n);
      if (l.head === 'gate') {
        run.gate = l;
        const failed = new Set();
        for (const c of l.children) {
          const ok = c.head === 'proven';
          for (const e of byName(c.name)) { e.state = ok ? 'proved' : 'failed'; e.lines.unshift(c.text); if (!ok) failed.add(e); }
        }
        // (a file that does not load lists no items: what it names failed, the rest is unchecked)
        const loaded = l.children.length > 0 || !run.lines.some((x) => x.startsWith('(error '));
        for (const e of items) if (e.state === 'running') e.state = loaded ? 'proved' : 'pending';
        return syntax;
      }
      if (l.head === 'error' && l.name === MAIN) {
        // (E001: a reading error, "... at line N")
        const n = /at line (\d+)/.exec(l.text)?.[1];
        if (n) {
          const line = view.state.doc.line(Math.min(Number(n), view.state.doc.lines));
          return { from: line.from, to: line.to, message: l.text };
        }
        return syntax;
      }
      for (const e of byName(l.name)) {
        e.lines.push(l.text);
        if (l.head === 'warning') e.warned = true;
        if (l.head === 'error') e.state = 'failed';
      }
      return syntax;
    });
  } else if (m.type === 'proved') {
    run.proveMs = m.ms; run.size = m.size;
    if (!m.size) update(view, (items) => { for (const e of items) if (e.state === 'running') e.state = 'pending'; });
  } else if (m.type === 'verdict') {
    run.verdict = m;
    update(view, (items) => { for (const e of items) if (e.state === 'proved') e.state = m.ok ? 'accepted' : 'rejected'; });
    $('out').textContent += m.ok ? `(verdict ${MAIN} ${run.gate?.verdict === 'PROVEN' ? 'PROVEN' : 'OPEN'})\n` : `(verdict ${MAIN} (rejected ${JSON.stringify(m.output.trim().slice(0, 500))}) OPEN)\n`;
  } else if (m.type === 'error') {
    $('out').textContent += `internal error: ${m.message}\n`;
    console.error(m.message);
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
    if (n('failed')) parts.push(`${n('failed')} items not proved (hover a red marker)`);
    if (run.verdict) parts.push(run.verdict.ok ? `mm0-c accepted the proof (${(run.size / 1024).toFixed(0)} KB, ${(run.verdict.ms / 1000).toFixed(1)} s)` : 'mm0-c REJECTED the proof');
    else if (run.size) parts.push('mm0-c is checking…');
    parts.push(`prover ${(run.proveMs / 1000).toFixed(1)} s`);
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
window.canonEditor = { view, items: () => view.state.field(itemsField) };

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
