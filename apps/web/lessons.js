// The lessons page: the lessons (docs/lessons/typed/*.md, copied to lessons/; the format
// of lesson-format.js) one level at a time, every cell checked by provable
// (wasm, in the editor's worker) and its proof by mm0-c. Modelled on the
// untyped lessons page of nqthm-repl (the predecessor in the mm0 fork): the level
// in hand at the top, an outline of its sections and levels on the left, a side panel of what
// has been proved and defined so far.
//
// The cells run in order, as test/lessons.mjs --typed runs them, by the rules
// of lesson-session.js: the session before level k is the accepted
// events of the levels before it (the reader's code where they ran it, or
// the exercise's answer where they did not solve it), and a cell's events are
// checked in the file cellFile(session, forms). One worker keeps one provable
// instance across checks (ADR 0005): the file of a level starts with the
// session, which the last check had too, so a check redoes only the cell.
//
// What the levels before k contribute is known without a check when it is
// the lesson's own code after the lesson's own session: the checker (in the
// gate) found every run cell accepted, an exercise's goal accepted, and an
// expect=fail cell of one event failed. Anything else (the reader's code
// differs, or a level after it) is checked, a level at a time, and the
// result kept by the file's text.

import { basicSetup, EditorState, Prec, EditorView, keymap } from './vendor/codemirror.js';
import { lisp as sexprLanguage, pythonic } from './language.js';
import { tabIndent } from './indent.js';
import { highlight } from './highlight.js';
import { readAll, atInExpression, parseLine, errorAt } from './forms.js';
import { setItems, itemsField, statusGutter, decorations, details, markTheme, PROVED, LABEL, applyUnit, noteLine } from './marks.js';
import { suggestions, addLemma, addHint } from './suggest.js';
import { renderSteps } from './steps.js';
import { parseLesson, markdown, inline, sameValue, sections, levelTitle } from './lesson-format.js';
import { topForms, cellFile, eventsAccepted, valueAccepted, cellPasses, nextSession, readSexps, PY_LANG } from './lesson-session.js';

const $ = (id) => document.getElementById(id);
const el = (tag, cls, html) => { const d = document.createElement(tag); if (cls) d.className = cls; if (html !== undefined) d.innerHTML = html; return d; };
const text = (tag, cls, s) => { const d = el(tag, cls); d.textContent = s; return d; };
/** The text of a form read by readAll, its later lines moved left by the column it starts in. */
const dedent = (src, b) => {
  const col = b.start - (src.lastIndexOf('\n', b.start - 1) + 1);
  return src.slice(b.start, b.end).split('\n').map((l, k) => (k ? l.replace(new RegExp(`^ {0,${col}}`), '') : l)).join('\n');
};
const kept = (key) => { try { return JSON.parse(localStorage.getItem(key)); } catch { return null; } };
const MAIN = 'lesson.provable';
// (lessons/: the lessons, docs/lessons/typed/ copied in by build.sh)
const DIR = new URL('./lessons/', import.meta.url);

const index = await fetch(new URL('index.json', DIR)).then((r) => r.json());

// The syntax the lessons are shown in (ADR 0010): the header's two buttons
// choose it, and it is kept. A lesson is one text, written in sexpr; the
// pythonic one is made from it (lesson-syntax.js, by build.sh), with the same
// steps. The page runs a lesson in sexpr either way: in pythonic, a cell's
// text is converted when it is run, and what the page shows of the session
// (a goal, a theorem, a suggestion) is converted to be shown.
const SYNTAX = 'provable-lessons:syntax';
const PY = (() => { try { return localStorage.getItem(SYNTAX) === 'pythonic'; } catch { return false; } })();
/** A name as the reader's syntax writes it. */
const nm = (name) => (PY && name ? name.replace(/-/g, '_') : name);
for (const [id, py] of [['syntax-sexpr', false], ['syntax-pythonic', true]]) {
  $(id).setAttribute('aria-pressed', String(py === PY));
  $(id).onclick = () => { if (py === PY) return; try { localStorage.setItem(SYNTAX, py ? 'pythonic' : 'sexpr'); } catch { /* private window */ } location.reload(); };
}

// ---------------------------------------------------------------------------
// The map: every lesson as a card, with the reader's progress

async function showMap() {
  const lessons = await Promise.all(index.lessons.map(async (entry) => {
    const lesson = parseLesson(await fetch(new URL(entry.file, DIR)).then((r) => r.text()));
    const saved = kept(`provable-lessons:lesson:${entry.id}`);
    const done = lesson.steps.map((s, i) => { const o = saved?.steps?.[i]; return !!o?.done && o.code === (s.cell?.code ?? s.cell?.question ?? ''); });
    return { entry, lesson, done };
  }));
  const map = $('map');
  const last = kept('provable-lessons:last');
  const lastL = lessons.find((l) => l.entry.id === last?.lesson);
  const top = el('div', 'top');
  top.append(text('h1', '', 'Learn to steer a theorem prover'));
  if (lastL) {
    const a = text('a', 'go', `Continue: ${lastL.entry.title} →`);
    a.href = `?lesson=${lastL.entry.id}#${(last.level ?? 0) + 1}`;
    top.append(a);
  }
  map.append(top);
  map.append(text('p', 'intro', 'The ACL2 tutorial, in Provable Lisp: define functions, prove theorems by induction, read the prover\'s checkpoints and give it the lemmas they call for. Every cell runs here, in your browser: provable proves it, and mm0-c checks the proof.'));
  const sec = el('section');
  sec.append(text('h2', '', 'Lessons'));
  const cards = el('div', 'cards');
  lessons.forEach((l, k) => {
    const n = l.done.filter(Boolean).length, all = l.done.length;
    const [label, cls] = n === all ? ['Done', 'done'] : n ? [`${n} of ${all}`, 'part'] : [`${all} levels`, ''];
    const a = el('a', `card${l === lastL ? ' cur' : ''}`);
    a.href = `?lesson=${l.entry.id}`;
    const m = el('span', 'meter'), i = el('i');
    i.style.width = `${(100 * n) / all}%`;
    m.append(i);
    a.append(text('span', `state ${cls}`, `${k + 1} · ${label}`), text('span', 't', l.entry.title), text('span', 'blurb', l.entry.blurb ?? ''), m);
    cards.append(a);
  });
  sec.append(cards);
  map.append(sec);
  map.hidden = false;
  document.title = 'Provable Lisp lessons';
  window.lessonView = { map: true, lessons: lessons.map((l) => l.entry.id) };
}

// ---------------------------------------------------------------------------
// The checker: one worker, one provable instance, kept across checks

const module = WebAssembly.compileStreaming
  ? WebAssembly.compileStreaming(fetch(new URL('./provable.wasm', import.meta.url)))
  : fetch(new URL('./provable.wasm', import.meta.url)).then((r) => r.arrayBuffer()).then((b) => WebAssembly.compile(b));
const newWorker = () => new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
let worker = null, seq = 0, live = null;

// (conversions, in a worker of their own)
let cworker = null, cid = 0;
const cwaits = new Map();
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
/** Pythonic code (a cell's, with no #lang line) in sexpr: {ok, text}, or {ok: false, syntax: {from, to, message}} (offsets in `src`). */
async function toS(src) {
  const r = await convertText(`${PY_LANG}${src}\n`, 'sexpr');
  if (r.ok) return { ok: true, text: r.text.slice(r.text.indexOf('\n') + 1).replace(/\n+$/, '') };
  const message = parseLine(r.text).text.match(/"((?:[^"\\]|\\.)*)"/)?.[1] ?? 'it does not read';
  const at = errorAt(r.text);
  let from = 0;
  if (at) { const lines = src.split('\n'); from = Math.min(lines.slice(0, at.line - 2).reduce((n, l) => n + l.length + 1, 0) + at.col - 1, src.length); }
  return { ok: false, syntax: { from, to: Math.min(from + 1, src.length), message } };
}
/** Sexpr code in pythonic, or null if it does not convert. */
const shownAs = new Map();
function toP(src) {
  if (!shownAs.has(src)) shownAs.set(src, convertText(`#lang provable-lisp\n${src}\n`, 'pythonic').then((r) => (r.ok ? r.text.slice(r.text.indexOf('\n') + 1).replace(/\n+$/, '') : null)));
  return shownAs.get(src);
}
/** An element of code the page has in sexpr, shown in the reader's syntax. */
function code(tag, cls, src) {
  const d = text(tag, cls, PY ? '' : src);
  if (PY) toP(src).then((p) => { d.textContent = p ?? src; });
  return d;
}
let onDetail = () => {};

/**
 * Check `file`: a run {seq, file, outs, lines, size, verdict, proved, verified}.
 * `proved` resolves when provable is done (null if a newer check took over),
 * `verified` when mm0-c is (with verdict: false, never). `onUpdate` is called
 * on each step.
 */
async function check(file, { verdict = true, onUpdate = () => {} } = {}) {
  if (!worker) {
    worker = newWorker();
    worker.onmessage = (e) => onMessage(e.data);
  }
  if (live) live.drop();
  const r = { seq: ++seq, file, outs: [], lines: null, size: 0, verdict: null, kept: 0, units: 0, onUpdate };
  r.proved = new Promise((res) => { r.doneProved = res; });
  r.verified = new Promise((res) => { r.doneVerified = res; });
  r.drop = () => { r.dropped = true; r.doneProved(null); r.doneVerified(null); };
  live = r;
  worker.postMessage({ type: 'edit', seq: r.seq, module: await module, files: { [MAIN]: file }, main: MAIN, verdict });
  return r;
}

function onMessage(m) {
  if (m.type === 'detail') { onDetail(m); return; }
  const r = live;
  if (!r || m.seq !== r.seq) return;
  if (m.type === 'resume') {
    r.kept = m.kept; r.units = m.units;
    r.outs = (m.outputs ?? []).map((o) => o ?? { printed: [], status: [] });
    r.onUpdate(r);
  } else if (m.type === 'step') {
    r.outs[m.unit] = { printed: m.printed, status: m.status };
    r.onUpdate(r);
  } else if (m.type === 'proved') {
    r.lines = m.lines; r.size = m.size;
    r.onUpdate(r);
    r.doneProved(r);
    if (!m.size) r.doneVerified(r);
  } else if (m.type === 'verdict') {
    r.verdict = { ok: m.ok, output: m.output };
    r.onUpdate(r);
    r.doneVerified(r);
  } else if (m.type === 'error') {
    console.error(m.message);
    r.lines = [`(error ${MAIN} :code internal ${JSON.stringify(m.message.split('\n')[0])})`];
    r.onUpdate(r);
    r.doneProved(r); r.doneVerified(r);
  }
}

/** Everything a check printed, read: the forms eventsAccepted looks at. */
function printedOf(r) {
  const lines = [...r.outs.flatMap((o) => [...(o?.printed ?? []), ...(o?.status ?? [])]), ...(r.lines ?? [])];
  const out = [];
  for (const l of lines) { try { out.push(...readSexps(l)); } catch { /* not a form */ } }
  return out;
}

/** `(eval e)` on `file`, in a worker of its own: {ok, out}. */
async function evaluate(file, expr) {
  const w = newWorker();
  const mod = await module;
  return new Promise((res) => {
    let out = '';
    w.onmessage = (m) => {
      // (an error's :at in the expression, not in the query (eval ..) made of it)
      if (m.data.type === 'line') out += atInExpression(m.data.text) + '\n';
      else if (m.data.type === 'answered' || m.data.type === 'error') {
        w.terminate();
        out = out || m.data.message || '';
        res({ ok: m.data.type === 'answered' && valueAccepted(out), out: out.trim() });
      }
    };
    w.postMessage({ type: 'ask', module: mod, files: { [MAIN]: file }, main: MAIN, query: `(eval ${expr})` });
  });
}

// (a short hash of a file's text, to key the results of the levels by)
const hash = (s) => { let h = 0x811c9dc5; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 0x01000193); } return `${(h >>> 0).toString(36)}.${s.length}`; };
const same = (a, b) => topForms(a).map((f) => f.text.replace(/\s+/g, ' ')).join('\n') === topForms(b).map((f) => f.text.replace(/\s+/g, ' ')).join('\n');

// ---------------------------------------------------------------------------
// A lesson

async function showLesson(entry) {
  const lesson = parseLesson(await fetch(new URL(entry.file, DIR)).then((r) => r.text()));
  const steps = lesson.steps;
  // (what is shown of each step: the step itself, or its pythonic text)
  let D = steps;
  if (PY) {
    const shown = parseLesson(await fetch(new URL(entry.file.replace(/\.md$/, '.pythonic.md'), DIR)).then((r) => r.text()));
    if (shown.steps.length === steps.length && shown.steps.every((d, i) => d.cell?.kind === steps[i].cell?.kind)) D = shown.steps;
    else console.error('the pythonic lesson has other steps: shown in sexpr');
  }
  const secs = sections(lesson);
  if (D !== steps) for (const x of secs) x.title = D[x.from].section ?? x.title;
  const secOf = (i) => secs.find((x) => i >= x.from && i < x.to);
  const titles = steps.map((_, i) => (D === steps ? levelTitle(lesson, i, secs) : D[i].title ?? nm(levelTitle(lesson, i, secs))));
  const plain = (t) => t.replace(/`/g, '');

  // ---- state: what the reader typed, ran and answered (kept in localStorage)
  const KEY = `provable-lessons:lesson:${entry.id}`;
  const saved = kept(KEY) ?? {};
  // results of cells by their file's hash: [accepted, ...] for the cell's events
  const known = new Map(Object.entries(saved.known ?? {}));
  // (the text of a cell is in the syntax it was typed in: kept only for that one)
  const sameSyntax = (saved.syntax ?? 'sexpr') === (PY ? 'pythonic' : 'sexpr');
  const st = steps.map((s, i) => {
    const o = saved.steps?.[i] ?? {};
    const same0 = o.code === (s.cell?.code ?? s.cell?.question ?? '');
    return {
      text: same0 && sameSyntax && typeof o.text === 'string' ? o.text : D[i].cell?.code ?? '',
      guess: same0 ? o.guess ?? '' : '', pick: same0 ? o.pick ?? null : null,
      ran: same0 && typeof o.ran === 'string' ? o.ran : null, // the code the reader last ran here
      submitted: same0 && !!o.submitted, done: same0 && !!o.done, solved: same0 && !!o.solved,
      last: same0 && sameSyntax && o.last?.file ? o.last : null, // the output of the last run, shown again when the level is
      phase: 'idle', results: [], run: null, file: null, value: null, syntax: null, dom: null, view: null,
    };
  });
  // (shown in the other syntax last time: a cell the reader ran shows that code, converted)
  if (!sameSyntax) {
    await Promise.all(st.map(async (x, i) => {
      if (typeof x.ran !== 'string' || !['run', 'exercise'].includes(steps[i].cell?.kind) || same(x.ran, steps[i].cell.code)) return;
      x.text = PY ? await toP(x.ran) ?? x.text : x.ran;
    }));
  }
  const clamp = (k) => Math.max(0, Math.min(steps.length - 1, k));
  const fromHash = () => { const m = /^#(\d+)$/.exec(location.hash); return m ? clamp(+m[1] - 1) : null; };
  let cur = fromHash() ?? clamp(Number.isInteger(saved.cur) ? saved.cur : 0);
  function save() {
    const data = {
      cur, syntax: PY ? 'pythonic' : 'sexpr',
      steps: st.map((x, i) => ({ code: steps[i].cell?.code ?? steps[i].cell?.question ?? '', text: x.text, ran: x.ran, guess: x.guess, pick: x.pick, submitted: x.submitted, done: x.done, solved: x.solved, last: lastOf(x) })),
      known: Object.fromEntries([...known].slice(-200)),
    };
    try { localStorage.setItem(KEY, JSON.stringify(data)); localStorage.setItem('provable-lessons:last', JSON.stringify({ lesson: entry.id, level: cur })); } catch { /* private window */ }
  }

  /** A level's last run, as kept: what was checked and what it printed (null if too large to keep). */
  function lastOf(x) {
    const L = x.last;
    if (!L) return null;
    const r = L.run && { file: L.run.file, outs: L.run.outs, lines: L.run.lines, size: L.run.size, verdict: L.run.verdict };
    const out = { src: L.src, session: L.session, file: L.file, values: L.values, results: L.results, syntax: L.syntax, passes: L.passes, run: r };
    return JSON.stringify(out).length < 200000 ? out : null;
  }
  const sessionKey = (S) => hash((S ?? []).map((e) => e.text).join('\n\n'));

  // ---- the session before a level

  const usesSession = (i) => ['run', 'exercise'].includes(steps[i].cell?.kind);
  /** The code level i < cur contributes: the reader's, or the lesson's ({src, mine}). */
  function source(i) {
    const s = steps[i], c = s.cell, x = st[i];
    if (!usesSession(i)) return null;
    const lessons = c.kind === 'exercise' ? s.answer ?? null : c.code;
    const mine = x.submitted && x.ran != null && (c.kind === 'run' || x.solved || !s.answer);
    if (mine && !(lessons && same(x.ran, lessons))) return { src: x.ran, mine: true };
    return lessons ? { src: lessons, mine: false } : null;
  }
  /** What the lesson's own code does after the lesson's own session, when the checker settles it: [ok] per event, or null. */
  function expected(i, events) {
    const c = steps[i].cell;
    if (c.expect === 'fail') return events.length <= 1 ? events.map(() => false) : null;
    if (c.kind === 'run' || events.length <= 1) return events.map(() => true);
    return null;
  }
  let gen = 0; // (a newer navigation abandons the work of an older one)
  const sessions = []; // sessions[k]: the session before level k, once known
  /** The session before level k: [{name, text}], or null if abandoned. */
  async function sessionBefore(k, g) {
    let S = [], diverged = false;
    for (let i = 0; i < k; i++) {
      const src = source(i);
      if (!src) continue;
      const forms = topForms(src.src), { text: file, events } = cellFile(S, forms);
      let ok = !diverged && !src.mine ? expected(i, events) : null;
      if (src.mine) diverged = true;
      if (!ok) ok = known.get(hash(file)) ?? null;
      if (!ok) {
        status(`Checking level ${i + 1} (of the ${k} before this one)…`);
        const r = await (await check(file, { verdict: false })).proved;
        if (g !== gen || !r) return null;
        ok = eventsAccepted(events, printedOf(r));
        known.set(hash(file), ok);
        save();
      }
      S = nextSession(S, events.map((f, j) => ({ ...f, ok: ok[j] })));
    }
    return S;
  }

  // ---- the editor of a cell: its items are the cell's events, as top-level
  // forms of the checked file

  const lisp = PY ? pythonic : sexprLanguage;
  const theme = EditorView.theme({
    '&': { backgroundColor: 'var(--code)', color: 'var(--fg)', fontSize: '13.5px' },
    '&.cm-focused': { outline: 'none' },
    '.cm-content': { fontFamily: 'ui-monospace, Menlo, Consolas, monospace', caretColor: 'var(--fg)', padding: '8px 0' },
    '.cm-gutters': { backgroundColor: 'var(--code)', border: '0' },
    '.cm-activeLine': { backgroundColor: 'transparent' },
    '.cm-activeLineGutter': { backgroundColor: 'transparent' },
  });

  function editor(parent, i) {
    const run = () => { submit(i); return true; };
    const gutter = statusGutter((view, e) => {
      if (PROVED.includes(e.state) && e.name) { openDetail(i, e); return true; }
      if (e.head === 'defthm' && e.state === 'failed') { openSuggestions(i, e); return true; }
      return false;
    });
    const hover = details((e) => {
      const n = e.lines.filter((l) => l.startsWith('(checkpoint ')).map(suggestions).reduce((k, c) => k + c.list.length, 0);
      return n ? [`Click the marker for ${n === 1 ? 'the suggestion' : `the ${n} suggestions`}.`]
        : [];
    });
    return new EditorView({
      parent,
      state: EditorState.create({
        doc: st[i].text,
        extensions: [
          Prec.highest(keymap.of([{ key: 'Shift-Enter', run }, { key: 'Mod-Enter', run }])),
          tabIndent, basicSetup, lisp, highlight, itemsField, gutter, decorations, hover, markTheme, theme, EditorView.lineWrapping,
          EditorView.contentAttributes.of({ 'aria-label': 'Code for this step' }),
          EditorView.updateListener.of((u) => {
            if (!u.docChanged) return;
            st[i].text = u.state.doc.toString();
            if (st[i].submitted) { st[i].stale = true; st[i].dom?.cell.classList.add('stale'); }
            save();
          }),
        ],
      }),
    });
  }

  /**
   * The items of a cell's checked text, with their results so far: the
   * events from its run (`kept`: the session's forms before them), the
   * expressions from their values.
   */
  function cellItems(i) {
    const x = st[i], v = x.view;
    if (!x.file) return { items: [], syntax: x.syntax };
    const { src, kept, events, file } = x.file;
    // (`code`: what was checked, the sexpr of a pythonic cell's text `src`;
    // its forms are that text's, in order, and are marked there)
    const code = x.file.code ?? src;
    const forms = topForms(code);
    if (!v && events.length) return { items: [], syntax: x.syntax };
    let ev = 0;
    const items = forms.map((f) => ({ name: f.event ? f.name : null, head: f.event ? f.head : 'expression', from: f.start, to: f.end, form: f.event ? kept + ev++ : null, state: 'running', lines: [], warned: false, at: null }));
    if (code !== src) {
      const shown = topForms(src, true);
      items.forEach((it, k) => { const f = shown.length === items.length ? shown[k] : null; it.from = f?.start ?? 0; it.to = f?.end ?? 0; });
    }
    let syntax = x.syntax;
    const r = x.run;
    // (an error's :at is a line and column of the file: in a cell event, it maps into the cell)
    const offs = [];
    let off = 0;
    for (const p of [...x.file.keptTexts, ...events.map((e) => e.text)]) { offs.push(off); off += p.length + 2; }
    const lineStarts = [0];
    for (let k = 0; k < file.length; k++) if (file[k] === '\n') lineStarts.push(k + 1);
    const toDoc = !v || v.state.doc.toString() !== src || code !== src ? () => null : (line, col) => {
      const p = (lineStarts[line - 1] ?? Infinity) + col - 1;
      for (let j = events.length - 1; j >= 0; j--) {
        const o = offs[kept + j];
        if (p >= o && p <= o + events[j].text.length) return events[j].start + (p - o);
      }
      return null;
    };
    if (r) {
      r.outs.forEach((o, k) => { if (o && k >= kept) syntax = applyUnit(v, items, syntax, k, o.printed, o.status, MAIN, toDoc); });
      for (const it of items) if (it.form != null && it.form >= r.outs.length) it.state = 'running';
      if (r.lines) {
        for (const t of r.lines) if (!/^\(gate\b/.test(t)) syntax = noteLine(v, items, syntax, t, MAIN, toDoc);
        for (const it of items) if (it.form != null && it.state === 'running') it.state = r.size ? 'proved' : 'pending';
      }
      if (r.verdict) for (const it of items) if (it.form != null && PROVED.includes(it.state)) it.state = r.verdict.ok ? 'accepted' : 'rejected';
    }
    forms.forEach((f, k) => {
      if (f.event) return;
      const val = x.values?.[k];
      if (!val) { items[k].state = r?.lines ? 'running' : 'pending'; return; }
      items[k].state = val.ok ? 'accepted' : 'failed';
      items[k].lines = [val.out];
    });
    return { items, syntax };
  }

  function paintCell(i) {
    const x = st[i];
    if (!x.view) return;
    if (x.view.state.doc.toString() !== x.file?.src && x.file) return; // (edited since: its marks are mapped)
    x.view.dispatch({ effects: setItems.of(cellItems(i)) });
  }

  // ---- building a level

  /** A section goal's statement: the body of its defthm, after the parameters (sections() takes the form after the name, as in ACL2). */
  function statement(goal) {
    const s = steps[goal.at], src = s.answer ?? s.cell.code;
    try {
      const f = readAll(src).find((y) => y.kind === 'list' && y.items[0]?.text === 'defthm' && y.items[1]?.text?.toLowerCase() === goal.name);
      const b = f?.items[3];
      if (!b) return goal.form;
      return dedent(src, b);
    } catch { return goal.form; }
  }

  const BUTTON = { run: 'Run', predict: 'Check', exercise: 'Check', choice: 'Answer' };

  function build(i) {
    const s = steps[i], x = st[i], c = s.cell, d = D[i];
    for (const y of st) { y.view?.destroy(); y.view = null; y.dom = null; y.goalChip = null; }
    const sec = el('section', 'step');
    const body = el('div', 'body');
    const goal = secOf(i).goal;
    const isGoal = !!goal && c?.kind === 'run' && new RegExp(`\\(\\s*defthm\\s+${goal.name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}\\s`, 'i').test(c.code);
    if (goal && !isGoal) {
      const g = el('div', 'goal');
      g.append(text('span', 'lab', 'Goal'), code('pre', '', statement(goal)), (x.goalChip = text('span', 'chip', '')));
      body.append(g);
    }
    sec.append(body);
    if (d.prose) body.append(el('div', 'prose', markdown(d.prose)));
    const dom = (x.dom = { sec, body });
    const actions = el('div', 'actions');
    const button = (label, cls, fn) => { const b = text('button', cls, label); b.type = 'button'; b.onclick = fn; actions.append(b); return b; };
    if (c) {
      const cell = (dom.cell = el('div', `cell kind-${c.kind}${isGoal ? ' is-goal' : ''}`));
      if (isGoal) { const h = el('div', 'cell-head'); h.append(text('span', 'lab', 'Goal'), (x.goalChip = text('span', 'chip', ''))); cell.append(h); }
      if (c.kind === 'run' || c.kind === 'exercise') {
        const ed = el('div', 'ed');
        cell.append(ed);
        x.view = editor(ed, i);
      } else if (c.kind === 'predict') {
        cell.append(text('pre', 'code form', d.cell.code));
        const g = el('div', 'guess');
        const lab = text('label', '', 'What does it return?');
        lab.htmlFor = `guess-${i}`;
        const inp = (dom.input = el('input'));
        inp.type = 'text'; inp.id = `guess-${i}`; inp.value = x.guess; inp.autocomplete = 'off'; inp.spellcheck = false;
        inp.setAttribute('autocapitalize', 'off');
        inp.oninput = () => { x.guess = inp.value; save(); };
        inp.onkeydown = (ev) => { if (ev.key === 'Enter') submit(i); };
        g.append(lab, inp, actions);
        cell.append(g);
      } else if (c.kind === 'choice') {
        cell.append(el('div', 'question', inline(d.cell.question)));
        const opts = (dom.options = el('div', 'options'));
        opts.setAttribute('role', 'radiogroup');
        d.cell.options.forEach((o, k) => {
          const lab = el('label');
          const r = el('input');
          r.type = 'radio'; r.name = `choice-${i}`; r.checked = x.pick === k;
          r.onchange = () => { x.pick = k; save(); };
          lab.append(r, el('span', '', inline(o.text)));
          opts.append(lab);
        });
        cell.append(opts);
      }
      dom.go = button(BUTTON[c.kind], 'primary', () => submit(i));
      if (s.hint) {
        const box = el('div', 'aside', markdown(d.hint));
        box.hidden = true;
        button('Hint', 'ghost', () => { box.hidden = !box.hidden; });
        dom.hint = box;
      }
      if (s.answer) {
        const box = el('div', 'aside');
        box.hidden = true;
        box.append(text('pre', 'code', d.answer));
        const use = text('button', '', 'Use this answer');
        use.type = 'button';
        use.onclick = () => { x.view.dispatch({ changes: { from: 0, to: x.view.state.doc.length, insert: d.answer } }); box.hidden = true; submit(i); };
        box.append(use);
        dom.answerButton = button('Show answer', 'ghost', () => { box.hidden = !box.hidden; dom.answerButton.textContent = box.hidden ? 'Show answer' : 'Hide answer'; });
        dom.answer = box;
      }
      if (c.kind === 'run' || c.kind === 'exercise') actions.append(text('span', 'kbd', 'Shift-Enter'));
      if (c.kind !== 'predict') cell.append(actions);
      if (dom.hint) cell.append(dom.hint);
      if (dom.answer) cell.append(dom.answer);
      dom.out = el('div', 'out');
      dom.out.setAttribute('aria-live', 'polite');
      cell.append(dom.out);
      body.append(cell);
    }
    if (s.after) { dom.after = el('div', 'after', markdown(d.after)); dom.after.hidden = !x.done; body.append(dom.after); }
    const nav = el('div', 'nav');
    const navb = (label, cls, fn) => { const b = text('button', cls, label); b.type = 'button'; b.onclick = fn; nav.append(b); return b; };
    if (i > 0) navb('← Back', 'ghost', () => go(i - 1));
    const k = index.lessons.indexOf(entry), nextLesson = index.lessons[k + 1];
    if (i + 1 < steps.length) dom.next = navb(`Next: ${plain(titles[i + 1])} →`, '', () => { complete(i, true); go(i + 1); });
    else if (nextLesson) dom.next = navb(`Next: ${nextLesson.title} →`, '', () => { complete(i, true); location.href = `?lesson=${nextLesson.id}`; });
    else dom.next = navb('All lessons →', '', () => { complete(i, true); location.href = location.pathname; });
    if (!c || x.done) dom.next.classList.add('primary');
    body.append(nav);
    if (x.done) sec.classList.add('done');
    $('steps').replaceChildren(sec);
    if (c?.kind === 'choice' && x.submitted) renderChoice(i);
  }

  /** Show level k: build it, then get its session ready (checked, with mm0-c's verdict). */
  async function go(k) {
    cur = clamp(k);
    const g = ++gen;
    save();
    history.replaceState(null, '', `#${cur + 1}`);
    const x = st[cur], c = steps[cur].cell;
    x.results = []; x.run = null; x.file = null; x.values = null; x.phase = 'idle';
    // (a level run before, its code unchanged since: its output, as it was;
    // marked stale below if the levels before it changed since)
    const L = x.last;
    const shown = L && c && c.kind !== 'choice' && L.src === (c.kind === 'predict' ? c.code : x.text);
    if (shown) Object.assign(x, { file: L.file, run: L.run, values: L.values, results: L.results, syntax: L.syntax, passes: L.passes, phase: 'done' });
    build(cur);
    if (shown) { paintCell(cur); renderOut(cur); }
    scrollTo(0, 0);
    progress();
    closePanels();
    const d = st[cur].dom;
    (d.input ?? (steps[cur].cell ? null : d.next))?.focus({ preventScroll: true });
    ready = prepare(cur, g);
    const ok = await ready;
    if (ok && shown && g === gen && x.phase === 'done' && x.run === L.run && L.session !== sessionKey(sessions[cur])) { x.stale = true; x.dom?.cell?.classList.add('stale'); }
  }
  let ready = null;

  /** The session of level k, checked: sessions[k], and the side panel. */
  async function prepare(k, g) {
    setBusy(true);
    status('Checking the levels before this one…');
    const S = await sessionBefore(k, g);
    if (!S || g !== gen) return false;
    sessions[k] = S;
    const r = await check(S.map((e) => e.text).join('\n\n') + '\n', { onUpdate: () => { if (g === gen) renderSide(); } });
    prefixRun = r;
    renderSide();
    const p = await r.proved;
    if (!p || g !== gen) return false;
    setBusy(false);
    status(S.length ? `Ready: ${S.length} definitions and theorems from the levels before this one.` : 'Ready.');
    r.verified.then((v) => { if (v && g === gen && st[k].phase === 'idle') { status(v.verdict ? (v.verdict.ok ? `Ready. mm0-c accepted the proof of the ${S.length} definitions and theorems before this level.` : 'mm0-c REJECTED the session\'s proof.') : 'Ready.'); renderSide(); } });
    return true;
  }
  let prefixRun = null;

  function setBusy(on) { const b = st[cur].dom?.go; if (b && steps[cur].cell?.kind !== 'choice') b.disabled = on; }
  function status(t) { $('status').textContent = t; }

  // ---- running a cell

  async function submit(i) {
    const c = steps[i].cell, x = st[i];
    if (i !== cur) return;
    if (c.kind === 'choice') {
      if (x.pick === null) { x.dom.out.replaceChildren(text('div', 'verdict info', 'Pick one of the options (or skip).')); return; }
      x.submitted = true;
      renderChoice(i);
      complete(i);
      return;
    }
    const g = gen;
    if (!(await ready) || g !== gen) return;
    const S = sessions[i];
    x.submitted = true; x.stale = false; x.phase = 'checking';
    x.dom.cell.classList.remove('stale');
    x.dom.go.disabled = true;
    // (`shown`: the cell's text; `src`: what is checked, its sexpr)
    const shown = c.kind === 'predict' ? c.code : x.view.state.doc.toString();
    let src = shown;
    x.syntax = null; x.guessS = null;
    if (PY && c.kind !== 'predict') {
      const r = await toS(shown);
      if (g !== gen) return;
      if (r.ok) src = r.text; else { src = ''; x.syntax = r.syntax; }
    } else if (PY && x.guess.trim()) {
      // (a prediction may be written in either syntax)
      const r = await toS(x.guess);
      if (g !== gen) return;
      if (r.ok) x.guessS = r.text;
    }
    if (c.kind !== 'predict') x.ran = src;
    save();
    // (a reading error: shown at once, as provable would report it)
    if (src === shown) { try { readAll(src); } catch (e) { x.syntax = { from: e.pos, to: e.pos + 1, message: e.message }; } }
    const forms = topForms(src);
    const { text: file, kept: nk, events } = cellFile(S, forms);
    const names = new Set(forms.filter((f) => f.name).map((f) => f.name));
    x.file = { src: shown, code: src, file, kept: nk, events, keptTexts: S.filter((e) => !names.has(e.name)).map((e) => e.text) };
    x.values = null; x.results = []; x.run = null;
    status('Checking…');
    renderOut(i);
    if (x.syntax) { paintCell(i); return finish(i, []); }
    let results = [];
    if (events.length) {
      const r = await check(file, { onUpdate: (r) => { if (x.run === r) { paintCell(i); renderOut(i); } } });
      x.run = r;
      paintCell(i);
      const p = await r.proved;
      if (!p || g !== gen) return;
      const ok = eventsAccepted(events, printedOf(p));
      known.set(hash(file), ok);
      results = events.map((f, j) => ({ ...f, ok: ok[j] }));
      r.verified.then((v) => { if (v) save(); if (v && g === gen) { paintCell(i); renderOut(i); renderSide(); statusAfter(i); } });
    }
    // (the cell's expressions, in the same file)
    const exprs = forms.map((f, k) => [f, k]).filter(([f]) => !f.event);
    if (exprs.length) {
      x.values = [];
      for (const [f, k] of exprs) {
        const v = await evaluate(file, f.text);
        if (g !== gen) return;
        x.values[k] = v;
        results.push({ ...f, ok: v.ok });
        paintCell(i);
        renderOut(i);
      }
    }
    finish(i, results);
  }

  function finish(i, results) {
    const x = st[i], c = steps[i].cell;
    x.results = results;
    x.phase = 'done';
    x.passes = !x.syntax && cellPasses(c, results);
    x.last = { src: x.file.src, session: sessionKey(sessions[i]), file: x.file, run: x.run, values: x.values, results, syntax: x.syntax, passes: x.passes };
    if (c.kind === 'exercise') x.solved = !x.syntax && (c.goal ? results.some((r) => r.ok && r.name === c.goal) : results.length > 0 && results.every((r) => r.ok));
    save();
    if (x.dom) x.dom.go.disabled = false;
    renderOut(i);
    renderSide();
    statusAfter(i);
    complete(i);
  }

  function statusAfter(i) {
    const x = st[i];
    if (i !== cur) return;
    const v = x.run?.verdict;
    status(x.run ? (v ? (v.ok ? 'Done. mm0-c accepted the proof.' : 'Done. mm0-c REJECTED the proof.') : x.run.size ? 'Done; mm0-c is checking the proof…' : 'Done.') : 'Done.');
  }

  /** Level i is over (answered, or left by "Next"): show what follows it. */
  function complete(i, leaving = false) {
    const x = st[i];
    x.done = true;
    save();
    progress();
    if (leaving || i !== cur || !x.dom) return;
    if (x.dom.after) x.dom.after.hidden = false;
    x.dom.sec.classList.add('done');
    x.dom.next?.classList.add('primary');
  }

  // ---- output under a cell

  const firstLine = (s) => s.split('\n')[0];
  const clip = (s, n = 70) => (s.length > n ? s.slice(0, n - 1) + '…' : s);
  function resBlock(state, what, message, note) {
    const d = el('div', `res ${state}`);
    d.append(el('span', `dot s-${state}`));
    const b = el('div');
    if (what) b.append(text('div', 'what mono', what));
    if (message) b.append(text('pre', 'printed', message));
    if (note) b.append(text('div', 'note', note));
    d.append(b);
    return d;
  }
  const NOTE = { pending: 'waiting', running: 'checking…', proved: 'proved; mm0-c is checking the proof…', accepted: 'accepted by mm0-c', rejected: 'rejected by mm0-c', failed: null };

  function renderOut(i) {
    const c = steps[i].cell, x = st[i], out = x.dom?.out;
    if (i !== cur || !out || c.kind === 'choice') return;
    const blocks = [];
    if (x.phase !== 'idle' && x.file) {
      const { items } = cellItems(i);
      const many = items.length > 1;
      for (const it of items) {
        const what = c.kind === 'predict' ? null : many || it.head !== 'expression' ? clip(firstLine(x.file.src.slice(it.from, it.to))) : null;
        const msg = it.lines.length ? it.lines.join('\n') : null;
        blocks.push(resBlock(it.state, what, msg, NOTE[it.state]));
      }
      if (x.syntax) blocks.push(resBlock('syntax', null, `Syntax error: ${x.syntax.message}`, 'Check the parentheses.'));
      if (x.phase === 'done') blocks.push(verdict(i));
    }
    out.replaceChildren(...blocks.filter(Boolean));
  }

  function verdict(i) {
    const c = steps[i].cell, x = st[i];
    const v = (cls, lead, rest) => { const d = el('div', `verdict ${cls}`); d.append(text('b', '', lead), document.createTextNode(' ' + rest)); return d; };
    const all = x.results.length > 0 && x.results.every((r) => r.ok) && !x.syntax;
    if (c.kind === 'predict') {
      const val = x.values?.find(Boolean);
      if (!val) return null;
      if (!x.guess.trim()) return v('info', 'No prediction.', 'That is the value above.');
      if (!val.ok) return v('info', 'It is an error.', `You said ${x.guess.trim()}.`);
      return sameValue(x.guess, val.out) || (x.guessS != null && sameValue(x.guessS, val.out)) ? v('good', 'Yes.', 'That is what it returns.') : v('soso', 'Not quite.', `You said ${x.guess.trim()}; the value is above.`);
    }
    if (c.expect === 'fail') return all ? v('good', 'Accepted.', 'This one was expected to fail; you found a way.') : v('info', 'It fails, as intended here.', 'Read what provable printed: the text below is about it.');
    if (c.kind === 'run') return all ? v('good', 'Accepted.', 'Later levels can use it.') : v('soso', 'Not accepted.', 'The levels after this one use the code as the lesson wrote it. "Start over" restores it here.');
    const goal = c.goal;
    if (x.solved) return v('good', 'Proved.', goal ? `${goal} is in the session, and the levels after this one use it.` : 'Everything here was accepted.');
    const wrongName = goal && x.results.some((r) => r.ok) && !x.results.some((r) => r.name === goal);
    if (wrongName) return v('soso', 'Accepted, under another name.', `Later levels refer to ${goal}; name it that.`);
    return v('soso', 'Not yet.', `Read what provable printed (hover an underline, or click a failed theorem's for suggestions), change it and check again, or go on.${steps[i].answer ? " If you go on, the later levels use the lesson's answer." : ''}`);
  }

  function renderChoice(i) {
    const c = steps[i].cell, x = st[i];
    [...x.dom.options.children].forEach((lab, k) => {
      lab.className = k === x.pick ? (c.options[k].correct ? 'picked right' : 'picked wrong') : c.options[k].correct ? 'right' : '';
    });
    const o = c.options[x.pick];
    const d = el('div', `verdict ${o.correct ? 'good' : 'soso'}`);
    d.append(text('b', '', o.correct ? 'Yes.' : 'Not this one.'), el('span', '', ' ' + inline(D[i].cell.options[x.pick].feedback)));
    x.dom.out.replaceChildren(d);
  }

  // ---- the header's progress, and the outline of sections and levels

  const CHECK = '<svg aria-hidden="true" width="11" height="11" viewBox="0 0 12 12" fill="none" stroke="currentColor" stroke-width="2"><path d="M2 6.5l2.5 2.5L10 3.5"/></svg>';
  function progress() {
    const n = st.filter((x) => x.done).length;
    $('bar').style.width = `${(100 * n) / steps.length}%`;
    $('count').textContent = `${n} of ${steps.length}`;
    // (the outline: each section with how much of it is done; the current
    // one open on its levels, a ✓ on each done; a lesson of one section
    // lists its levels alone)
    const mine = secOf(cur);
    const levels = (sec, flat) => {
      const ol = el('ol', flat ? 'lvls flat' : 'lvls');
      for (let k = sec.from; k < sec.to; k++) {
        const li = el('li', 'lvl');
        const b = el('button');
        b.type = 'button';
        const mark = el('span', 'mark', st[k].done ? CHECK : '');
        if (st[k].done) mark.setAttribute('aria-label', 'done');
        b.append(mark, el('span', '', inline(titles[k])));
        if (k === cur) b.setAttribute('aria-current', 'step');
        b.onclick = () => go(k);
        li.append(b);
        ol.append(li);
      }
      return ol;
    };
    let outline;
    if (secs.length < 2) outline = levels(secs[0] ?? { from: 0, to: steps.length }, true);
    else {
      outline = el('ol');
      for (const sec of secs) {
        const done = st.slice(sec.from, sec.to).filter((x) => x.done).length, all = sec.to - sec.from;
        const li = el('li', `sec${done === all ? ' done' : ''}`);
        const b = el('button');
        b.type = 'button';
        b.append(el('span', '', inline(sec.title ?? 'Introduction')), text('span', 'n', done === all ? '✓' : `${done}/${all}`));
        b.setAttribute('aria-expanded', String(sec === mine));
        b.setAttribute('aria-label', `${plain(sec.title ?? 'Introduction')}: ${done === all ? 'done' : `${done} of ${all} levels done`}`);
        b.onclick = () => { const f = st.slice(sec.from, sec.to).findIndex((x) => !x.done); go(sec.from + Math.max(0, f)); };
        li.append(b);
        if (sec === mine) li.append(levels(sec, false));
        outline.append(li);
      }
    }
    $('outline').replaceChildren(outline);
    $('outline').querySelector('[aria-current]')?.scrollIntoView({ block: 'nearest' });
  }

  // ---- the side panel: what the session has, and the details of an item

  let openFn = null;
  function renderSide() {
    const S = sessions[cur] ?? [];
    const x = st[cur];
    const r = prefixRun;
    // (the state of a session event, from the check of the session or of the cell)
    const stateOf = (k) => {
      const run = x.run ?? r;
      if (!run || run.file == null) return 'pending';
      const o = run.outs[k];
      if (!o) return run.lines ? 'pending' : 'running';
      const bad = [...o.printed, ...o.status].some((l) => /^\((error|open)\b/.test(l));
      if (bad) return 'failed';
      if (!run.lines) return 'proved';
      return run.verdict ? (run.verdict.ok ? 'accepted' : 'rejected') : 'proved';
    };
    // the session as the cell's check sees it (less what the cell redefines), then the cell's accepted events
    const names = new Set((x.file?.events ?? []).map((f) => f.name));
    const entries = [];
    let k = 0;
    for (const e of S) { if (x.file && names.has(e.name)) continue; entries.push({ ...e, state: x.run ? stateOf(k) : stateOf(S.indexOf(e)) }); k++; }
    if (x.file && x.run) x.file.events.forEach((f, j) => { if (x.results.find((q) => q.text === f.text)?.ok) entries.push({ name: f.name, text: f.text, state: stateOf(x.file.kept + j), mine: true }); });
    const here = [steps[cur].prose, steps[cur].cell?.code, steps[cur].after, steps[cur].hint, x.text].filter(Boolean).join('\n').toLowerCase();
    const mentioned = (name) => !!name && new RegExp(`(^|[^\\w-])${name.toLowerCase().replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}($|[^\\w-])`).test(here);
    const thms = entries.filter((e) => /^\(\s*(defthm|defprop)\b/.test(e.text)).reverse();
    const defs = entries.filter((e) => !/^\(\s*(defthm|defprop)\b/.test(e.text) && e.name);
    $('thms').replaceChildren(...(thms.length ? thms.map((t) => {
      const d = el('div', `rule${mentioned(t.name) ? ' here' : ''}`);
      const h = el('div', 'name');
      h.append(el('span', `dot s-${t.state}`), text('code', '', nm(t.name)));
      if (t.mine) h.append(text('span', 'tag', 'this level'));
      d.append(h);
      let stmt = t.text;
      try { const [f] = readAll(t.text); if (f?.items?.[3]) stmt = dedent(t.text, f.items[3]); } catch { /* the whole text */ }
      d.append(code('pre', 'code', stmt));
      return d;
    }) : [text('p', 'none', 'None yet.')]));
    $('thms-n').textContent = thms.length ? `${thms.length} · newest first` : '';
    const shown = defs.find((d) => d.name === openFn) ?? (openFn === '' ? null : defs.findLast((d) => mentioned(d.name)));
    const row = el('div', 'chips');
    row.append(...defs.map((d) => {
      const b = text('button', d === shown ? 'on' : '', nm(d.name));
      b.type = 'button';
      b.setAttribute('aria-pressed', String(d === shown));
      b.onclick = () => { openFn = d === shown ? '' : d.name; renderSide(); };
      return b;
    }));
    $('defs').replaceChildren(...(defs.length ? [row, ...(shown ? [code('pre', 'code', shown.text)] : [])] : [text('p', 'none', 'None yet.')]));
    // the goal of the section: proved in this level's session, or not yet
    const goal = secOf(cur).goal, chip = x.goalChip;
    if (goal && chip) {
      const proved = entries.some((e) => e.name === goal.name && /^\(\s*defthm/.test(e.text) && e.state !== 'failed');
      chip.textContent = proved ? 'Proved' : 'Not proved yet';
      chip.className = `chip ${proved ? 'ok' : 'open'}`;
    }
  }

  // a proved item's steps and MM0 (the worker's, of the cell's check)
  let detail = null;
  function openDetail(i, e) {
    detail = { name: e.name, head: e.head, tab: e.head === 'defthm' ? 'steps' : 'mm0', data: null };
    $('suggest').hidden = true;
    if (st[i].run === live && live?.lines) worker.postMessage({ type: 'detail', name: e.name });
    else detail.gone = true;
    renderDetail();
  }
  onDetail = (m) => { if (detail?.name === m.name) { detail.data = { steps: m.steps, mm0: m.mm0 }; renderDetail(); } };
  function renderDetail() {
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
    if (!detail.data) { body.replaceChildren(text('p', 'note', detail.gone ? 'This output is from an earlier visit: run the cell again for its proof steps and MM0.' : 'Loading…')); return; }
    if (detail.tab === 'steps') {
      body.replaceChildren(...(detail.data.steps ? [text('p', 'note', 'How the waterfall proved it: each goal by name, what simplification used, the inductions and their cases.'), renderSteps(detail.data.steps)] : [text('p', 'note', 'No proof record.')]));
    } else {
      body.replaceChildren(...(detail.data.mm0 ? [text('p', 'note', 'The statements its form added to the proof, as in the .mm0 text, and its proof, cut short.'), text('pre', 'mm0', detail.data.mm0)] : [text('p', 'note', 'Nothing to show.')]));
    }
  }
  for (const t of ['steps', 'mm0']) $(`detail-tab-${t}`).onclick = () => { if (detail) { detail.tab = t; renderDetail(); } };
  $('detail-close').onclick = () => { detail = null; renderDetail(); };

  // a failed theorem's suggestions, each with a button that edits the cell
  let sugg = null;
  function openSuggestions(i, e) {
    sugg = { i, name: e.name, applied: null };
    detail = null; renderDetail();
    renderSuggestions();
  }
  function renderSuggestions() {
    const box = $('suggest');
    if (!sugg || sugg.i !== cur) { box.hidden = true; return; }
    box.hidden = false;
    $('suggest-title').textContent = `Suggestions for ${nm(sugg.name)}`;
    const x = st[sugg.i], body = $('suggest-body');
    body.replaceChildren();
    if (sugg.applied) body.append(text('p', 'note', sugg.applied));
    const it = x.view?.state.field(itemsField).items.find((y) => y.name === sugg.name && y.head === 'defthm');
    const cps = (it?.lines ?? []).filter((l) => l.startsWith('(checkpoint ')).map(suggestions).filter((c) => c.list.length);
    if (!cps.length) { body.append(text('p', 'note', 'Its checkpoints suggest nothing to add. Hover the marker for them.')); return; }
    body.append(text('p', 'note', 'Each lemma passed the tests shown, but is not proved: once added, it is checked with the cell. Taking one is not always the lesson\'s way.'));
    for (const c of cps) for (const s of c.list) {
      const card = el('div', 'sug');
      card.append(code('pre', '', s.kind === 'lemma' ? s.defthm : s.entry));
      const row = el('div', 'row');
      row.append(text('span', 'what', s.kind === 'lemma' ? `lemma${s.tested ? `, tested on ${s.tested} cases` : ''}` : `hint on "${s.goal}"`));
      const b = text('button', '', s.kind === 'lemma' ? 'Add lemma' : 'Add hint');
      b.type = 'button';
      b.onclick = async () => {
        const typed = x.view.state.doc.toString();
        // (a suggestion is sexpr: in pythonic it is added to the cell's sexpr, and that shown as pythonic again)
        const sx = PY ? await toS(typed) : { ok: true, text: typed };
        if (!sx.ok) { sugg.applied = 'The cell does not read as it is.'; renderSuggestions(); return; }
        const doc = sx.text;
        const f = topForms(doc).find((y) => y.name === sugg.name && y.head === 'defthm');
        if (!f) return;
        let edit = s.kind === 'lemma' ? addLemma(doc, f.start, s.defthm) : addHint(doc, f.start, s.goal, s.key, s.value);
        if (!edit) { sugg.applied = 'That is in the cell already.'; renderSuggestions(); return; }
        if (PY) {
          const py = await toP(doc.slice(0, edit.from) + edit.insert + doc.slice(edit.to));
          if (py == null || x.view?.state.doc.toString() !== typed) return;
          edit = { from: 0, to: typed.length, insert: py };
        }
        x.view.dispatch({ changes: edit, userEvent: 'input.suggest' });
        sugg.applied = `Added ${s.kind === 'lemma' ? `the lemma ${s.name}` : `${s.key} ${s.value}`}. Check the cell again; Ctrl/Cmd-Z undoes it.`;
        renderSuggestions();
      };
      row.append(b);
      card.append(row);
      body.append(card);
    }
  }
  $('suggest-close').onclick = () => { sugg = null; renderSuggestions(); };
  function closePanels() { detail = null; sugg = null; renderDetail(); renderSuggestions(); }

  // ---- the page

  document.title = `${lesson.title} · Provable Lisp lessons`;
  $('crumb').textContent = entry.title;
  $('reset').onclick = () => { try { localStorage.removeItem(KEY); } catch { /* nothing kept */ } location.reload(); };
  addEventListener('hashchange', () => { const k = fromHash(); if (k !== null && k !== cur) go(k); });
  // for tests and debugging
  window.lessonView = { lesson, steps, shown: D, st, submit, go, get cur() { return cur; }, get ready() { return ready; }, sessions };
  await go(cur);
}

// ---------------------------------------------------------------------------
// a lesson (?lesson=id), or the map of them all

const wanted = new URLSearchParams(location.search).get('lesson');
if (!wanted) await showMap();
else await showLesson(index.lessons.find((l) => l.id === wanted) ?? index.lessons[0]);
