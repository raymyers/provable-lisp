// The marks a checked document gets in a code editor: the items of its text
// (defun, deftype, defalias, defthm, ..) each with a gutter marker for its
// state, the expression an error's :at is about underlined, and a hover that
// shows what provable printed about an item. Used by the editor (editor.js), on
// the whole file, and by the lessons page (lessons.js), on each cell, whose
// forms are part of a larger file.
//
// An item is {name, head, from, to, form, state, lines, warned, at}: `form`
// the index of its top-level form in the checked file, `state` one of
// LABEL's, `lines` what provable printed about it, `at` the range its error is
// about (an error's :at; else, for an item that failed, as a theorem the
// waterfall could not prove (E021) or a def's open measure (E030), its name).

import {
  StateField, StateEffect, RangeSet, EditorView, Decoration, GutterMarker, gutter, hoverTooltip,
} from './vendor/codemirror.js';
import { parseLine, errorAt, extentAt, readAll, importsOf, ownsItem, lineTargets } from './forms.js';

export const setItems = StateEffect.define(); // {items, syntax}
export const itemsField = StateField.define({
  create: () => ({ items: [], syntax: null }),
  update(v, tr) {
    let { items, syntax } = v;
    if (tr.docChanged) {
      items = items.map((e) => ({ ...e, from: tr.changes.mapPos(e.from, 1), to: tr.changes.mapPos(e.to, -1), at: e.at && { ...e.at, from: tr.changes.mapPos(e.at.from, 1), to: tr.changes.mapPos(e.at.to, -1) } }));
      if (syntax) syntax = { ...syntax, from: tr.changes.mapPos(syntax.from, 1), to: tr.changes.mapPos(syntax.to, -1) };
    }
    for (const ef of tr.effects) if (ef.is(setItems)) ({ items, syntax } = ef.value);
    return { items, syntax };
  },
});

class StatusMarker extends GutterMarker {
  constructor(state, title, tip = true) { super(); this.state = state; this.title = title; this.tip = tip; }
  eq(o) { return o.state === this.state && o.title === this.title && o.tip === this.tip; }
  toDOM() {
    const d = document.createElement('span');
    d.className = `dot s-${this.state}`;
    // (a marker that says all is well has no tip: its colour says it)
    if (this.tip) d.title = this.title;
    d.setAttribute('aria-label', this.title);
    return d;
  }
}

export const PROVED = ['proved', 'accepted'];
export const LABEL = { pending: 'not checked', running: 'checking', proved: 'proved; mm0-c is checking the proof', accepted: 'proved, and accepted by mm0-c', failed: 'not proved', rejected: 'rejected by mm0-c' };

/** Whether item `e` has something to say: it failed, or it has a warning. Its marker and its first line have a tip only then. */
export const loud = (e) => e.state === 'failed' || e.state === 'rejected' || e.warned;

/** The gutter of markers; `click(view, item)` is called on a click on an item's marker (true: handled). */
export function statusGutter(click) {
  return gutter({
    class: 'cm-status-gutter',
    markers(view) {
      const { items, syntax } = view.state.field(itemsField);
      const doc = view.state.doc;
      const ms = items.map((e) => new StatusMarker(e.state + (e.warned ? ' s-warn' : ''), LABEL[e.state], loud(e)).range(doc.lineAt(Math.min(e.from, doc.length)).from));
      if (syntax) ms.push(new StatusMarker('syntax', syntax.message).range(doc.lineAt(Math.min(syntax.from, doc.length)).from));
      ms.sort((a, b) => a.from - b.from);
      return RangeSet.of(ms.filter((m, i) => i === 0 || m.from !== ms[i - 1].from));
    },
    initialSpacer: () => new StatusMarker('pending', ''),
    domEventHandlers: {
      click(view, line) {
        const e = view.state.field(itemsField).items.find((x) => view.state.doc.lineAt(Math.min(x.from, view.state.doc.length)).from === line.from);
        return e ? !!click(view, e) : false;
      },
    },
  });
}

const errMark = Decoration.mark({ class: 'cm-ev-error' });

// (the gutter markers carry the status; a reading error, and the expression
// an error is about, are marked in the text)
export const decorations = EditorView.decorations.compute([itemsField], (state) => {
  const { items, syntax } = state.field(itemsField);
  const doc = state.doc, ds = [];
  if (syntax && syntax.to > syntax.from) ds.push(errMark.range(syntax.from, Math.min(syntax.to, doc.length)));
  for (const e of items) if (e.at && e.at.to > e.at.from && e.at.to <= doc.length) ds.push(errMark.range(e.at.from, e.at.to));
  return Decoration.set(ds, true);
});

/**
 * The hover: an item's report on its underline, and near its first line when
 * it failed or has a warning; `more(item)` adds lines. An item that is well
 * says nothing (its marker is enough; a click on it opens what it printed).
 */
export function details(more = () => []) {
  return hoverTooltip((view, pos) => {
    const { items, syntax } = view.state.field(itemsField);
    if (syntax && pos >= syntax.from && pos <= syntax.to) return tip(syntax.from, 'syntax', syntax.message);
    // (an underlined expression: its item's report; else only near the item's
    // first line, so that hovering inside a long body stays quiet)
    const under = items.find((x) => x.at && pos >= x.at.from && pos <= x.at.to);
    if (under) return tip(under.at.from, under.state, [`${under.head} ${under.name ?? ''}: ${LABEL[under.state]}`, ...under.lines].join('\n\n'));
    const e = items.find((x) => pos >= x.from && pos <= x.to && view.state.doc.lineAt(pos).number === view.state.doc.lineAt(x.from).number);
    if (!e || !loud(e)) return null;
    return tip(e.from, e.state, [`${e.head} ${e.name ?? ''}: ${LABEL[e.state]}`, ...e.lines, ...more(e)].join('\n\n'));
  });
}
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

export const markTheme = EditorView.theme({
  '.cm-status-gutter .cm-gutterElement': { padding: '0 4px 0 6px', display: 'flex', alignItems: 'center' },
  '.cm-ev-error': { textDecoration: 'underline wavy var(--err)' },
  '.cm-tooltip': { border: '1px solid var(--line)', backgroundColor: 'var(--panel)', color: 'var(--fg)' },
  '.cm-ev-tip': { whiteSpace: 'pre-wrap', fontFamily: 'ui-monospace, Menlo, monospace', fontSize: '12px', padding: '6px 10px', maxWidth: '680px', maxHeight: '420px', overflow: 'auto' },
  '.tip-accepted': { borderLeft: '3px solid var(--ok)' },
  // (a name's hover: its signature, then what and where it is, then its doc)
  '.tip-name': { whiteSpace: 'normal', fontFamily: 'inherit', borderLeft: '3px solid var(--accent, var(--muted))' },
  '.name-doc pre': { margin: '0 0 4px', whiteSpace: 'pre-wrap', fontFamily: 'ui-monospace, Menlo, monospace' },
  '.name-about': { color: 'var(--muted)', fontSize: '12px' },
  '.name-text': { marginTop: '6px', whiteSpace: 'pre-wrap', fontSize: '12.5px' },
  '.cm-completionInfo .name-doc': { maxWidth: '420px' },
  '.tip-failed, .tip-rejected, .tip-syntax': { borderLeft: '3px solid var(--err)' },
});

/**
 * Where an error's :at points in `view`'s document: the extent of the
 * expression there, {from, to}, or null. The :at is in the checked file
 * `main`; `toDoc(line, col)` maps it to an offset in the document (by default
 * the document is the file), or null when it is outside it.
 */
export function atRange(view, text, main, toDoc) {
  const at = errorAt(text);
  if (!at || (at.file && at.file !== main)) return null;
  const doc = view.state.doc;
  let from;
  if (toDoc) from = toDoc(at.line, at.col);
  else {
    if (at.line < 1 || at.line > doc.lines) return null;
    const line = doc.line(at.line);
    from = Math.min(line.from + at.col - 1, line.to);
  }
  if (from == null || from < 0 || from > doc.length) return null;
  return { from, to: extentAt(doc.toString(), from) };
}

/**
 * A line provable printed about an item (a report, an error, a warning): noted
 * on the items it names. `unit`: the form whose check printed it, if any. An
 * error or warning that names none of that form's items (a constructor's
 * clash, an impl's method) is that form's too (`lineTargets`), and the :at
 * underline goes on it when it is inside the form.
 */
export function noteLine(view, items, syntax, text, main, toDoc, unit = null) {
  const l = parseLine(text);
  if (l.head === 'error' && l.name === main) {
    // (E001: a reading error, at :at; marked to the end of its line)
    const r = atRange(view, l.text, main, toDoc);
    if (r) return { from: r.from, to: Math.max(view.state.doc.lineAt(r.from).to, r.from + 1), message: l.text };
    return syntax;
  }
  const at = l.head === 'error' ? atRange(view, l.text, main, toDoc) : null;
  // (an error in an imported file: on the import of that file, or else of
  // the file that imports it, the first)
  const where = l.head === 'error' ? errorAt(l.text) : null;
  if (where?.file && where.file !== main && !toDoc) {
    const imps = importsOf(view.state.doc.toString());
    const imp = imps.find((i) => i.file === where.file) ?? imps[0];
    for (const e of imp ? items.filter((x) => x.head === 'import' && x.from <= imp.from && imp.from < x.to) : []) {
      e.lines.push(l.text);
      e.state = 'failed';
      e.at = { from: imp.from, to: imp.to };
    }
  }
  const flagged = l.head === 'error' || l.head === 'warning';
  for (const { e, named } of lineTargets(items, l.name, flagged ? unit : null, flagged ? at?.from : null)) {
    e.lines.push(l.text);
    if (l.head === 'warning') e.warned = true;
    if (l.head === 'error') e.state = 'failed';
    if (at && (named || (e.from <= at.from && at.from < e.to))) e.at = at;
  }
  return syntax;
}

/** One form's output (a step's, or a kept form's): its items' results. */
export function applyUnit(view, items, syntax, unit, printed, status, main, toDoc) {
  for (const e of items) if (e.form === unit) { e.state = 'running'; e.lines = []; e.warned = false; e.at = null; }
  for (const t of printed) syntax = noteLine(view, items, syntax, t, main, toDoc, unit);
  for (const t of status) {
    const c = parseLine(t);
    for (const e of items.filter((x) => ownsItem(x, c.name))) {
      // (a def's measure items: the def failed if one of them did)
      if (e.name === c.name || e.state !== 'failed') e.state = c.head === 'proven' || c.head === 'passed' ? 'proved' : 'failed';
      e.lines.unshift(c.text);
    }
  }
  // (a form with no gate line of its own, as a defun or a deftype, is done)
  for (const e of items) if (e.form === unit && e.state === 'running') e.state = 'proved';
  // (an item that failed with no :at: its name is underlined)
  for (const e of items) if (e.form === unit && e.state === 'failed' && !e.at) e.at = nameRange(view, e);
  return syntax;
}

/** The range of item `e`'s name in `view` ({from, to, name: true}), or null. */
export function nameRange(view, e) {
  if (!view || e.to > view.state.doc.length) return null;
  let f;
  try { [f] = readAll(view.state.doc.sliceString(e.from, e.to)); } catch { return null; }
  let n = f?.items?.[1];
  if (n?.kind === 'list') n = n.items[0];
  return n?.kind === 'atom' ? { from: e.from + n.start, to: e.from + n.end, name: true } : null;
}
