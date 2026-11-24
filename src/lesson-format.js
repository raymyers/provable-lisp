// The lesson file format, and a small Markdown renderer for its prose.
//
// A lesson is a Markdown file. `# Title` is its title; a line `---` starts a
// new step. Steps are shown one at a time, as the levels of the lesson: each
// has some prose and at most one thing to do, and the reader goes on whether
// or not they did it rightly.
//
// The thing to do is a fenced block whose info string names its kind:
//
//   ```lisp run [expect=fail]        code to run as it is (it can be edited)
//   ```lisp predict                  a form; the reader says what it returns
//   ```lisp exercise [goal=name]     code for the reader to complete; `goal`
//                                    is the theorem or function to get accepted
//                                    (expect=fail: the right answer fails here,
//                                    and the step is about why)
//   ```choice                        a question, then one option per line:
//                                    `( ) text :: feedback`, `(x)` if right
//
// and, anywhere in the step:
//
//   :::hint ... :::      shown on request
//   :::answer ... :::    code, shown on request (exercises)
//   :::after ... :::     prose shown once the reader has answered
//
// Two kinds of heading organize a lesson. `## Section` at the start of a step
// begins a section: a group of levels with its own tab (in a challenge lesson,
// one problem). `### Title` names the step in the level strip; without it the
// name is taken from what the step does (see levelTitle).
//
// A fenced block with any other info string is displayed as code. A `##`
// heading in a step's prose is also the tooltip of its level number.

const KINDS = new Set(['run', 'predict', 'exercise']);

/** Parse a lesson file: {title, steps: [{prose, cell, hint, answer, after}]}. */
export function parseLesson(text) {
  const lines = text.replace(/\r\n?/g, '\n').split('\n');
  let title = 'Lesson';
  const steps = [];
  let cur = null;
  const start = () => { cur = { prose: [], cell: null, hint: null, answer: null, after: null }; steps.push(cur); };
  start();
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const fence = /^```\s*(.*)$/.exec(line);
    if (fence) {
      const info = fence[1].trim().split(/\s+/).filter(Boolean);
      const body = [];
      for (i++; i < lines.length && !/^```\s*$/.test(lines[i]); i++) body.push(lines[i]);
      const kind = info[0] === 'choice' ? 'choice' : info.find((w) => KINDS.has(w));
      if (!kind) { cur.prose.push(line, ...body, '```'); continue; }
      if (cur.cell) throw new Error(`lesson step ${steps.length}: more than one thing to do (a second ${kind} block); start a new step with ---`);
      const attrs = Object.fromEntries(info.filter((w) => w.includes('=')).map((w) => w.split('=')));
      cur.cell = kind === 'choice' ? parseChoice(body, steps.length) : { kind, code: body.join('\n').trim(), ...attrs };
      continue;
    }
    const block = /^:::\s*(hint|answer|after)\s*$/.exec(line);
    if (block) {
      const body = [];
      for (i++; i < lines.length && !/^:::\s*$/.test(lines[i]); i++) body.push(lines[i]);
      cur[block[1]] = body.join('\n').trim();
      continue;
    }
    if (/^---+\s*$/.test(line)) { start(); continue; }
    const h23 = /^(##|###)\s+(.*)$/.exec(line);
    if (h23 && !cur.cell && !cur.prose.some((l) => l.trim())) { cur[h23[1] === '##' ? 'section' : 'title'] = h23[2].trim(); continue; }
    const h1 = /^#\s+(.*)$/.exec(line);
    if (h1 && steps.length === 1 && !cur.prose.some((l) => l.trim())) { title = h1[1].trim(); continue; }
    cur.prose.push(line);
  }
  return { title, steps: steps.map((s) => ({ ...s, prose: s.prose.join('\n').trim() })).filter((s) => s.prose || s.cell) };
}

const names = (src, re) => [...src.matchAll(re)].map((m) => m[1].toLowerCase());
const thmNames = (s) => (s.cell && s.cell.kind !== 'choice' && s.cell.kind !== 'predict' ? names(s.answer ?? s.cell.code, /\(\s*defthm\s+([^\s()]+)/gi) : []);

/**
 * The sections of a lesson: [{title, from, to, goal}] (levels from..to-1). The
 * goal of a section is the theorem it is about: one that a level shows failing
 * (a run cell marked expect=fail) and a later level of the section gets proved;
 * {name, form, at: the level that proves it}, or null.
 */
export function sections(lesson) {
  const out = [];
  lesson.steps.forEach((s, i) => { if (s.section || !out.length) out.push({ title: s.section ?? null, from: i, to: i + 1 }); else out.at(-1).to = i + 1; });
  for (const sec of out) {
    sec.goal = null;
    for (let i = sec.from; i < sec.to && !sec.goal; i++) {
      const s = lesson.steps[i];
      if (s.cell?.kind !== 'run' || s.cell.expect !== 'fail') continue;
      for (const n of thmNames(s)) {
        const at = lesson.steps.findIndex((t, k) => k > i && k < sec.to && t.cell?.expect !== 'fail' && thmNames(t).includes(n));
        if (at < 0) continue;
        const src = s.cell.code, m = new RegExp(`\\(\\s*defthm\\s+${n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}\\s+`, 'i').exec(src);
        const body = m ? readSexp(src, m.index + m[0].length) : null;
        sec.goal = { name: n, form: body ? dedent(src, body) : n, at };
        break;
      }
    }
  }
  return out;
}

/** The name of level i in the level strip. */
export function levelTitle(lesson, i, secs = sections(lesson)) {
  const s = lesson.steps[i], c = s.cell;
  if (s.title) return s.title;
  if (!c) return i === 0 ? 'Start' : 'Read';
  if (c.kind === 'choice') return 'Question';
  if (c.kind === 'predict') return 'Predict';
  const src = s.answer ?? c.code, thms = thmNames(s), funs = names(src, /\(\s*(?:defun|defn)\s+([^\s()]+)/gi);
  const goal = secs.find((x) => i >= x.from && i < x.to)?.goal;
  if (goal && thms.includes(goal.name)) {
    if (c.expect !== 'fail') return 'Proved';
    const k = lesson.steps.slice(0, i).filter((t) => t.cell?.expect === 'fail' && thmNames(t).includes(goal.name)).length;
    return `${['First', 'Second', 'Third', 'Fourth', 'Fifth'][k] ?? 'Another'} try`;
  }
  if (thms.length) return thms.at(-1);
  if (funs.length) return funs.length === 1 ? `Define ${funs[0]}` : 'Definitions';
  return c.kind === 'exercise' ? 'Your turn' : 'Run it';
}

/** Read one s-expression of `src` at `pos`: {start, end, items?} (items for a list), or null. */
export function readSexp(src, pos = 0) {
  let i = pos;
  const ws = () => { for (;;) { while (i < src.length && /\s/.test(src[i])) i++; if (src[i] === ';') { while (i < src.length && src[i] !== '\n') i++; } else break; } };
  const one = () => {
    ws();
    if (i >= src.length || src[i] === ')') return null;
    const start = i;
    if (src[i] === "'" || src[i] === '`' || src[i] === ',') { i++; const x = one(); return x && { start, end: x.end }; }
    if (src[i] === '(') {
      i++;
      const items = [];
      for (;;) { ws(); if (i >= src.length) return null; if (src[i] === ')') { i++; return { start, end: i, items }; } const x = one(); if (!x) return null; items.push(x); }
    }
    if (src[i] === '"') { i++; while (i < src.length && src[i] !== '"') i += src[i] === '\\' ? 2 : 1; i++; return { start, end: i }; }
    while (i < src.length && !/[\s()]/.test(src[i])) i++;
    return { start, end: i };
  };
  return one();
}
const textOf = (src, x) => src.slice(x.start, x.end);
const head = (src, x) => (x.items?.[0] && !x.items[0].items ? textOf(src, x.items[0]).toLowerCase() : null);
/** The text of a subexpression, with its later lines moved left by the column it starts in. */
function dedent(src, x) {
  const col = x.start - (src.lastIndexOf('\n', x.start - 1) + 1);
  return textOf(src, x).split('\n').map((l, k) => (k ? l.replace(new RegExp(`^ {0,${col}}`), '') : l)).join('\n');
}

/**
 * What a defthm does as a rule: {name, when: [hypotheses], lhs, rhs, arrow,
 * rule}. `arrow` is '→' for an equation (or a term rewritten to t) and '⇔'
 * for an iff, used only in tests; `rule` is false with :rule-classes nil.
 */
export function ruleShape(src) {
  const x = readSexp(src);
  if (!x?.items || head(src, x) !== 'defthm' || x.items.length < 3) return null;
  const t = (y) => dedent(src, y);
  let body = x.items[2];
  const when = [];
  while (head(src, body) === 'implies' && body.items.length === 3) {
    const h = body.items[1];
    if (head(src, h) === 'and') when.push(...h.items.slice(1).map(t)); else when.push(t(h));
    body = body.items[2];
  }
  const hd = head(src, body);
  const rule = !/:rule-classes\s+nil/i.test(src.slice(x.items[2].end));
  const out = { name: textOf(src, x.items[1]).toLowerCase(), when, rule };
  if ((hd === 'equal' || hd === 'iff') && body.items.length === 3) return { ...out, lhs: t(body.items[1]), rhs: t(body.items[2]), arrow: hd === 'iff' ? '⇔' : '→' };
  if (hd === 'not' && body.items.length === 2) return { ...out, lhs: t(body.items[1]), rhs: 'nil', arrow: '→' };
  return { ...out, lhs: t(body), rhs: 't', arrow: '→' };
}

function parseChoice(body, n) {
  const question = [], options = [];
  for (const l of body) {
    const m = /^\s*\(( |x|X)\)\s*(.*)$/.exec(l);
    if (!m) { if (!options.length) question.push(l); continue; }
    const [text, feedback = ''] = m[2].split(/\s+::\s+/);
    options.push({ text: text.trim(), feedback: feedback.trim(), correct: m[1] !== ' ' });
  }
  if (options.length < 2) throw new Error(`lesson step ${n}: a choice needs at least two options`);
  return { kind: 'choice', question: question.join('\n').trim(), options };
}

const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

/** Inline Markdown: `code`, **bold**, *italic*, [text](url). */
export function inline(src) {
  // code spans are set aside first, so that emphasis can contain them
  const codes = [];
  const held = src.replace(/`([^`]*)`/g, (m, c) => { codes.push(c); return `\u0001${codes.length - 1}\u0001`; });
  return esc(held)
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/(^|[^*\w])\*([^*\s][^*]*)\*/g, '$1<em>$2</em>')
    .replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, (m, t, u) => (/^(https?:|\?|#|\.{0,2}\/)/.test(u) ? `<a href="${u}"${/^https?:/.test(u) ? ' target="_blank" rel="noopener"' : ''}>${t}</a>` : m))
    .replace(/\u0001(\d+)\u0001/g, (m, k) => `<code>${esc(codes[+k])}</code>`);
}

/** Block Markdown to HTML: paragraphs, ## headings, lists, quotes, fenced code. */
export function markdown(src) {
  const lines = src.split('\n');
  const out = [];
  let para = [];
  const flush = () => { if (para.length) { out.push(`<p>${inline(para.join(' '))}</p>`); para = []; } };
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i];
    if (/^```/.test(l)) {
      flush();
      const body = [];
      for (i++; i < lines.length && !/^```\s*$/.test(lines[i]); i++) body.push(lines[i]);
      out.push(`<pre class="code">${esc(body.join('\n'))}</pre>`);
    } else if (/^#{2,4}\s/.test(l)) {
      flush();
      const n = /^#+/.exec(l)[0].length;
      out.push(`<h${n}>${inline(l.replace(/^#+\s*/, ''))}</h${n}>`);
    } else if (/^\s*(-|\d+\.)\s+/.test(l)) {
      flush();
      const ordered = /^\s*\d+\./.test(l);
      const items = [];
      for (; i < lines.length && (/^\s*(-|\d+\.)\s+/.test(lines[i]) || (/^\s{2,}\S/.test(lines[i]) && items.length)); i++) {
        if (/^\s*(-|\d+\.)\s+/.test(lines[i])) items.push(lines[i].replace(/^\s*(-|\d+\.)\s+/, ''));
        else items[items.length - 1] += ' ' + lines[i].trim();
      }
      i--;
      out.push(`<${ordered ? 'ol' : 'ul'}>${items.map((x) => `<li>${inline(x)}</li>`).join('')}</${ordered ? 'ol' : 'ul'}>`);
    } else if (/^>\s?/.test(l)) {
      flush();
      const body = [];
      for (; i < lines.length && /^>\s?/.test(lines[i]); i++) body.push(lines[i].replace(/^>\s?/, ''));
      i--;
      out.push(`<blockquote>${inline(body.join(' '))}</blockquote>`);
    } else if (!l.trim()) flush();
    else para.push(l.trim());
  }
  flush();
  return out.join('\n');
}

/** The name an event introduces: (defthm name ..), (defun name ..); or null. */
export function eventName(text) {
  const m = /^\(\s*(?:defthm|defun|defn|prove-lemma|defconst|defmacro)\s+([^\s()]+)/i.exec(text.trim());
  return m ? m[1].toLowerCase() : null;
}

/** Printed values compared as a reader would: case and spacing do not matter. */
export const sameValue = (a, b) => norm(a) === norm(b);
const norm = (s) => s.trim().toLowerCase().replace(/^'/, '').replace(/\s+/g, ' ').replace(/\(\s+/g, '(').replace(/\s+\)/g, ')');
