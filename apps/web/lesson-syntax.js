// A lesson in the pythonic syntax, made from the lesson as it is written (in
// sexpr; the format of lesson-format.js): the code is converted, by provable
// (ADR 0010), and the prose is kept.
//
//   - a fenced block of code (```lisp ..) and an :::answer are converted as
//     files are; a block marked `output` is what provable prints, and stays;
//   - a code span in the prose (`(rev (rev a))`, `app-nil`, `:do-not-induct`)
//     is converted and written on one line; a form's keyword alone (`defthm`)
//     becomes its pythonic keyword (`thm`);
//   - a span or a block that does not convert is an error: nothing is left in
//     the other syntax unseen. In a span's place, `{=text=}` is `text` in
//     both (ACL2's code, a shell command), and `{=one=|=other=}` is `one` in
//     sexpr and `other` in pythonic;
//   - prose that must differ is written twice:
//       :::sexpr ... :::       kept in the sexpr lesson only
//       :::pythonic ... :::    kept in the pythonic lesson only (its code
//                              spans and blocks are pythonic already)
//
// `convert(text)` gives sexpr `text` (forms and comments, no #lang line) in
// pythonic, or throws.

const KEYWORDS = { defun: 'fun', defthm: 'thm', deftest: 'test', defprop: 'prop', deftype: 'type', defalias: 'alias', defconstant: 'const', definterface: 'interface', defimpl: 'impl' };

/** A code span in pythonic, on one line. */
function span(code, convert, where) {
  if (KEYWORDS[code]) return KEYWORDS[code];
  let out;
  try { out = convert(code); } catch (e) { throw new Error(`${where}: the code span \`${code}\` does not convert (${e.message}); write it as {=${code}=} to keep it as it is`); }
  // (on one line: forms side by side; a call broken inside its brackets is joined)
  const lines = out.trim().split('\n').map((l) => l.trim());
  if (lines.some((l) => /:$|^\||^(elif|else)\b|:=/.test(l)) && lines.length > 1) throw new Error(`${where}: the code span \`${code}\` is a form with a block in pythonic; use a fenced block, or {=one=|=other=}`);
  return lines.join(' ').replace(/([(\[]) /g, '$1').replace(/ ([)\]])/g, '$1');
}

/** The prose `line` with its code spans converted. */
const spans = (line, convert, where) => line.replace(/`([^`\n]+)`/g, (_, c) => `\`${span(c, convert, where)}\``);
const LITERAL = /(\{=[^\n]*?=(?:\|=[^\n]*?=)?\})/;
/** `{=text=}` is `text` as a code span in both syntaxes; `{=one=|=other=}` is `one` in sexpr, `other` in pythonic. */
const literal = (mark, py) => { const m = /^\{=(.*?)=(?:\|=(.*?)=)?\}$/.exec(mark); return `\`${py && m[2] !== undefined ? m[2] : m[1]}\``; };

/** The lesson `md` as its reader gets it: in sexpr (`convert` null: only the marks are resolved), or in pythonic. */
export function lessonIn(md, convert) {
  const py = !!convert;
  const lines = md.replace(/\r\n?/g, '\n').split('\n');
  const out = [];
  const code = (body, n) => {
    const text = body.join('\n');
    if (!py || !text.trim()) return body;
    try { return convert(text).replace(/\n+$/, '').split('\n'); } catch (e) { throw new Error(`line ${n}: the code does not convert (${e.message})`); }
  };
  const prose = (l, n) => {
    // (spans first: a literal's backticks are not a span to convert)
    return l.split(LITERAL).map((p, k) => (k % 2 ? literal(p, py) : py ? spans(p, convert, `line ${n}`) : p)).join('');
  };
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const fence = /^```\s*(.*)$/.exec(line);
    if (fence) {
      const info = fence[1].trim().split(/\s+/).filter(Boolean);
      const body = [];
      const at = i + 1;
      for (i++; i < lines.length && !/^```\s*$/.test(lines[i]); i++) body.push(lines[i]);
      if (info[0] === 'choice') out.push(line, ...body.map((b, k) => prose(b, at + k + 1)), '```');
      else if (info[0] === 'lisp' && !info.includes('output')) out.push(line, ...code(body, at), '```');
      else out.push(line, ...body, '```');
      continue;
    }
    const only = /^:::\s*(sexpr|pythonic)\s*$/.exec(line);
    if (only) {
      const body = [];
      for (i++; i < lines.length && !/^:::\s*$/.test(lines[i]); i++) body.push(lines[i]);
      if ((only[1] === 'pythonic') === py) out.push(...body);
      continue;
    }
    if (/^:::\s*answer\s*$/.test(line)) {
      const body = [];
      const at = i + 1;
      for (i++; i < lines.length && !/^:::\s*$/.test(lines[i]); i++) body.push(lines[i]);
      out.push(line, ...code(body, at), ':::');
      continue;
    }
    out.push(prose(line, i + 1));
  }
  return out.join('\n');
}
