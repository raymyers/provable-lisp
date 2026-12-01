/**
 * Tree-sitter grammar for Provable Lisp (cannon-lisp), following canon's own
 * reader (rust/src/syntax.rs): a `#lang provable-lisp` line, `#extract`
 * lines, `;` comments,
 * lists, strings with backslash escapes, integers (an optional `-` and
 * digits) and symbols (anything else up to whitespace, a paren, a quote or a
 * `;`). Symbols starting with `:` are told apart as keywords (hint and rule
 * keys such as `:induct`), for highlighting only.
 */
module.exports = grammar({
  name: 'provable_lisp',

  extras: $ => [/\s/, $.comment],

  rules: {
    source_file: $ => repeat(choice($.lang_line, $.extract_line, $._form)),

    lang_line: _ => token(prec(2, seq('#lang', /[^\n;]*/))),

    // `#extract common-lisp`: a target language of canon extract (ADR 0008)
    extract_line: _ => token(prec(2, seq('#extract', /[^\n;]*/))),

    _form: $ => choice($.list, $.number, $.string, $.keyword, $.symbol),

    list: $ => seq('(', repeat($._form), ')'),

    comment: _ => token(seq(';', /[^\n]*/)),

    number: _ => /-?[0-9]+/,

    string: $ => seq(
      '"',
      repeat(choice($.string_content, $.escape_sequence)),
      token.immediate('"'),
    ),
    string_content: _ => token.immediate(prec(1, /[^"\\]+/)),
    escape_sequence: _ => token.immediate(/\\(.|\n)/),

    keyword: _ => /:[^\s()";]*/,

    // Any other token: the three cases keep it from overlapping a number or
    // a keyword, so the longest-match rule alone decides (`-`, `-x`, `12x`).
    symbol: _ => token(choice(
      /[^\s()";:0-9-][^\s()";]*/,
      /-([^\s()";0-9][^\s()";]*)?/,
      /-?[0-9]+[^\s()";0-9][^\s()";]*/,
    )),
  },
});
