/**
 * Tree-sitter grammar for Provable Lisp, in its two syntaxes
 * (docs/adr/0010-syntaxes.md). The file's first line says which:
 * `#lang provable-lisp :syntax pythonic` starts a pythonic file, and any
 * other file is sexpr.
 *
 * sexpr follows provable's reader (src/provable/src/syntax.rs): a
 * `#lang provable-lisp` line, `;` comments, lists, strings with backslash
 * escapes, integers (an optional `-` and digits) and symbols (anything else
 * up to whitespace, a paren, a quote or a `;`). Symbols starting with `:` are
 * told apart as keywords (hint and rule keys such as `:induct`), for
 * highlighting only.
 *
 * pythonic is read for the editor, not as provable reads it (src/provable/src/doc.rs
 * is the reader that counts): a file is its top-level forms, each from a line
 * that starts in the first column to the next such line, and a form is its
 * tokens and its groups in parentheses and brackets. Blocks are not nodes.
 * What the queries need is told apart: a defining keyword with the name it
 * defines (`fun f`, `thm t`, `type T`), and a call (`f(`).
 */

// what ends a pythonic name: whitespace, brackets, punctuation, an
// operator's character
const NAME = '[^\\s()\\[\\],:"#|`+*/%=<>-]';
const DEFINES = ['fun', 'thm', 'test', 'prop', 'type', 'alias', 'const', 'interface', 'impl'];

module.exports = grammar({
  name: 'provable_lisp',

  externals: $ => [$._form_end],

  extras: $ => [/\s/, $.comment, $.hash_comment],

  rules: {
    source_file: $ => choice(
      $.pythonic,
      repeat(choice($.lang_line, $._form)),
    ),

    // ---- sexpr

    lang_line: _ => token(prec(2, seq('#lang', /[^\n;]*/))),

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

    // ---- pythonic

    pythonic: $ => seq(
      alias($._pythonic_lang, $.lang_line),
      repeat($.form),
    ),
    _pythonic_lang: _ => token(prec(3, /#lang[ \t]+[^\s]+[^\n]*:syntax[ \t]+pythonic[^\n]*/)),

    hash_comment: _ => token(seq('#', /[^\n]*/)),

    // (the end is the scanner's: before a line that starts in the first
    // column and is no `|`, `elif` or `else`, src/scanner.c)
    form: $ => seq(repeat1($._item), $._form_end),

    _item: $ => choice(
      $.definition,
      $.call,
      $.parens,
      $.brackets,
      $.identifier,
      // (a defining keyword that defines nothing is a name: `f(type, test)`)
      alias(choice(...DEFINES), $.identifier),
      $.quoted_name,
      $.number,
      $.string,
      alias($._pythonic_keyword, $.keyword),
      $.operator,
      ':', ',', '|', ':=',
    ),

    definition: $ => prec(1, seq(
      field('kind', alias(choice(...DEFINES), $.def_keyword)),
      field('name', choice($.identifier, $.quoted_name)),
    )),

    call: $ => seq(
      field('function', choice($.identifier, $.quoted_name)),
      field('arguments', alias($._call_parens, $.parens)),
    ),
    _call_parens: $ => seq(token.immediate('('), repeat($._item), ')'),

    parens: $ => seq('(', repeat($._item), ')'),
    brackets: $ => seq('[', repeat($._item), ']'),

    identifier: _ => new RegExp(`${NAME}+`),
    quoted_name: _ => /`[^`\n]*`/,
    _pythonic_keyword: _ => new RegExp(`:${NAME}+`),
    // (a run of operator characters is one token: `<=`, `->`)
    // (`??` before a name's turn: its characters may be in a name)
    operator: _ => choice(/[-+*\/%=<>]+/, token(prec(1, '??'))),
  },
});
