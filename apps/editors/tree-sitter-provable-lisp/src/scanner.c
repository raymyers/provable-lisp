// The one token the grammar cannot say: the end of a pythonic top-level
// form. A form ends before the next line of code that starts in the first
// column, unless that line goes on with the form above it (a `|` case, an
// `elif`, an `else`, a closing bracket), and at the end of the file. This is
// the rule of apps/web/forms.js (pyForms).
//
// The token is empty and sits right after the form's last token, so the
// blank lines and comments after a form are not part of it. The scanner
// keeps no state.

#include "tree_sitter/parser.h"

#include <stdbool.h>
#include <stdint.h>

enum TokenType { FORM_END };

void *tree_sitter_provable_lisp_external_scanner_create(void) { return NULL; }
void tree_sitter_provable_lisp_external_scanner_destroy(void *payload) {}
unsigned tree_sitter_provable_lisp_external_scanner_serialize(void *payload, char *buffer) { return 0; }
void tree_sitter_provable_lisp_external_scanner_deserialize(void *payload, const char *buffer, unsigned length) {}

// (what may follow `elif` or `else` where it is the keyword and no name)
static bool ends_name(int32_t c) {
  return c == 0 || c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ':' || c == '(' || c == '[' || c == '#';
}

static bool word(TSLexer *lexer, const char *rest) {
  for (; *rest; rest++) {
    if (lexer->lookahead != (int32_t)*rest) return false;
    lexer->advance(lexer, false);
  }
  return lexer->eof(lexer) || ends_name(lexer->lookahead);
}

bool tree_sitter_provable_lisp_external_scanner_scan(void *payload, TSLexer *lexer, const bool *valid_symbols) {
  if (!valid_symbols[FORM_END]) return false;
  // The token is empty: everything read from here on is only looked at.
  lexer->mark_end(lexer);
  bool new_line = false;
  uint32_t column = 1; // (not at a line's start until a newline is seen)
  for (;;) {
    if (lexer->eof(lexer)) break; // the file's end ends the form
    int32_t c = lexer->lookahead;
    if (c == '\n') {
      new_line = true;
      column = 0;
      lexer->advance(lexer, false);
    } else if (c == ' ' || c == '\t' || c == '\r') {
      column++;
      lexer->advance(lexer, false);
    } else if (c == '#') {
      // a comment belongs to no form: the next line of code decides
      while (!lexer->eof(lexer) && lexer->lookahead != '\n') lexer->advance(lexer, false);
    } else {
      // the next token of code
      if (!new_line || column > 0) return false;
      if (c == '|' || c == ')' || c == ']') return false;
      if (c == 'e') {
        lexer->advance(lexer, false);
        if (lexer->lookahead == 'l') {
          lexer->advance(lexer, false);
          if (lexer->lookahead == 'i' ? word(lexer, "if") : word(lexer, "se")) return false;
        }
      }
      break;
    }
  }
  lexer->result_symbol = FORM_END;
  return true;
}
