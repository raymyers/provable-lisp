//! The two syntaxes, `sexpr` and `pythonic` (ADR 0010).
//!
//! A file is written in one of them, as its `#lang` line says
//! (`#lang provable-lisp :syntax pythonic`; sexpr without it). Both are read
//! to the same forms, so nothing after the reader knows which it was.
//!
//! This module holds the **document**: the forms with their comments and
//! blank lines, which is what a conversion keeps (layout is not kept: each
//! syntax has one canonical layout). It has a reader and a printer of the
//! document for each syntax, and the pythonic reader of forms for the
//! checker ([`read_pythonic`]). The sexpr reader of forms is
//! [`crate::syntax`]'s, as before.
//!
//! Pythonic has a plain layer that knows no form (`f(a, b)`, `[a, b]`,
//! `a + b`, `:k v`), which makes it total, and a table of rows over it
//! (`fun f(x: T) -> R:`, `match e` with `| p: e`, `if c:` .. `else:` ..):
//! [`row`] is that table for the printer, `row_p` for the reader.

use crate::syntax::{line_col_of, At, CanonError, Result, Sexp, Spans, DIALECT};
use std::collections::HashMap;

/// The width of the canonical layout.
const W: usize = 78;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Syntax {
  Sexpr,
  Pythonic,
}

impl Syntax {
  pub fn parse(s: &str) -> Option<Syntax> {
    match s {
      "sexpr" => Some(Syntax::Sexpr),
      "pythonic" => Some(Syntax::Pythonic),
      _ => None,
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
  /// How many leader characters (`;` or `#`) it starts with.
  pub n: usize,
  pub text: String,
}

/// What stands on a line of its own before a form: a comment or a blank line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trivia {
  Blank,
  Comment(Comment),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
  Sym(String),
  /// An integer, as written.
  Num(String),
  Str(String),
  List(Vec<Node>),
}

/// A form of a document. `lead` is the comments and blank lines before it,
/// `trail` a comment after it on its line, `dangle` (of a list) the comments
/// before its close.
#[derive(Clone, Debug)]
pub struct Node {
  pub kind: Kind,
  pub lead: Vec<Trivia>,
  pub trail: Option<Comment>,
  pub dangle: Vec<Trivia>,
  /// Where it starts in its source text (a byte offset).
  pub pos: usize,
  // (the pythonic reader's: its first and last token, and its closing bracket)
  first: usize,
  last: usize,
  close: Option<usize>,
}

impl PartialEq for Node {
  fn eq(&self, o: &Node) -> bool { self.kind == o.kind && self.lead == o.lead && self.trail == o.trail && self.dangle == o.dangle }
}
impl Eq for Node {}

impl Node {
  fn new(kind: Kind, pos: usize) -> Node { Node { kind, lead: vec![], trail: None, dangle: vec![], pos, first: 0, last: 0, close: None } }
  pub fn sym(s: &str) -> Node { Node::new(Kind::Sym(s.into()), 0) }
  pub fn list(items: Vec<Node>) -> Node { Node::new(Kind::List(items), 0) }
  fn items(&self) -> Option<&[Node]> {
    if let Kind::List(l) = &self.kind { Some(l) } else { None }
  }
  fn as_sym(&self) -> Option<&str> {
    if let Kind::Sym(s) = &self.kind { Some(s) } else { None }
  }
  fn is_list(&self) -> bool { matches!(self.kind, Kind::List(_)) }
  fn is_kw(&self) -> bool { self.as_sym().is_some_and(|s| s.starts_with(':')) }
  fn is_op(&self) -> bool { self.as_sym().is_some_and(|s| infix(s).is_some()) }
  fn is_row_kw(&self) -> bool { self.as_sym().is_some_and(is_row_kw) }
  /// It has a comment or blank line of its own (before or after it).
  fn own(&self) -> bool { !self.lead.is_empty() || self.trail.is_some() }
  fn clean(&self) -> bool { !self.own() && self.dangle.is_empty() }
  /// A symbol that is no keyword, operator or form's keyword.
  fn plain(&self) -> bool { self.as_sym().is_some_and(plain) }
  /// Its text in pythonic: a name has `_` where sexpr has `-`.
  fn ptext(&self) -> String {
    match &self.kind {
      Kind::Sym(s) => pname(s),
      _ => self.text(),
    }
  }
  fn text(&self) -> String {
    match &self.kind {
      Kind::Sym(s) | Kind::Num(s) => s.clone(),
      Kind::Str(s) => str_text(s),
      Kind::List(_) => String::new(),
    }
  }
}

/// A document: the `#lang` arguments other than `:syntax`, the forms, and the
/// comments after the last form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Doc {
  pub rest: Vec<String>,
  pub items: Vec<Node>,
  pub dangle: Vec<Trivia>,
}

// ---------------------------------------------------------------------------
// names

/// The operators written infix in pythonic, each with how tightly it binds.
fn infix(s: &str) -> Option<u8> {
  Some(match s {
    "->" => 0,
    "??" => 1,
    "or" => 2,
    "and" => 3,
    "=" | "<" | "<=" | ">" | ">=" => 4,
    "+" | "-" => 5,
    "*" | "/" | "%" => 6,
    _ => return None,
  })
}
const MAX_LEVEL: u8 = 6;

/// A form's keyword in pythonic for its sexpr name: a def without its prefix.
const KEYWORDS: [(&str, &str); 13] = [
  ("defun", "fun"),
  ("defthm", "thm"),
  ("deftest", "test"),
  ("defprop", "prop"),
  ("deftype", "type"),
  ("defalias", "alias"),
  ("defconstant", "const"),
  ("definterface", "interface"),
  ("defimpl", "impl"),
  ("mutual", "mutual"),
  ("match", "match"),
  ("if", "if"),
  ("let", "let"),
];
fn py_keyword(sexpr: &str) -> &'static str { KEYWORDS.iter().find(|k| k.0 == sexpr).map_or("", |k| k.1) }
fn sexpr_keyword(py: &str) -> Option<&'static str> { KEYWORDS.iter().find(|k| k.1 == py).map(|k| k.0) }
fn is_row_kw(s: &str) -> bool { sexpr_keyword(s).is_some() }
fn plain(s: &str) -> bool { !s.starts_with(':') && infix(s).is_none() && !is_row_kw(s) && s != "fn" }
/// A binder's name may be a form's keyword: a `:` follows it, no expression.
fn binder_name(s: &str) -> bool { !s.starts_with(':') && infix(s).is_none() && s != "mutual" }
/// Forms never written on one line.
fn tall(s: &str) -> bool { matches!(s, "defun" | "definterface" | "defimpl" | "mutual") }
/// Keywords whose value is a list of names, written in brackets.
fn names_kw(s: &str) -> bool { matches!(s, ":use" | ":do-not" | ":rule-classes") }

/// The characters no symbol contains, in either syntax, so that both read it
/// back; nor does a symbol end in `:`.
pub fn reserved(tok: &str) -> bool { tok.ends_with(':') || tok.bytes().any(|b| matches!(b, b',' | b'[' | b']' | b'{' | b'}' | b'|' | b'#' | b'`')) }
pub const RESERVED_MSG: &str = "a symbol does not contain , [ ] { } | # or `, and does not end in : (they are punctuation in the pythonic syntax)";

fn has_letter(s: &str) -> bool { s.chars().any(char::is_alphabetic) }
/// The characters of the symbol operators: in pythonic they end a name
/// (`a+b` is `a + b`), and a run of them is a token (`<=`, `->`).
fn is_opc(b: u8) -> bool { matches!(b, b'+' | b'-' | b'*' | b'/' | b'%' | b'=' | b'<' | b'>') }
fn is_delim(b: u8) -> bool { b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b'[' | b']' | b',' | b'"' | b'#' | b'|' | b'`') }
/// How long the pythonic token at the start of `s` is (`s` starts with no
/// delimiter): `:=`, `??`, a run of operator characters, or a name, which
/// goes up to an operator. A `-` before a digit starts a number, unless it
/// touches what is before it (`glued`: `x-1` is `x - 1`).
fn word(s: &[u8], glued: bool) -> usize {
  if s.starts_with(b":=") || s.starts_with(b"??") {
    return 2;
  }
  let mut j = 0;
  if is_opc(s[0]) {
    while j < s.len() && is_opc(s[j]) {
      j += 1;
    }
    if !(j == 1 && s[0] == b'-' && !glued && s.get(1).is_some_and(u8::is_ascii_digit)) {
      return j;
    }
  }
  while j < s.len() && !is_delim(s[j]) && !is_opc(s[j]) && !s[j..].starts_with(b":=") && !s[j..].starts_with(b"??") {
    j += 1;
  }
  j
}
/// A pythonic name as sexpr has it: `rev_append` is `rev-append`. A symbol
/// without a letter (`_`, `->`) is the same in both.
fn rname(t: &str) -> String {
  if has_letter(t) { t.replace('_', "-") } else { t.to_string() }
}
/// A name given on the command line (`--only NAME`, `advise FILE NAME`), as
/// canon has it: for a file whose text is pythonic, the name is read as
/// pythonic writes it (`app_nil` is `app-nil`, and backticks hold a sexpr
/// name), so an editor can pass the name as it stands in the file.
pub fn name_arg(text: &str, name: &str) -> String {
  if syntax_of(text) != Syntax::Pythonic {
    return name.to_string();
  }
  match name.strip_prefix('`').and_then(|n| n.strip_suffix('`')) {
    Some(n) => n.to_string(),
    None => rname(name),
  }
}
/// A sexpr symbol as pythonic writes it: `rev-append` is `rev_append`. One
/// that pythonic would read otherwise (it has an operator's character, as
/// `string->list` or `1+` do, or a `_`) is written as it is between
/// backticks.
fn pname(s: &str) -> String {
  let c = if has_letter(s) && !s.contains('_') { s.replace('-', "_") } else { s.to_string() };
  let plain = !c.is_empty() && !c.as_bytes().iter().any(|&b| is_delim(b)) && word(c.as_bytes(), false) == c.len() && rname(&c) == s && matches!(atom_kind(&c), Kind::Sym(_));
  if plain { c } else { format!("`{s}`") }
}

fn is_integer(tok: &str) -> bool {
  let d = tok.strip_prefix('-').unwrap_or(tok);
  !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit())
}
fn atom_kind(tok: &str) -> Kind {
  if is_integer(tok) { Kind::Num(tok.into()) } else { Kind::Sym(tok.into()) }
}
fn str_text(s: &str) -> String {
  let mut out = String::from("\"");
  for c in s.chars() {
    match c {
      '\\' | '"' => {
        out.push('\\');
        out.push(c);
      }
      '\n' => out.push_str("\\n"),
      '\t' => out.push_str("\\t"),
      c => out.push(c),
    }
  }
  out.push('"');
  out
}
fn sp(k: usize) -> String { " ".repeat(k) }
fn width(s: &str) -> usize { s.chars().count() }
fn trim_blanks(mut xs: Vec<Trivia>) -> Vec<Trivia> {
  while xs.last() == Some(&Trivia::Blank) {
    xs.pop();
  }
  xs
}
fn push_blank(xs: &mut Vec<Trivia>) {
  if xs.last() != Some(&Trivia::Blank) {
    xs.push(Trivia::Blank);
  }
}

fn error(text: &str, file: &str, msg: &str, pos: usize) -> CanonError {
  let (line, col) = line_col_of(text, pos);
  let mut e = CanonError::new(if file.is_empty() { "input" } else { file }, "E001", msg);
  e.at = Some(At { file: None, line, col });
  e
}

/// A string literal starting at `i` (its opening quote): its value, and
/// where it ends.
fn read_string(text: &str, i: usize) -> Option<(String, usize)> {
  let b = text.as_bytes();
  let mut j = i + 1;
  let mut out = String::new();
  while j < b.len() && b[j] != b'"' {
    if b[j] == b'\\' && j + 1 < b.len() {
      j += 1;
      match b[j] {
        b'n' => out.push('\n'),
        b't' => out.push('\t'),
        _ => {
          let c = text[j..].chars().next().unwrap();
          out.push(c);
          j += c.len_utf8() - 1;
        }
      }
      j += 1;
    } else {
      let c = text[j..].chars().next().unwrap();
      out.push(c);
      j += c.len_utf8();
    }
  }
  (j < b.len()).then(|| (out, j + 1))
}

// ---------------------------------------------------------------------------
// the #lang line

/// A `#lang` line: its syntax, its other arguments, and where the line ends.
pub struct Lang {
  pub syntax: Syntax,
  pub rest: Vec<String>,
  pub end: usize,
}

/// The `#lang` line that starts at `at`: `#lang provable-lisp`, then keyword
/// and value pairs, of which `:syntax sexpr|pythonic` is the only one so far.
pub fn lang_line(text: &str, at: usize) -> std::result::Result<Lang, String> {
  let end = text[at..].find('\n').map_or(text.len(), |k| at + k);
  let mut words = text[at + 5..end].split_whitespace();
  match words.next() {
    None => return Err(format!("#lang needs a dialect: #lang {DIALECT}")),
    Some(d) if d != DIALECT => {
      let name = text[at + 5..end].trim();
      return Err(format!("unknown dialect {name}: this checker reads #lang {DIALECT}"));
    }
    _ => {}
  }
  let mut syntax = Syntax::Sexpr;
  while let Some(k) = words.next() {
    if k != ":syntax" {
      return Err(format!("unknown #lang argument {k}: #lang {DIALECT} takes :syntax sexpr or :syntax pythonic"));
    }
    syntax = match words.next() {
      None => return Err(":syntax needs a value: sexpr or pythonic".to_string()),
      Some(v) => Syntax::parse(v).ok_or_else(|| format!("unknown syntax {v}: :syntax is sexpr or pythonic"))?,
    };
  }
  Ok(Lang { syntax, rest: vec![], end })
}

/// The syntax a text is written in: its `#lang` line's, sexpr without one
/// (or with one that is wrong, which the sexpr reader reports).
pub fn syntax_of(text: &str) -> Syntax {
  for line in text.lines() {
    let l = line.trim();
    if l.is_empty() || l.starts_with(';') {
      continue;
    }
    if l == "#lang" || l.starts_with("#lang ") || l.starts_with("#lang\t") {
      let at = text.len() - text[line.as_ptr() as usize - text.as_ptr() as usize..].trim_start().len();
      return lang_line(text, at).map_or(Syntax::Sexpr, |l| l.syntax);
    }
    break;
  }
  Syntax::Sexpr
}

fn lang_text(doc: &Doc, syntax: Syntax) -> String {
  let mut s = format!("#lang {DIALECT}");
  if syntax == Syntax::Pythonic {
    s.push_str(" :syntax pythonic");
  }
  for a in &doc.rest {
    s.push(' ');
    s.push_str(a);
  }
  s
}

// ---------------------------------------------------------------------------
// the sexpr reader of documents

struct SexprReader<'a> {
  text: &'a str,
  s: &'a [u8],
  file: &'a str,
  i: usize,
  line: usize,
  pending: Vec<Trivia>,
  /// The line on which the last form read ended.
  done_line: usize,
  any: bool,
}

impl SexprReader<'_> {
  /// Skip blanks and comments. A comment after `last` on its line is its
  /// trail; any other waits for the next form.
  fn ws(&mut self, mut last: Option<&mut Node>) {
    loop {
      let mut nl = 0;
      while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() {
        if self.s[self.i] == b'\n' {
          nl += 1;
          self.line += 1;
        }
        self.i += 1;
      }
      if nl >= 2 && self.any {
        push_blank(&mut self.pending);
      }
      if self.s.get(self.i) != Some(&b';') {
        return;
      }
      let n = self.s[self.i..].iter().take_while(|&&b| b == b';').count();
      let end = self.s[self.i..].iter().position(|&b| b == b'\n').map_or(self.s.len(), |k| self.i + k);
      let c = Comment { n, text: self.text[self.i + n..end].trim_end().to_string() };
      self.i = end;
      match last.as_deref_mut() {
        Some(l) if self.done_line == self.line && l.trail.is_none() => l.trail = Some(c),
        _ => self.pending.push(Trivia::Comment(c)),
      }
    }
  }

  fn one(&mut self) -> Result<Node> {
    let lead = std::mem::take(&mut self.pending);
    let start = self.i;
    let mut n = match self.s[self.i] {
      b'(' => {
        self.i += 1;
        self.any = true;
        let mut items: Vec<Node> = vec![];
        loop {
          self.ws(items.last_mut());
          if self.i >= self.s.len() {
            return Err(error(self.text, self.file, "unclosed (", start));
          }
          if self.s[self.i] == b')' {
            break;
          }
          items.push(self.one()?);
        }
        let mut dangle = vec![];
        // (a comment after the last element, the close on a later line: the list's)
        if let Some(last) = items.last_mut() {
          if last.trail.is_some() && self.done_line != self.line {
            dangle.push(Trivia::Comment(last.trail.take().unwrap()));
          }
        }
        dangle.extend(trim_blanks(std::mem::take(&mut self.pending)));
        self.i += 1;
        let mut n = Node::new(Kind::List(items), start);
        n.dangle = dangle;
        n
      }
      b')' => return Err(error(self.text, self.file, "unexpected )", start)),
      b'"' => {
        let Some((v, j)) = read_string(self.text, self.i) else { return Err(error(self.text, self.file, "unclosed string", start)) };
        self.i = j;
        Node::new(Kind::Str(v), start)
      }
      _ => {
        let mut j = self.i;
        while j < self.s.len() && !matches!(self.s[j], b'(' | b')' | b'"' | b';') && !self.s[j].is_ascii_whitespace() {
          j += 1;
        }
        let tok = &self.text[self.i..j];
        self.i = j;
        if reserved(tok) {
          return Err(error(self.text, self.file, RESERVED_MSG, start));
        }
        Node::new(atom_kind(tok), start)
      }
    };
    n.lead = lead;
    self.done_line = self.line;
    self.any = true;
    Ok(n)
  }
}

/// A sexpr text as a document.
pub fn read_sexpr_doc(text: &str, file: &str) -> Result<Doc> {
  let mut r = SexprReader { text, s: text.as_bytes(), file, i: 0, line: 1, pending: vec![], done_line: 0, any: false };
  let mut doc = Doc { rest: vec![], items: vec![], dangle: vec![] };
  r.ws(None);
  if text[r.i..].starts_with("#lang") {
    let l = lang_line(text, r.i).map_err(|m| error(text, file, &m, r.i))?;
    doc.rest = l.rest;
    r.i = l.end;
    r.any = true;
  }
  loop {
    r.ws(doc.items.last_mut());
    if r.i >= r.s.len() {
      break;
    }
    if text[r.i..].starts_with("#lang") {
      return Err(error(text, file, "#lang declares the file's dialect, on its first line, before any form", r.i));
    }
    doc.items.push(r.one()?);
  }
  doc.dangle = trim_blanks(r.pending);
  Ok(doc)
}

// ---------------------------------------------------------------------------
// the sexpr printer

fn cmt(c: &Comment, leader: char) -> String { format!("{}{}", leader.to_string().repeat(c.n), c.text) }
fn lead_lines(n: &Node, ind: usize, leader: char) -> String {
  let mut s = String::new();
  for t in &n.lead {
    if let Trivia::Comment(c) = t {
      s.push_str(&sp(ind));
      s.push_str(&cmt(c, leader));
    }
    s.push('\n');
  }
  s
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
  None,
  /// An item of a `definterface` or `defimpl`.
  Member,
  /// A constructor of a `deftype`.
  Ctor,
  /// A list of names, the value of `:use` and the like.
  Names,
}

/// How many arguments stay on the head's line when a form is broken; `None`
/// for a list that is no call.
fn header(n: &Node, ctx: Ctx) -> Option<usize> {
  let its = n.items().unwrap();
  let h = its.first().and_then(Node::as_sym)?;
  if ctx == Ctx::Member && plain(h) && its.len() >= 3 && its[1].is_list() {
    return Some(2);
  }
  Some(match h {
    "defun" => 3,
    "defthm" | "deftest" | "defprop" | "defimpl" => 2,
    "deftype" | "definterface" | "match" | "let" | "if" | "fn" => 1,
    "mutual" => 0,
    _ => usize::from(its.get(1).is_some_and(|x| !x.is_list() && !x.is_kw())),
  })
}
fn child_ctx(n: &Node) -> Ctx {
  match n.items().and_then(|i| i.first()).and_then(Node::as_sym) {
    Some("definterface" | "defimpl") => Ctx::Member,
    _ => Ctx::None,
  }
}
fn flat_s(n: &Node) -> Option<String> {
  let Some(its) = n.items() else { return Some(n.text()) };
  if !n.dangle.is_empty() || (its.len() > 1 && its[0].as_sym().is_some_and(tall)) {
    return None;
  }
  let mut parts = vec![];
  for x in its {
    if x.own() {
      return None;
    }
    parts.push(flat_s(x)?);
  }
  Some(format!("({})", parts.join(" ")))
}
fn trail_s(n: &Node) -> String { n.trail.as_ref().map_or(String::new(), |c| format!(" {}", cmt(c, ';'))) }
/// The node at column `col` (its first line starts there).
fn print_s(n: &Node, col: usize, ctx: Ctx) -> String {
  let f = flat_s(n);
  if let Some(f) = &f {
    if col + width(f) <= W {
      return f.clone();
    }
  }
  let Some(its) = n.items() else { return f.unwrap_or_default() };
  let cc = child_ctx(n);
  let mut out = String::from("(");
  let mut k = 0;
  let mut hd = header(n, ctx);
  let ind = col + if hd.is_none() { 1 } else { 2 };
  if !its.is_empty() && its[0].lead.is_empty() {
    // the head, and the header arguments that fit on its line
    match (hd, flat_s(&its[0])) {
      (Some(h), Some(f0)) => {
        out.push_str(&f0);
        k = 1;
        let mut c = col + 1 + width(&f0);
        let mut h = h;
        if its[0].trail.is_some() {
          out.push_str(&trail_s(&its[0]));
          h = 0;
          hd = Some(0);
        }
        while k <= h && k < its.len() && !its[k].own() {
          let fk = flat_s(&its[k]);
          let fits = fk.as_ref().is_some_and(|fk| c + 1 + width(fk) <= W);
          if !fits && its[k].is_list() {
            out.push(' ');
            out.push_str(&print_s(&its[k], c + 1, cc));
            k += 1;
            break;
          }
          let Some(fk) = fk.filter(|_| fits) else { break };
          out.push(' ');
          out.push_str(&fk);
          c += 1 + width(&fk);
          k += 1;
        }
      }
      (None, _) => {
        out.push_str(&print_s(&its[0], col + 1, cc));
        out.push_str(&trail_s(&its[0]));
        k = 1;
      }
      _ => {}
    }
  }
  let _ = hd;
  while k < its.len() {
    let x = &its[k];
    for t in &x.lead {
      out.push('\n');
      if let Trivia::Comment(c) = t {
        out.push_str(&sp(ind));
        out.push_str(&cmt(c, ';'));
      }
    }
    out.push('\n');
    out.push_str(&sp(ind));
    match its.get(k + 1) {
      Some(y) if x.is_kw() && x.trail.is_none() && y.lead.is_empty() => {
        let kw = x.text();
        out.push_str(&format!("{kw} {}{}", print_s(y, ind + width(&kw) + 1, cc), trail_s(y)));
        k += 2;
      }
      _ => {
        out.push_str(&print_s(x, ind, cc));
        out.push_str(&trail_s(x));
        k += 1;
      }
    }
  }
  for t in &n.dangle {
    out.push('\n');
    if let Trivia::Comment(c) = t {
      out.push_str(&sp(ind));
      out.push_str(&cmt(c, ';'));
    }
  }
  if !n.dangle.is_empty() || its.last().is_some_and(|l| l.trail.is_some()) {
    out.push('\n');
    out.push_str(&sp(ind));
  }
  out.push(')');
  out
}

/// The document in sexpr, in the canonical layout.
pub fn show_sexpr(doc: &Doc) -> String {
  let mut out = lang_text(doc, Syntax::Sexpr) + "\n";
  for n in &doc.items {
    out.push_str(&lead_lines(n, 0, ';'));
    out.push_str(&print_s(n, 0, Ctx::None));
    out.push_str(&trail_s(n));
    out.push('\n');
  }
  for t in &doc.dangle {
    if let Trivia::Comment(c) = t {
      out.push_str(&cmt(c, ';'));
    }
    out.push('\n');
  }
  out
}

// ---------------------------------------------------------------------------
// the pythonic printer

/// Where a node is printed: on a line of its own (or ending one), as an
/// element of a bracketed list, or in a slot that something follows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pos {
  Item,
  Elem,
  Tight,
}

/// The table of sugar: the row a list fits, if any.
enum Row {
  /// `KW NAME(PARAMS) [-> TYPE]: BODY`; a member has no keyword.
  Def { kw: &'static str, name: usize, ty: usize, body: usize },
  /// `KW HEAD ..: BODY`
  Blk { heads: &'static [usize], body: usize, ctx: Ctx },
  Const { ty: usize, body: usize },
  Type,
  Match,
  If,
  Let,
  Fn,
}

fn ok_name(n: &Node) -> bool { n.as_sym().is_some() && !n.own() }
fn ok_params(n: &Node) -> bool { n.is_list() && n.clean() }
fn row(n: &Node, ctx: Ctx) -> Option<Row> {
  let it = n.items()?;
  if !n.dangle.is_empty() {
    return None;
  }
  let h = it.first().filter(|h| !h.own())?.as_sym()?;
  let r = match h {
    "defun" => (it.len() >= 5 && ok_name(&it[1]) && ok_params(&it[2])).then_some(Row::Def { kw: "fun ", name: 1, ty: 3, body: 4 }),
    "defthm" | "deftest" | "defprop" => (it.len() >= 4 && ok_name(&it[1]) && ok_params(&it[2])).then_some(Row::Def {
      kw: match h {
        "defthm" => "thm ",
        "deftest" => "test ",
        _ => "prop ",
      },
      name: 1,
      ty: 0,
      body: 3,
    }),
    "deftype" => (it.len() >= 3).then_some(Row::Type),
    "defalias" => (it.len() >= 3).then_some(Row::Blk { heads: &[1], body: 2, ctx: Ctx::None }),
    // (a constant: `const n := v`, with its type `const n: T := v`)
    "defconstant" => (it.len() >= 3 && ok_name(&it[1])).then_some(if it.len() > 3 { Row::Const { ty: 2, body: 3 } } else { Row::Const { ty: 0, body: 2 } }),
    "definterface" => (it.len() >= 3).then_some(Row::Blk { heads: &[1], body: 2, ctx: Ctx::Member }),
    "defimpl" => (it.len() >= 4).then_some(Row::Blk { heads: &[1, 2], body: 3, ctx: Ctx::Member }),
    "mutual" => (it.len() >= 2).then_some(Row::Blk { heads: &[], body: 1, ctx: Ctx::None }),
    "match" => (it.len() >= 3 && it[2..].iter().all(|c| c.items().is_some_and(|i| i.len() >= 2) && c.dangle.is_empty())).then_some(Row::Match),
    "if" => (it.len() == 4).then_some(Row::If),
    "let" => (it.len() >= 3
      && it[1].clean()
      && it[1].items().is_some_and(|bs| !bs.is_empty() && bs.iter().all(|b| b.clean() && b.items().is_some_and(|b| b.len() == 2 && ok_name(&b[0])))))
    .then_some(Row::Let),
    "fn" => (it.len() == 3 && it[1].clean() && it[1].items().is_some_and(|ps| ps.iter().all(|p| p.plain() && !p.own()))).then_some(Row::Fn),
    _ => None,
  };
  if r.is_some() || matches!(h, "defun" | "defthm" | "deftest" | "defprop" | "deftype" | "defalias" | "defconstant" | "definterface" | "defimpl" | "mutual" | "match" | "if" | "let" | "fn") {
    return r;
  }
  (ctx == Ctx::Member && plain(h) && it.len() >= 3 && ok_params(&it[1])).then_some(Row::Def { kw: "", name: 0, ty: 2, body: 3 })
}
fn is_infix(n: &Node) -> bool { n.items().is_some_and(|it| it.len() >= 3 && it[0].is_op() && !it[0].own()) && n.dangle.is_empty() }
fn is_call(n: &Node) -> bool { n.items().is_some_and(|it| it.first().is_some_and(|h| h.as_sym().is_some_and(|s| !is_row_kw(s) && s != "fn") && !h.own())) }
fn is_binder(n: &Node) -> bool { n.items().is_some_and(|it| it.len() == 2 && it[0].as_sym().is_some_and(binder_name) && !it[0].own()) && n.dangle.is_empty() }
fn op_level(n: &Node) -> u8 { infix(n.items().unwrap()[0].as_sym().unwrap()).unwrap() }

/// An element of a bracketed list as it is written: a keyword with its
/// value, a binder `x: T`, or the element.
enum Part<'a> {
  Kw(&'a Node, &'a Node, Ctx),
  Binder(&'a Node),
  One(&'a Node),
}
fn parts(items: &[Node], binders: bool) -> Vec<Part<'_>> {
  let mut out = vec![];
  let mut k = 0;
  while k < items.len() {
    let x = &items[k];
    match items.get(k + 1) {
      Some(y) if x.is_kw() && x.trail.is_none() && y.lead.is_empty() => {
        out.push(Part::Kw(x, y, if names_kw(x.as_sym().unwrap()) && y.is_list() { Ctx::Names } else { Ctx::None }));
        k += 1;
      }
      _ if binders && is_binder(x) => out.push(Part::Binder(x)),
      _ => out.push(Part::One(x)),
    }
    k += 1;
  }
  out
}
/// A form's keyword as a symbol, where an expression follows it: in parentheses.
fn guard(n: &Node, s: String) -> String {
  if n.is_row_kw() && !n.own() { format!("({s})") } else { s }
}
fn fc(n: &Node, pos: Pos, ctx: Ctx) -> Option<String> {
  if n.own() { None } else { flat_p(n, pos, ctx) }
}
/// (a block on its header's line holds no form with a block of its own)
fn inl(n: &Node, pos: Pos, ctx: Ctx) -> Option<String> {
  if pos == Pos::Item && row(n, ctx).is_some() { None } else { fc(n, pos, ctx) }
}
fn flat_parts(items: &[Node], binders: bool) -> Option<String> {
  let mut out = vec![];
  for p in parts(items, binders) {
    out.push(match p {
      Part::Kw(kw, v, ctx) => {
        if kw.own() {
          return None;
        }
        format!("{} {}", kw.ptext(), fc(v, Pos::Elem, ctx)?)
      }
      Part::Binder(b) => {
        if b.own() {
          return None;
        }
        let it = b.items().unwrap();
        format!("{}: {}", it[0].ptext(), fc(&it[1], Pos::Elem, Ctx::None)?)
      }
      Part::One(e) => fc(e, Pos::Elem, Ctx::None)?,
    });
  }
  Some(out.join(", "))
}
fn param_names(n: &Node) -> String { n.items().unwrap().iter().map(Node::text).collect::<Vec<_>>().join(", ") }

/// The node on one line (its own lead and trail are its host's), if it can be.
fn flat_p(n: &Node, pos: Pos, ctx: Ctx) -> Option<String> {
  let par = |s: String| if pos == Pos::Tight { format!("({s})") } else { s };
  let Some(it) = n.items() else {
    let t = n.ptext();
    return Some(if pos == Pos::Tight && (n.is_kw() || n.is_op() || n.as_sym() == Some("mutual")) { format!("({t})") } else { t });
  };
  if !n.dangle.is_empty() {
    return None;
  }
  if ctx == Ctx::Names {
    return Some(format!("[{}]", flat_parts(it, false)?));
  }
  let inner = if pos == Pos::Item { Pos::Item } else { Pos::Tight };
  if let Some(r) = row(n, ctx) {
    return match r {
      // (an `if` or a `match` with a line of its own is written over lines)
      Row::If | Row::Match if pos == Pos::Item => None,
      Row::If => {
        let (c, a, b) = (fc(&it[1], Pos::Tight, Ctx::None)?, guard(&it[2], fc(&it[2], Pos::Tight, Ctx::None)?), fc(&it[3], Pos::Tight, Ctx::None)?);
        Some(par(format!("if {c}: {a} else: {b}")))
      }
      Row::Type => {
        if it.len() != 3 {
          return None;
        }
        Some(par(format!("type {} | {}", fc(&it[1], Pos::Tight, Ctx::None)?, fc(&it[2], Pos::Tight, Ctx::Ctor)?)))
      }
      Row::Match => {
        let mut s = format!("match {}", fc(&it[1], Pos::Tight, Ctx::None)?);
        for c in &it[2..] {
          let ci = c.items().unwrap();
          if c.own() || ci.len() != 2 {
            return None;
          }
          s.push_str(&format!(" | {}: {}", fc(&ci[0], Pos::Tight, Ctx::None)?, fc(&ci[1], Pos::Tight, Ctx::None)?));
        }
        Some(par(s))
      }
      Row::Let => {
        if it.len() != 3 {
          return None;
        }
        let mut bs = vec![];
        for b in it[1].items().unwrap() {
          let b = b.items().unwrap();
          bs.push(format!("{} := {}", b[0].ptext(), fc(&b[1], Pos::Tight, Ctx::None)?));
        }
        Some(par(format!("let {}: {}", bs.join(", "), inl(&it[2], inner, Ctx::None)?)))
      }
      Row::Fn => Some(par(format!("fn({}): {}", param_names(&it[1]), inl(&it[2], inner, Ctx::None)?))),
      Row::Def { kw, name, ty, body } => {
        let mut s = format!("{kw}{}({})", it[name].ptext(), flat_parts(it[name + 1].items().unwrap(), true)?);
        if ty > 0 {
          s.push_str(&format!(" -> {}", fc(&it[ty], Pos::Tight, Ctx::None)?));
        }
        if it.len() == body {
          return Some(par(s));
        }
        if it.len() != body + 1 || kw == "fun " {
          return None;
        }
        Some(par(format!("{s}: {}", inl(&it[body], inner, Ctx::None)?)))
      }
      Row::Const { ty, body } => {
        if it.len() != body + 1 {
          return None;
        }
        let mut s = format!("const {}", it[1].ptext());
        if ty > 0 {
          s.push_str(&format!(": {}", fc(&it[ty], Pos::Tight, Ctx::None)?));
        }
        Some(par(format!("{s} := {}", inl(&it[body], inner, Ctx::None)?)))
      }
      Row::Blk { heads, body, ctx: bctx } => {
        let h = it[0].as_sym().unwrap();
        if it.len() != body + 1 || tall(h) {
          return None;
        }
        let mut s = py_keyword(h).to_string();
        for &k in heads {
          s.push_str(&format!(" {}", fc(&it[k], Pos::Tight, Ctx::None)?));
        }
        Some(par(format!("{s}: {}", inl(&it[body], inner, bctx)?)))
      }
    };
  }
  if is_infix(n) {
    let op = it[0].ptext();
    let mut args = vec![];
    for a in &it[1..] {
      let s = fc(a, Pos::Tight, Ctx::None)?;
      args.push(if is_infix(a) && op_level(a) <= op_level(n) { format!("({s})") } else { s });
    }
    let s = args.join(&format!(" {op} "));
    return Some(if ctx == Ctx::Member && op == "->" { format!("({s})") } else { s });
  }
  if is_call(n) {
    let h = it[0].ptext();
    return Some(format!("{h}({})", flat_parts(&it[1..], ctx == Ctx::Ctor || h == ":instance")?));
  }
  Some(format!("[{}]", flat_parts(it, false)?))
}

/// The node starting at column `col` of a line indented `ind`.
fn print_p(n: &Node, pos: Pos, ind: usize, col: usize, ctx: Ctx) -> String {
  let f = flat_p(n, pos, ctx);
  match f {
    Some(f) if col + width(&f) <= W || !n.is_list() => f,
    None if !n.is_list() => n.ptext(),
    _ => broken_p(n, pos, ind, ctx),
  }
}
fn trail_p(n: &Node) -> String { n.trail.as_ref().map_or(String::new(), |c| format!("  {}", cmt(c, '#'))) }
/// A node in a slot that has no line of its own: in parentheses when it
/// carries a comment.
fn tight(n: &Node, ind: usize, col: usize) -> String {
  if !n.own() {
    return print_p(n, Pos::Tight, ind, col, Ctx::None);
  }
  format!("(\n{}{}{}{}\n{})", lead_lines(n, ind + 2, '#'), sp(ind + 2), print_p(n, Pos::Item, ind + 2, ind + 2, Ctx::None), trail_p(n), sp(ind))
}
/// The width of the last line of `s`.
fn last_width(s: &str) -> usize { width(&s[s.rfind('\n').map_or(0, |k| k + 1)..]) }

fn broken_parts(items: &[Node], binders: bool, ind: usize, dangle: &[Trivia]) -> String {
  let mut out = String::new();
  let ps = parts(items, binders);
  let c = ind + 2;
  let count = ps.len();
  for (k, p) in ps.into_iter().enumerate() {
    let (first, last, s) = match p {
      Part::Kw(kw, v, ctx) => {
        let kt = kw.ptext();
        let vs = if v.own() && !v.lead.is_empty() { tight(v, c, c) } else { print_p(v, Pos::Elem, c, c + width(&kt) + 1, ctx) };
        (kw, v, format!("{kt} {vs}"))
      }
      Part::Binder(b) => {
        let it = b.items().unwrap();
        let nm = it[0].ptext();
        let ts = if it[1].own() { tight(&it[1], c, c) } else { print_p(&it[1], Pos::Elem, c, c + width(&nm) + 2, Ctx::None) };
        (b, b, format!("{nm}: {ts}"))
      }
      Part::One(e) => (e, e, print_p(e, Pos::Elem, c, c, Ctx::None)),
    };
    out.push_str(&lead_lines(first, c, '#'));
    out.push_str(&sp(c));
    out.push_str(&s);
    if k + 1 < count {
      out.push(',');
    }
    out.push_str(&trail_p(last));
    out.push('\n');
  }
  for t in dangle {
    if let Trivia::Comment(d) = t {
      out.push_str(&sp(c));
      out.push_str(&cmt(d, '#'));
    }
    out.push('\n');
  }
  out
}
/// A `let` that is written without its keyword: as the last item of a
/// block, its bindings are lines `x := e` and its body the lines after them.
/// A comment may stand before a binding but the first (that one is the
/// let's) and after each (after the last it is the list's).
fn implicit_let(n: &Node) -> bool {
  let Some(it) = n.items() else { return false };
  n.dangle.is_empty()
    && it.len() >= 3
    && it[0].as_sym() == Some("let")
    && !it[0].own()
    && it[1].lead.is_empty()
    && it[1].dangle.is_empty()
    && it[1].items().is_some_and(|bs| {
      !bs.is_empty()
        && bs.iter().all(|b| b.dangle.is_empty() && b.items().is_some_and(|b| b.len() == 2 && ok_name(&b[0])))
        && bs[0].lead.is_empty()
        && bs[bs.len() - 1].trail.is_none()
    })
}
/// The bindings of such a let, from column `c`: on one line when they fit
/// and hold no comment, else a line each, a comma ending all but the last.
fn let_lines(it: &[Node], c: usize) -> String {
  let bs = it[1].items().unwrap();
  let one = |b: &Node| {
    let b = b.items().unwrap();
    let nm = b[0].ptext();
    format!("{nm} := {}", tight(&b[1], c, c + width(&nm) + 4))
  };
  let line = bs.iter().map(one).collect::<Vec<_>>().join(", ");
  if bs.iter().all(|b| !b.own()) && !line.contains('\n') && c + width(&line) <= W {
    return line + &trail_p(&it[1]);
  }
  let mut out = String::new();
  for (k, b) in bs.iter().enumerate() {
    if k > 0 {
      out.push_str(&format!("\n{}{}", lead_lines(b, c, '#'), sp(c)));
    }
    out.push_str(&one(b));
    if k + 1 < bs.len() {
      out.push(',');
    }
    out.push_str(&trail_p(if k + 1 < bs.len() { b } else { &it[1] }));
  }
  out
}
/// The items of a block, each on its line at column `c`.
fn block(items: &[Node], c: usize, ctx: Ctx) -> String {
  let mut out = String::new();
  let mut k = 0;
  while k < items.len() {
    let x = &items[k];
    out.push('\n');
    out.push_str(&lead_lines(x, c, '#'));
    out.push_str(&sp(c));
    match items.get(k + 1) {
      Some(y) if x.is_kw() && x.trail.is_none() && y.lead.is_empty() => {
        let kt = x.ptext();
        let vctx = if names_kw(x.as_sym().unwrap()) { Ctx::Names } else { Ctx::None };
        out.push_str(&format!("{kt} {}{}", print_p(y, Pos::Elem, c, c + width(&kt) + 1, vctx), trail_p(y)));
        k += 1;
      }
      _ if k + 1 == items.len() && ctx == Ctx::None && implicit_let(x) => {
        let it = x.items().unwrap();
        out.push_str(&let_lines(it, c));
        out.push_str(&block(&it[2..], c, Ctx::None));
        out.push_str(&trail_p(x));
      }
      _ => {
        out.push_str(&print_p(x, Pos::Item, c, c, ctx));
        out.push_str(&trail_p(x));
      }
    }
    k += 1;
  }
  out
}
fn broken_p(n: &Node, pos: Pos, ind: usize, ctx: Ctx) -> String {
  let it = n.items().unwrap();
  let r = if ctx == Ctx::Names { None } else { row(n, ctx) };
  if r.is_some() && pos != Pos::Item {
    return format!("(\n{}{}\n{})", sp(ind + 2), print_p(n, Pos::Item, ind + 2, ind + 2, ctx), sp(ind));
  }
  if let Some(r) = r {
    return match r {
      Row::If => {
        let mut s = format!("if {}:{}", tight(&it[1], ind, ind + 3), block(&it[2..3], ind + 2, Ctx::None));
        // (an `if` in the else place is an elif; a comment before it is before the elif)
        let mut e = &it[3];
        while e.trail.is_none() && matches!(row(e, Ctx::None), Some(Row::If)) {
          let ei = e.items().unwrap();
          s.push_str(&format!("\n{}{}elif {}:{}", lead_lines(e, ind, '#'), sp(ind), tight(&ei[1], ind, ind + 5), block(&ei[2..3], ind + 2, Ctx::None)));
          e = &ei[3];
        }
        format!("{s}\n{}else:{}", sp(ind), block(std::slice::from_ref(e), ind + 2, Ctx::None))
      }
      Row::Type => {
        let mut s = format!("type {}", tight(&it[1], ind, ind + 5));
        for c in &it[2..] {
          s.push_str(&format!("\n{}{}| {}{}", lead_lines(c, ind, '#'), sp(ind), print_p(c, Pos::Item, ind + 2, ind + 2, Ctx::Ctor), trail_p(c)));
        }
        s
      }
      Row::Match => {
        let mut s = format!("match {}", tight(&it[1], ind, ind + 6));
        for c in &it[2..] {
          let ci = c.items().unwrap();
          s.push_str(&format!("\n{}{}| {}:", lead_lines(c, ind, '#'), sp(ind), tight(&ci[0], ind + 2, ind + 2)));
          let f = if ci.len() == 2 { inl(&ci[1], Pos::Item, Ctx::None) } else { None };
          match f {
            Some(f) if last_width(&s) + 1 + width(&f) <= W => {
              s.push(' ');
              s.push_str(&f);
            }
            _ => s.push_str(&block(&ci[1..], ind + 2, Ctx::None)),
          }
          s.push_str(&trail_p(c));
        }
        s
      }
      Row::Let => {
        let bs: Vec<String> = it[1].items().unwrap().iter().map(|b| b.items().unwrap()).map(|b| format!("{} := {}", b[0].ptext(), tight(&b[1], ind + 4, ind + 4))).collect();
        let one = bs.join(", ");
        let head = if !one.contains('\n') && ind + width(&one) + 5 <= W { one } else { bs.join(&format!(",\n{}", sp(ind + 4))) };
        format!("let {head}:{}", block(&it[2..], ind + 2, Ctx::None))
      }
      Row::Fn => format!("fn({}):{}", param_names(&it[1]), block(&it[2..3], ind + 2, Ctx::None)),
      Row::Def { kw, name, ty, body } => {
        let ps = it[name + 1].items().unwrap();
        let mut s = format!("{kw}{}(", it[name].ptext());
        match flat_parts(ps, true) {
          Some(fp) if ind + width(&s) + width(&fp) + 1 <= W => s.push_str(&format!("{fp})")),
          _ => s.push_str(&format!("\n{}{})", broken_parts(ps, true, ind, &[]), sp(ind))),
        }
        if ty > 0 {
          let col = ind + last_width(&s) + 4;
          s.push_str(&format!(" -> {}", tight(&it[ty], ind, col)));
        }
        if it.len() == body { s } else { format!("{s}:{}", block(&it[body..], ind + 2, Ctx::None)) }
      }
      Row::Const { ty, body } => {
        let mut s = format!("const {}", it[1].ptext());
        if ty > 0 {
          let col = ind + width(&s) + 2;
          s.push_str(&format!(": {}", tight(&it[ty], ind, col)));
        }
        format!("{s} :={}", block(&it[body..], ind + 2, Ctx::None))
      }
      Row::Blk { heads, body, ctx: bctx } => {
        let mut s = py_keyword(it[0].as_sym().unwrap()).to_string();
        for &k in heads {
          let col = ind + width(&s) + 1;
          s.push_str(&format!(" {}", guard(&it[k], tight(&it[k], ind, col))));
        }
        format!("{s}:{}", block(&it[body..], ind + 2, bctx))
      }
    };
  }
  // an operator's call too long for its line: on a line of its own it goes
  // on over lines indented more, the operator ending each
  if is_infix(n) && pos == Pos::Item && ctx == Ctx::None && it.iter().all(|a| !a.own()) {
    let op = it[0].ptext();
    let mut s = String::new();
    for (k, a) in it[1..].iter().enumerate() {
      let c = if k == 0 { ind } else { ind + 4 };
      let lower = is_infix(a) && op_level(a) <= op_level(n);
      let p = match flat_p(a, Pos::Tight, Ctx::None).filter(|f| c + width(f) + width(&op) + 3 <= W) {
        Some(f) if lower => format!("({f})"),
        Some(f) => f,
        None if lower => broken_p(a, Pos::Tight, c, Ctx::None),
        None => tight(a, c, c),
      };
      s.push_str(&p);
      if k + 2 < it.len() {
        s.push_str(&format!(" {op}\n{}", sp(ind + 4)));
      }
    }
    return s;
  }
  // (elsewhere it is written as a call)
  if is_call(n) && ctx != Ctx::Names {
    let h = it[0].ptext();
    return format!("{h}(\n{}{})", broken_parts(&it[1..], ctx == Ctx::Ctor || h == ":instance", ind, &n.dangle), sp(ind));
  }
  format!("[\n{}{}]", broken_parts(it, false, ind, &n.dangle), sp(ind))
}

/// The document in pythonic, in the canonical layout.
pub fn show_pythonic(doc: &Doc) -> String {
  let mut out = lang_text(doc, Syntax::Pythonic) + "\n";
  // (the file is a block: a keyword and its value share a line there too,
  // though no form of the language is one)
  let mut k = 0;
  while k < doc.items.len() {
    let n = &doc.items[k];
    out.push_str(&lead_lines(n, 0, '#'));
    match doc.items.get(k + 1) {
      Some(y) if n.is_kw() && n.trail.is_none() && y.lead.is_empty() => {
        let kt = n.ptext();
        let vctx = if names_kw(n.as_sym().unwrap()) { Ctx::Names } else { Ctx::None };
        out.push_str(&format!("{kt} {}{}", print_p(y, Pos::Elem, 0, width(&kt) + 1, vctx), trail_p(y)));
        k += 1;
      }
      _ => {
        out.push_str(&print_p(n, Pos::Item, 0, 0, Ctx::None));
        out.push_str(&trail_p(n));
      }
    }
    out.push('\n');
    k += 1;
  }
  for t in &doc.dangle {
    if let Trivia::Comment(c) = t {
      out.push_str(&cmt(c, '#'));
    }
    out.push('\n');
  }
  out
}

// ---------------------------------------------------------------------------
// the pythonic reader

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum T {
  Atom,
  LP,
  RP,
  LB,
  RB,
  Comma,
  Colon,
  Bar,
}

struct Tok {
  t: T,
  atom: Option<Kind>,
  /// (of a `(`) it touches the name before it: a call's.
  adj: bool,
  pos: usize,
  line: usize,
  col: usize,
  /// The first token of its line.
  first: bool,
  lead: Vec<Trivia>,
  trail: Option<Comment>,
}

impl Tok {
  fn sym(&self) -> Option<&str> {
    match &self.atom {
      Some(Kind::Sym(s)) => Some(s),
      _ => None,
    }
  }
}

/// The tokens of a pythonic text (after its `#lang` line), with the comments
/// each has before and after it, and the comments after the last.
fn lex(text: &str, file: &str) -> Result<(Vec<Tok>, Vec<Trivia>)> {
  let s = text.as_bytes();
  if !text.starts_with("#lang") {
    return Err(error(text, file, "a pythonic file starts with its #lang line", 0));
  }
  let mut i = lang_line(text, 0).map_err(|m| error(text, file, &m, 0))?.end;
  let (mut line, mut line_start, mut line_has_tok) = (1usize, 0usize, true);
  let mut toks: Vec<Tok> = vec![];
  let mut pending: Vec<Trivia> = vec![];
  loop {
    let mut nl = 0;
    while i < s.len() && s[i].is_ascii_whitespace() {
      if s[i] == b'\n' {
        nl += 1;
        line += 1;
        line_start = i + 1;
        line_has_tok = false;
      }
      i += 1;
    }
    if nl >= 2 {
      push_blank(&mut pending);
    }
    if i >= s.len() {
      break;
    }
    let col = text[line_start..i].chars().count();
    let push = |toks: &mut Vec<Tok>, t: T, atom: Option<Kind>, adj: bool, pos: usize, pending: &mut Vec<Trivia>, first: bool, col: usize| {
      toks.push(Tok { t, atom, adj, pos, line, col, first, lead: std::mem::take(pending), trail: None });
    };
    match s[i] {
      b'#' => {
        let n = s[i..].iter().take_while(|&&b| b == b'#').count();
        let end = s[i..].iter().position(|&b| b == b'\n').map_or(s.len(), |k| i + k);
        let c = Comment { n, text: text[i + n..end].trim_end().to_string() };
        i = end;
        match toks.last_mut() {
          Some(t) if line_has_tok && t.line == line => t.trail = Some(c),
          _ => pending.push(Trivia::Comment(c)),
        }
        continue;
      }
      b'(' => {
        let adj = i > 0 && !s[i - 1].is_ascii_whitespace() && !matches!(s[i - 1], b'(' | b'[' | b',' | b'|') && toks.last().is_some_and(|t| t.sym().is_some());
        push(&mut toks, T::LP, None, adj, i, &mut pending, !line_has_tok, col);
        i += 1;
      }
      b')' | b'[' | b']' | b',' | b'|' => {
        let t = match s[i] {
          b')' => T::RP,
          b'[' => T::LB,
          b']' => T::RB,
          b',' => T::Comma,
          _ => T::Bar,
        };
        push(&mut toks, t, None, false, i, &mut pending, !line_has_tok, col);
        i += 1;
      }
      b'`' => {
        // a symbol as sexpr writes it
        let end = s[i + 1..].iter().position(|&b| b == b'`' || b == b'\n').map(|k| i + 1 + k).filter(|&e| s[e] == b'`');
        let Some(end) = end else { return Err(error(text, file, "unclosed `", i)) };
        let name = &text[i + 1..end];
        if name.is_empty() || reserved(name) || name.bytes().any(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b'"' | b';')) {
          return Err(error(text, file, "between ` and ` is one symbol, as sexpr writes it", i));
        }
        push(&mut toks, T::Atom, Some(atom_kind(name)), false, i, &mut pending, !line_has_tok, col);
        i = end + 1;
      }
      b'"' => {
        let Some((v, j)) = read_string(text, i) else { return Err(error(text, file, "unclosed string", i)) };
        push(&mut toks, T::Atom, Some(Kind::Str(v)), false, i, &mut pending, !line_has_tok, col);
        i = j;
      }
      _ => {
        let glued = i > 0 && !s[i - 1].is_ascii_whitespace() && !matches!(s[i - 1], b'(' | b'[' | b',' | b'|' | b':');
        let j = i + word(&s[i..], glued);
        let mut tok = &text[i..j];
        let colon = tok.ends_with(':');
        if colon {
          tok = &tok[..tok.len() - 1];
        }
        let mut first = !line_has_tok;
        if !tok.is_empty() {
          if reserved(tok) {
            return Err(error(text, file, RESERVED_MSG, i));
          }
          let kind = match atom_kind(tok) {
            Kind::Sym(s) => Kind::Sym(rname(&s)),
            k => k,
          };
          push(&mut toks, T::Atom, Some(kind), false, i, &mut pending, first, col);
          first = false;
        }
        if colon {
          push(&mut toks, T::Colon, None, false, j - 1, &mut pending, first, col + tok.chars().count());
        }
        i = j;
      }
    }
    line_has_tok = true;
  }
  Ok((toks, trim_blanks(pending)))
}

struct Parser<'a> {
  text: &'a str,
  file: &'a str,
  toks: Vec<Tok>,
  i: usize,
  /// How many brackets are open since the last block began: inside them a
  /// line break is free; outside, a token that starts a line ends the item.
  free: usize,
  item_start: usize,
  /// The bracket depth (`free`) at which a call's `(` must touch its name, if any.
  strict: Option<usize>,
  /// The indentation of each line (the column of its first token).
  indent: HashMap<usize, usize>,
}

impl Parser<'_> {
  fn err<X>(&self, msg: &str, k: usize) -> Result<X> {
    let pos = self.toks.get(k).or(self.toks.last()).map_or(0, |t| t.pos);
    Err(error(self.text, self.file, msg, pos))
  }
  /// The next token of the item being read, if there is one.
  fn pk(&self) -> Option<usize> {
    let t = self.toks.get(self.i)?;
    let _ = t;
    self.in_item(self.i).then_some(self.i)
  }
  /// Token `k` goes on with the item being read: it is inside brackets, or
  /// on the item's line, or starts a line indented more than the item's.
  fn in_item(&self, k: usize) -> bool {
    let t = &self.toks[k];
    !(self.free == 0 && t.first && k != self.item_start && self.toks.get(self.item_start).map_or(true, |s| t.col <= s.col))
  }
  /// Token `k` starts a line that goes on with the form at token `form` (a
  /// `|`, an `else`): in the form's column, or, when the form does not start
  /// its line (it follows a `:`), indented more than that line.
  fn lined(&self, form: usize, k: usize) -> bool {
    let (f, t) = (&self.toks[form], &self.toks[k]);
    t.first && if f.first { t.col == f.col } else { t.col > self.indent[&f.line] }
  }
  fn kind(&self, k: Option<usize>) -> Option<T> { k.map(|k| self.toks[k].t) }
  fn sym_at(&self, k: usize) -> Option<&str> { self.toks.get(k).and_then(Tok::sym) }
  fn next_adj(&self, k: usize) -> bool { self.toks.get(k + 1).is_some_and(|t| t.adj) }
  /// Token `k` is a name and the next its call's `(`. The `(` need not touch
  /// the name (`f (a)` is `f(a)`), except after an operator or a keyword,
  /// where parentheses group (`a - (b)`, `:k (v)`), and between an impl's heads.
  fn calls(&self, k: usize) -> bool {
    let Some(t) = self.toks.get(k + 1).filter(|t| t.t == T::LP) else { return false };
    if t.adj {
      return true;
    }
    self.in_item(k + 1) && self.strict != Some(self.free) && self.sym_at(k).is_some_and(|s| !s.starts_with(':') && infix(s).is_none() && !is_row_kw(s))
  }
  fn is_kw(&self, k: usize) -> bool { self.sym_at(k).is_some_and(|s| s.starts_with(':')) && !self.next_adj(k) }
  fn is_op(&self, k: usize, level: u8) -> bool { self.sym_at(k).is_some_and(|s| infix(s) == Some(level)) && !self.next_adj(k) }
  fn starts_expr(&self, k: usize) -> bool {
    match self.toks[k].t {
      T::LP | T::LB => true,
      T::Atom => !(self.sym_at(k).is_some_and(|s| infix(s).is_some()) && !self.next_adj(k)),
      _ => false,
    }
  }
  fn atom(&self, k: usize) -> Node {
    let t = &self.toks[k];
    let mut n = Node::new(t.atom.clone().unwrap(), t.pos);
    (n.first, n.last) = (k, k);
    n
  }
  /// A symbol the syntax supplies (a row's head), at token `k`.
  fn synth(&self, name: &str, k: usize) -> Node {
    let mut n = Node::new(Kind::Sym(name.into()), self.toks[k].pos);
    (n.first, n.last) = (k, k);
    n
  }
  /// The list of `items` that began at token `first` and ends at the last token read.
  fn list(&self, items: Vec<Node>, first: usize) -> Node {
    let mut n = Node::new(Kind::List(items), self.toks[first].pos);
    (n.first, n.last) = (first, self.i - 1);
    n
  }
  fn expect(&mut self, t: T, what: &str) -> Result<usize> {
    match self.pk() {
      Some(k) if self.toks[k].t == t => {
        self.i += 1;
        Ok(k)
      }
      _ => self.err(&format!("expected {what}"), self.i),
    }
  }
  fn expect_sym(&mut self, s: &str) -> Result<usize> {
    match self.pk() {
      Some(k) if self.sym_at(k) == Some(s) => {
        self.i += 1;
        Ok(k)
      }
      _ => self.err(&format!("expected {s}"), self.i),
    }
  }

  /// The elements up to the closing bracket `close` (the opening one is
  /// token `open`): the elements, and the closing token.
  fn elems(&mut self, close: T, open: usize) -> Result<(Vec<Node>, usize)> {
    self.free += 1;
    let mut out = vec![];
    loop {
      let Some(k) = self.pk() else { return self.err(if close == T::RP { "unclosed (" } else { "unclosed [" }, open) };
      if self.toks[k].t == close {
        break;
      }
      if self.toks[k].t == T::Atom && self.is_kw(k) {
        // a keyword, and its value if one follows
        self.i += 1;
        out.push(self.atom(k));
        match self.pk() {
          Some(j) if self.toks[j].t == T::Comma => {
            self.i += 1;
            self.comma_trail(j);
            continue;
          }
          Some(j) if self.toks[j].t == close => continue,
          None => continue,
          _ => {}
        }
        out.push(self.expr()?);
      } else if self.sym_at(k).is_some_and(binder_name) && self.toks.get(k + 1).is_some_and(|t| t.t == T::Colon) {
        self.i += 2;
        let ty = self.expr()?;
        out.push(self.list(vec![self.atom(k), ty], k));
      } else {
        out.push(self.expr()?);
      }
      match self.pk() {
        Some(j) if self.toks[j].t == T::Comma => {
          self.i += 1;
          self.comma_trail(j);
        }
        Some(j) if self.toks[j].t == close => {}
        _ => return self.err(if close == T::RP { "expected , or )" } else { "expected , or ]" }, self.i),
      }
    }
    let c = self.i;
    self.i += 1;
    self.free -= 1;
    Ok((out, c))
  }
  /// A comment after a comma is the element's before it.
  fn comma_trail(&mut self, j: usize) {
    if self.toks[j].trail.is_some() && self.toks[j - 1].trail.is_none() {
      self.toks[j - 1].trail = self.toks[j].trail.take();
    }
  }
  /// The bracketed list of `items` (with its head, for a call), from token
  /// `first` to its closing token `close`.
  fn bracketed(&self, items: Vec<Node>, first: usize, close: usize) -> Node {
    let mut n = self.list(items, first);
    n.close = Some(close);
    n
  }

  /// The items after a `:` (the token before this one): one on its line, or
  /// a block of lines indented more than the line of `form`.
  fn block_of(&mut self, form: usize, ctx: Ctx) -> Result<Vec<Node>> {
    let colon = self.i - 1;
    let Some(t) = self.toks.get(self.i) else { return self.err("expected a block after :", colon) };
    if t.line == self.toks[colon].line {
      return Ok(vec![self.item(ctx, false)?]);
    }
    let base = self.indent[&self.toks[form].line];
    if !t.first || t.col <= base {
      return self.err("expected a block after :, indented more than the line its form starts on", colon);
    }
    let col = t.col;
    let saved = std::mem::replace(&mut self.free, 0);
    let saved_item = self.item_start;
    let out = self.block_items(col, ctx);
    self.free = saved;
    self.item_start = saved_item;
    out
  }
  /// The lines of a block in column `col`, from the next token on. A line
  /// `x := e` starts a let: its bindings (more after a comma, on the line
  /// or on the next), and as its body the rest of the block.
  fn block_items(&mut self, col: usize, ctx: Ctx) -> Result<Vec<Node>> {
    let mut out = vec![];
    while let Some(t) = self.toks.get(self.i) {
      if !(t.first && t.col == col) || matches!(t.t, T::RP | T::RB) {
        break;
      }
      let k = self.i;
      if !(ctx == Ctx::None && self.sym_at(k).is_some() && self.sym_at(k + 1) == Some(":=") && self.toks[k + 1].line == t.line) {
        out.extend(self.item_line(ctx)?);
        continue;
      }
      let mut bs = vec![];
      loop {
        if self.toks.get(self.i).is_some_and(|t| t.first) {
          self.item_start = self.i;
        }
        let n = self.i;
        if !self.toks.get(n).is_some_and(|t| t.t == T::Atom && (!t.first || t.col == col)) {
          return self.err("expected a name and := after the comma (a let's next binding)", n);
        }
        self.i += 1;
        self.expect_sym(":=")?;
        let v = self.expr()?;
        bs.push(self.list(vec![self.atom(n), v], n));
        let Some(j) = self.pk().filter(|&j| self.toks[j].t == T::Comma) else { break };
        self.i += 1;
        self.comma_trail(j);
      }
      let bindings = self.list(bs, k);
      let body = self.block_items(col, Ctx::None)?;
      if body.is_empty() {
        return self.err("expected the let's body: an expression on a line after its bindings, in their column", self.i);
      }
      let mut items = vec![self.synth("let", k), bindings];
      items.extend(body);
      out.push(self.list(items, k));
      break;
    }
    Ok(out)
  }
  /// A line of a block: an item, or a keyword and its value.
  fn item_line(&mut self, ctx: Ctx) -> Result<Vec<Node>> {
    let k = self.i;
    self.item_start = k;
    if self.is_kw(k) && self.toks.get(k + 1).is_some_and(|n| n.line == self.toks[k].line) && self.starts_expr(k + 1) {
      self.i += 1;
      let v = self.expr()?;
      return Ok(vec![self.atom(k), v]);
    }
    Ok(vec![self.item(ctx, true)?])
  }
  fn item(&mut self, ctx: Ctx, line_start: bool) -> Result<Node> {
    if line_start {
      self.item_start = self.i;
    }
    // a member of an interface or impl: NAME(PARAMS) -> TYPE [: BODY]
    if let Some(k) = self.pk().filter(|&k| ctx == Ctx::Member && self.sym_at(k).is_some_and(plain) && self.calls(k)) {
      let save = self.i;
      self.i += 2;
      let (ps, c) = self.elems(T::RP, k + 1)?;
      if self.pk().is_some_and(|j| self.sym_at(j) == Some("->")) {
        let params = self.bracketed(ps, k + 1, c);
        self.i += 1;
        let ty = self.expr()?;
        let mut items = vec![self.atom(k), params, ty];
        if self.kind(self.pk()) == Some(T::Colon) {
          self.i += 1;
          items.extend(self.block_of(k, Ctx::None)?);
        }
        return Ok(self.list(items, k));
      }
      self.i = save;
    }
    self.expr()
  }
  fn expr(&mut self) -> Result<Node> { self.level(0) }
  fn level(&mut self, l: u8) -> Result<Node> {
    if l > MAX_LEVEL {
      return self.operand();
    }
    let first = self.level(l + 1)?;
    let Some(k) = self.pk().filter(|&k| self.is_op(k, l)) else { return Ok(first) };
    let start = first.first;
    let mut args = vec![self.atom(k), first];
    while let Some(j) = self.pk().filter(|&j| self.is_op(j, l)) {
      if self.sym_at(j) != self.sym_at(k) {
        return self.err(&format!("{} and {} together need parentheses", self.sym_at(k).unwrap(), self.sym_at(j).unwrap()), j);
      }
      self.i += 1;
      args.push(self.level(l + 1)?);
    }
    Ok(self.list(args, start))
  }
  /// The next token is an alternative of the form at token `form`: a `|` on
  /// the line, or starting a line in the form's column.
  fn alt(&self, form: usize) -> bool { self.toks.get(self.i).is_some_and(|t| t.t == T::Bar && (t.line == self.toks[self.i - 1].line || self.lined(form, self.i))) }
  fn operand(&mut self) -> Result<Node> {
    let Some(k) = self.pk() else { return self.err("expected an expression", self.i) };
    match self.toks[k].t {
      T::LP => {
        // parentheses that group: not in the tree; a comment just inside
        // them is the expression's
        self.i += 1;
        self.free += 1;
        let mut e = self.expr()?;
        let c = self.expect(T::RP, ")")?;
        self.free -= 1;
        let l = std::mem::take(&mut self.toks[k + 1].lead);
        self.toks[k].lead.extend(l);
        if self.toks[c].trail.is_none() {
          self.toks[c].trail = self.toks[c - 1].trail.take();
        }
        (e.first, e.last) = (k, c);
        Ok(e)
      }
      T::LB => {
        self.i += 1;
        let (xs, c) = self.elems(T::RB, k)?;
        Ok(self.bracketed(xs, k, c))
      }
      T::Atom => {
        let nx = (k + 1 < self.toks.len() && self.in_item(k + 1)).then_some(k + 1);
        if let Some(s) = self.sym_at(k).filter(|s| is_row_kw(s)) {
          let starts = match nx {
            None => false,
            Some(n) if s == "mutual" => self.toks[n].t == T::Colon,
            Some(n) => self.starts_expr(n),
          };
          if starts {
            return self.row_p(k);
          }
        }
        self.i += 1;
        if nx.is_some() && self.calls(k) {
          self.i += 1;
          let (xs, c) = self.elems(T::RP, k + 1)?;
          if self.sym_at(k) == Some("fn") && self.kind(self.pk()) == Some(T::Colon) {
            let params = self.bracketed(xs, k + 1, c);
            self.i += 1;
            let mut items = vec![self.atom(k), params];
            items.extend(self.block_of(k, Ctx::None)?);
            return Ok(self.list(items, k));
          }
          let mut items = vec![self.atom(k)];
          items.extend(xs);
          return Ok(self.bracketed(items, k, c));
        }
        Ok(self.atom(k))
      }
      _ => self.err("expected an expression", k),
    }
  }
  /// NAME(PARAMS), and `-> TYPE` with `arrow`.
  fn header(&mut self, arrow: bool) -> Result<Vec<Node>> {
    let name = self.expect(T::Atom, "a name")?;
    if self.kind(self.pk()) != Some(T::LP) {
      return self.err("expected ( after the name", self.i);
    }
    self.i += 1;
    let (ps, c) = self.elems(T::RP, name + 1)?;
    let mut out = vec![self.atom(name), self.bracketed(ps, name + 1, c)];
    if arrow {
      self.expect_sym("->")?;
      out.push(self.expr()?);
    }
    Ok(out)
  }
  /// An `if` after its keyword (`if` or `elif`, token `t`); `anchor` is the `if` its `elif`s and `else` line up with.
  fn if_p(&mut self, t: usize, anchor: usize) -> Result<Node> {
    let mut items = vec![self.synth("if", t), self.expr()?];
    self.expect(T::Colon, ":")?;
    items.extend(self.block_of(t, Ctx::None)?);
    let e = self.i;
    let word = self.sym_at(e).filter(|w| matches!(*w, "else" | "elif")).filter(|_| {
      let x = &self.toks[e];
      x.line == self.toks[e - 1].line || self.lined(anchor, e)
    });
    let Some(elif) = word.map(|w| w == "elif") else { return self.err("expected else: or elif (an if has both its parts)", e) };
    self.i += 1;
    if elif {
      items.push(self.if_p(e, anchor)?);
    } else {
      if !self.toks.get(self.i).is_some_and(|x| x.t == T::Colon) {
        return self.err("expected : after else", self.i);
      }
      self.i += 1;
      items.extend(self.block_of(e, Ctx::None)?);
    }
    Ok(self.list(items, t))
  }
  /// The form whose keyword is token `k`.
  fn row_p(&mut self, k: usize) -> Result<Node> {
    self.i += 1;
    let name = sexpr_keyword(self.sym_at(k).unwrap()).unwrap();
    let mut items = vec![self.synth(name, k)];
    match name {
      "defun" | "defthm" | "deftest" | "defprop" => {
        items.extend(self.header(name == "defun")?);
        self.expect(T::Colon, ":")?;
        items.extend(self.block_of(k, Ctx::None)?);
      }
      "deftype" => {
        items.push(self.expr()?);
        while self.alt(k) {
          self.i += 1;
          items.push(self.expr()?);
        }
        if items.len() < 3 {
          return self.err("expected | and a constructor", self.i);
        }
      }
      "defalias" | "definterface" => {
        items.push(self.expr()?);
        self.expect(T::Colon, ":")?;
        items.extend(self.block_of(k, if name == "definterface" { Ctx::Member } else { Ctx::None })?);
      }
      "defconstant" => {
        let n = self.expect(T::Atom, "a name")?;
        items.push(self.atom(n));
        if self.kind(self.pk()) == Some(T::Colon) {
          self.i += 1;
          items.push(self.expr()?);
        }
        self.expect_sym(":=")?;
        items.extend(self.block_of(k, Ctx::None)?);
      }
      "defimpl" => {
        // (its two heads stand side by side: there a `(` is a call's only when it touches the name)
        let saved = self.strict.replace(self.free);
        items.push(self.expr()?);
        items.push(self.expr()?);
        self.strict = saved;
        self.expect(T::Colon, ":")?;
        items.extend(self.block_of(k, Ctx::Member)?);
      }
      "mutual" => {
        self.expect(T::Colon, ":")?;
        items.extend(self.block_of(k, Ctx::None)?);
      }
      "if" => return self.if_p(k, k),
      "match" => {
        items.push(self.expr()?);
        while self.alt(k) {
          let bar = self.i;
          self.i += 1;
          let mut c = vec![self.expr()?];
          self.expect(T::Colon, ":")?;
          c.extend(self.block_of(bar, Ctx::None)?);
          items.push(self.list(c, bar));
        }
        if items.len() < 3 {
          return self.err("expected | and a case", self.i);
        }
      }
      _ => {
        // let
        let mut bs = vec![];
        let start = self.i;
        loop {
          let n = self.expect(T::Atom, "a name")?;
          self.expect_sym(":=")?;
          let v = self.expr()?;
          bs.push(self.list(vec![self.atom(n), v], n));
          if self.kind(self.pk()) == Some(T::Comma) {
            self.i += 1;
            continue;
          }
          break;
        }
        items.push(self.list(bs, start));
        self.expect(T::Colon, ":")?;
        items.extend(self.block_of(k, Ctx::None)?);
      }
    }
    Ok(self.list(items, k))
  }
}

/// Give each comment to its node (the tokens hold them until now): one after
/// a token is the outermost node's that ends there, one before a token the
/// outermost node's that starts there; a comment that is neither is before
/// the next node.
fn attach(items: &mut [Node], toks: &mut [Tok], dangle: &mut Vec<Trivia>) {
  fn trails(n: &mut Node, toks: &mut [Tok]) {
    if n.trail.is_none() {
      n.trail = toks[n.last].trail.take();
    }
    if let Kind::List(items) = &mut n.kind {
      for x in items.iter_mut() {
        trails(x, toks);
      }
      // (after the last element, the close on a later line: the list's)
      if let (Some(c), Some(last)) = (n.close, items.last_mut()) {
        if last.trail.is_some() && toks[c].line > toks[last.last].line {
          n.dangle.push(Trivia::Comment(last.trail.take().unwrap()));
        }
      }
    }
  }
  fn leads(n: &mut Node, toks: &mut [Tok], left: &mut Vec<(usize, Vec<Trivia>)>) {
    while left.first().is_some_and(|l| l.0 < n.first) {
      n.lead.extend(left.remove(0).1);
    }
    n.lead.append(&mut toks[n.first].lead);
    if let Kind::List(items) = &mut n.kind {
      let mut order: Vec<usize> = (0..items.len()).collect();
      order.sort_by_key(|&k| items[k].first);
      for k in order {
        leads(&mut items[k], toks, left);
      }
    }
    if let Some(c) = n.close {
      while left.first().is_some_and(|l| l.0 < c) {
        n.dangle.extend(left.remove(0).1);
      }
      n.dangle.append(&mut toks[c].lead);
      n.dangle = trim_blanks(std::mem::take(&mut n.dangle));
    }
  }
  for n in items.iter_mut() {
    trails(n, toks);
  }
  // a comment after a token that ends no node goes before the next token
  for k in 0..toks.len() {
    if let Some(c) = toks[k].trail.take() {
      match toks.get_mut(k + 1) {
        Some(t) => t.lead.insert(0, Trivia::Comment(c)),
        None => dangle.insert(0, Trivia::Comment(c)),
      }
    }
  }
  // the tokens that start a node or close a list hold their comments for it;
  // the others' are before the next node
  let mut starts = vec![false; toks.len()];
  fn mark(n: &Node, starts: &mut [bool]) {
    starts[n.first] = true;
    if let Some(c) = n.close {
      starts[c] = true;
    }
    if let Kind::List(items) = &n.kind {
      items.iter().for_each(|x| mark(x, starts));
    }
  }
  items.iter().for_each(|n| mark(n, &mut starts));
  let mut left: Vec<(usize, Vec<Trivia>)> = vec![];
  for (k, t) in toks.iter_mut().enumerate() {
    if !starts[k] {
      let l: Vec<Trivia> = std::mem::take(&mut t.lead).into_iter().filter(|t| *t != Trivia::Blank).collect();
      if !l.is_empty() {
        left.push((k, l));
      }
    }
  }
  for n in items.iter_mut() {
    leads(n, toks, &mut left);
  }
  for (_, l) in left.into_iter().rev() {
    for t in l.into_iter().rev() {
      dangle.insert(0, t);
    }
  }
}

fn parse_pythonic(text: &str, file: &str, trivia: bool) -> Result<Doc> {
  let (toks, mut dangle) = lex(text, file)?;
  let mut indent = HashMap::new();
  for t in &toks {
    if t.first {
      indent.insert(t.line, t.col);
    }
  }
  let mut p = Parser { text, file, toks, i: 0, free: 0, item_start: usize::MAX, strict: None, indent };
  let mut items = vec![];
  while p.i < p.toks.len() {
    let t = &p.toks[p.i];
    if !t.first || t.col != 0 {
      return p.err(if t.first { "a form starts in the first column (or this line belongs to a block: check the indentation and the : before it)" } else { "expected the end of the line" }, p.i);
    }
    p.free = 0;
    items.extend(p.item_line(Ctx::None)?);
  }
  if trivia {
    attach(&mut items, &mut p.toks, &mut dangle);
  }
  Ok(Doc { rest: vec![], items, dangle: if trivia { trim_blanks(dangle) } else { vec![] } })
}

/// Where the top-level form of a pythonic text that holds offset `pos`
/// starts: the text before it is whole forms (the editor checks those when
/// the form at `pos` does not read).
pub fn form_start(text: &str, pos: usize) -> Option<usize> {
  let (toks, _) = lex(text, "").ok()?;
  let (mut depth, mut start) = (0usize, None);
  for t in toks.iter().take_while(|t| t.pos <= pos) {
    if depth == 0 && t.first && t.col == 0 && t.t != T::Bar && !matches!(t.sym(), Some("elif" | "else")) {
      start = Some(t.pos);
    }
    match t.t {
      T::LP | T::LB => depth += 1,
      T::RP | T::RB => depth = depth.saturating_sub(1),
      _ => {}
    }
  }
  start
}

/// A pythonic text as a document.
pub fn read_pythonic_doc(text: &str, file: &str) -> Result<Doc> { parse_pythonic(text, file, true) }

/// The forms of a pythonic text, for the checker: what [`crate::syntax::read`]
/// gives for the sexpr text it converts to. With `spans`, where each starts.
pub fn read_pythonic(text: &str, file: &str, mut spans: Option<&mut Spans>) -> Result<Vec<Sexp>> {
  fn form(n: &Node, spans: &mut Option<&mut Spans>) -> Sexp {
    match &n.kind {
      Kind::Sym(s) => Sexp::sym(s),
      Kind::Num(s) => Sexp::Num(s.parse().unwrap()),
      Kind::Str(s) => Sexp::str(s),
      Kind::List(items) => {
        let l = Sexp::list(items.iter().map(|x| form(x, spans)).collect());
        if let (Some(sp), Sexp::List(xs)) = (spans.as_deref_mut(), &l) {
          for (x, node) in xs.iter().zip(items) {
            sp.note(x, node.pos);
          }
        }
        l
      }
    }
  }
  let doc = parse_pythonic(text, file, false)?;
  let out: Vec<Sexp> = doc.items.iter().map(|n| form(n, &mut spans)).collect();
  if let Some(sp) = spans {
    for (x, node) in out.iter().zip(&doc.items) {
      sp.note(x, node.pos);
    }
  }
  Ok(out)
}

// ---------------------------------------------------------------------------
// conversion

/// The document of a text, in whichever syntax its `#lang` line says.
pub fn read_doc(text: &str, file: &str) -> Result<Doc> {
  match syntax_of(text) {
    Syntax::Pythonic => read_pythonic_doc(text, file),
    Syntax::Sexpr => read_sexpr_doc(text, file),
  }
}
pub fn show(doc: &Doc, syntax: Syntax) -> String {
  match syntax {
    Syntax::Pythonic => show_pythonic(doc),
    Syntax::Sexpr => show_sexpr(doc),
  }
}
/// `text` in the syntax `to`, in the canonical layout: to its own syntax,
/// that is formatting.
pub fn convert(text: &str, file: &str, to: Syntax) -> Result<String> { Ok(show(&read_doc(text, file)?, to)) }

#[cfg(test)]
mod tests {
  use super::*;

  fn both(sexpr: &str, pythonic: &str) {
    let s = format!("#lang provable-lisp\n{sexpr}\n");
    let p = format!("#lang provable-lisp :syntax pythonic\n{pythonic}\n");
    assert_eq!(convert(&s, "t", Syntax::Pythonic).unwrap(), p, "to pythonic");
    assert_eq!(convert(&p, "t", Syntax::Sexpr).unwrap(), s, "to sexpr");
    assert_eq!(convert(&p, "t", Syntax::Pythonic).unwrap(), p, "pythonic is a fixed point");
    assert_eq!(convert(&s, "t", Syntax::Sexpr).unwrap(), s, "sexpr is a fixed point");
  }

  #[test]
  fn plain_layer() {
    both("(f a b)", "f(a, b)");
    both("((f x) y)", "[f(x), y]");
    both("()", "[]");
    both("(+ a b c)", "a + b + c");
    both("(- (- a b) c)", "(a - b) - c");
    both("(= (+ a 1) (* 2 b))", "a + 1 = 2 * b");
    both("(- x)", "-(x)");
    both("(f -1 (- a -1) (- a 1))", "f(-1, a - -1, a - 1)");
    both("(f + :k v :flag)", "f(+, :k v, :flag)");
    both("(if a b)", "[if, a, b]");
    both("(g if fun)", "g(if, fun)");
  }

  #[test]
  fn rows() {
    both("(defthm app-nil ((xs (List A))) (= (app xs nil) xs))", "thm app_nil(xs: List(A)): app(xs, nil) = xs");
    both("(defun f ((x Nat)) Nat\n  (if (= x 0) 1 (if (< x 5) 2 3)))", "fun f(x: Nat) -> Nat:\n  if x = 0:\n    1\n  elif x < 5:\n    2\n  else:\n    3");
    both("(deftype Point (point (x Nat) (y Nat)))", "type Point | point(x: Nat, y: Nat)");
    both("(deftype Color red green)", "type Color\n| red\n| green");
    both("(defconstant primes (List Nat) (list 2 3))", "const primes: List(Nat) := list(2, 3)");
    both("(f (if c a b) (fn (x) (+ x 1)))", "f(if c: a else: b, fn(x): x + 1)");
  }

  #[test]
  fn a_space_before_a_call() {
    let s = |p: &str| convert(&format!("#lang provable-lisp :syntax pythonic\n{p}\n"), "t", Syntax::Sexpr).unwrap();
    assert_eq!(s("f (a, g (b))"), "#lang provable-lisp\n(f a (g b))\n");
    assert_eq!(s("fun f (x: Nat) -> Nat:\n  h (fn (y): x + y)"), "#lang provable-lisp\n(defun f ((x Nat)) Nat\n  (h (fn (y) (+ x y))))\n");
    assert_eq!(s("const n : Nat := 3"), "#lang provable-lisp\n(defconstant n Nat 3)\n");
    // (not after an operator or a keyword, and not on the next line of a block)
    assert_eq!(s("f(a - (b), :k (c))"), "#lang provable-lisp\n(f (- a b) :k c)\n");
    assert_eq!(s("thm t(x: Nat):\n  :hints [h]\n  (x = x)"), "#lang provable-lisp\n(defthm t ((x Nat)) :hints (h) (= x x))\n");
  }

  #[test]
  fn a_let_without_its_keyword() {
    // (the last item of a block: its bindings are lines, its body the rest)
    both("(defun f ((n Nat)) Nat\n  (let ((m (/ n 10))) (+ m 2)))", "fun f(n: Nat) -> Nat:\n  m := n / 10\n  m + 2");
    // (one let's bindings go on after a comma; a line without one starts a let inside it)
    both("(defun f ((n Nat)) Nat\n  (let ((a 1) (b 2)) (let ((c 3)) (g a b c))))", "fun f(n: Nat) -> Nat:\n  a := 1, b := 2\n  c := 3\n  g(a, b, c)");
    let p = |t: &str| convert(&format!("#lang provable-lisp :syntax pythonic\n{t}\n"), "", Syntax::Sexpr).unwrap();
    assert_eq!(p("fun f(n: Nat) -> Nat:\n  a := 1,\n  b := 2\n  g(a, b)"), p("fun f(n: Nat) -> Nat:\n  let a := 1, b := 2: g(a, b)"));
    // (in a case and in a branch; with comments)
    both(
      "(defun f ((n Nat)) Nat\n  (match n\n    (zero 0)\n    ((succ k)\n     ; why\n     (let\n       ((a k) ; first\n        ; then\n        (b 2)) ; second\n       (if (< a b) (let ((c 1)) c) 0)))))",
      "fun f(n: Nat) -> Nat:\n  match n\n  | zero: 0\n  | succ(k):\n    # why\n    a := k,  # first\n    # then\n    b := 2  # second\n    if a < b:\n      c := 1\n      c\n    else:\n      0",
    );
    // (where it has no block of its own it keeps its keyword)
    both("(f (let ((x 1)) x))", "f(let x := 1: x)");
    both("(defthm t ((n Nat)) (let ((x 1)) (= x n)) :hints (:induct n))", "thm t(n: Nat):\n  let x := 1: x = n\n  :hints :induct(n)");
    assert!(convert("#lang provable-lisp :syntax pythonic\nfun f() -> Nat:\n  x := 1\n", "", Syntax::Sexpr).is_err());
  }
  #[test]
  fn names() {
    both("(rev-append xs)", "rev_append(xs)");
    both("(f _ a_b string->list 1+ *x* <=> :do-not what??)", "f(_, `a_b`, `string->list`, `1+`, `*x*`, <=>, :do_not `what??`)");
    let s = |p: &str| convert(&format!("#lang provable-lisp :syntax pythonic\n{p}\n"), "t", Syntax::Sexpr).unwrap();
    // (an operator ends a name)
    assert_eq!(s("f(a+b, x-1, rev(xs)=xs, a<=b)"), "#lang provable-lisp\n(f (+ a b) (- x 1) (= (rev xs) xs) (<= a b))\n");
    assert_eq!(s("f(`rev-append`, `x`)"), "#lang provable-lisp\n(f rev-append x)\n");
  }

  #[test]
  fn lines_that_go_on() {
    both(
      "(defthm t ((xs L))\n  (and\n    (first-condition-holds xs)\n    (second-condition-holds ys)\n    (third-condition-holds zs)))",
      "thm t(xs: L):\n  first_condition_holds(xs) and\n      second_condition_holds(ys) and\n      third_condition_holds(zs)",
    );
    let s = |p: &str| convert(&format!("#lang provable-lisp :syntax pythonic\n{p}\n"), "t", Syntax::Sexpr).unwrap();
    assert_eq!(s("thm t(x: Nat): a and b\n    and c\ng()"), "#lang provable-lisp\n(defthm t ((x Nat)) (and a b c))\n(g)\n");
    // (a form after a colon: its cases, and its else, are indented more than the line)
    assert_eq!(s("fun f(x: T) -> Nat: match x\n  | a: 1\n  | b: match y\n    | c: 2\n    | d: 3"), "#lang provable-lisp\n(defun f ((x T)) Nat\n  (match x (a 1) (b (match y (c 2) (d 3)))))\n");
    assert_eq!(s("fun f(x: Nat) -> Nat: if x = 0:\n    1\n  else:\n    2"), "#lang provable-lisp\n(defun f ((x Nat)) Nat\n  (if (= x 0) 1 2))\n");
  }

  #[test]
  fn comments_stay() {
    both("; before\n(defun f () Nat\n  ; inside\n  1) ; after\n\n(g) ;; last", "# before\nfun f() -> Nat:\n  # inside\n  1  # after\n\ng()  ## last");
    both("(defun ; on the keyword\n  f\n  ()\n  Nat\n  1)", "[\n  defun,  # on the keyword\n  f,\n  [],\n  Nat,\n  1\n]");
  }

  #[test]
  fn forms_and_positions() {
    let p = "#lang provable-lisp :syntax pythonic\nfun f(x: Nat) -> Nat:  # a note\n  x + 1\n";
    let forms = read_pythonic(p, "t", None).unwrap();
    assert_eq!(crate::syntax::show(&forms[0]), "(defun f ((x Nat)) Nat (+ x 1))");
    let (forms, sp) = crate::syntax::read_spans(p, "t").unwrap();
    let body = &forms[0].as_list().unwrap()[4];
    assert_eq!(sp.get(crate::syntax::node_key(body)).map(|a| sp.line_col(a)), Some((3, 3)));
    let e = read_pythonic("#lang provable-lisp :syntax pythonic\nf(a + b - c)\n", "t", None).unwrap_err();
    assert_eq!((e.code, e.message.as_str()), ("E001", "+ and - together need parentheses"));
  }

  #[test]
  fn lang_arguments() {
    assert_eq!(syntax_of("; c\n#lang provable-lisp :syntax pythonic\n"), Syntax::Pythonic);
    assert_eq!(syntax_of("(f)"), Syntax::Sexpr);
    assert!(lang_line("#lang provable-lisp :syntax lisp", 0).is_err());
    assert!(lang_line("#lang provable-lisp :style x", 0).is_err());
  }
}
