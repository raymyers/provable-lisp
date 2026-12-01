//! S-expressions: the reader, the printer, and the error type.
//!
//! Canon source is case-sensitive s-expressions: lists, symbols, integers and
//! strings, with `;` comments. Every node remembers the character offset it
//! started at, for error messages. The printer is the inverse for everything
//! the tool prints: `show` on one line, `pretty` with line breaks between the
//! keyword arguments of a long form (output is compared with the JS
//! implementation's, so both follow the same layout rules).

use num_bigint::BigInt;
use std::fmt::{self, Write as _};
use std::collections::HashMap;
use std::rc::Rc;

/// A symbol: an interned-by-sharing string.
pub type Sym = Rc<str>;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Sexp {
  Sym(Sym),
  Num(BigInt),
  Str(Rc<str>),
  List(Rc<[Sexp]>),
}

impl Sexp {
  pub fn sym(s: &str) -> Sexp { Sexp::Sym(s.into()) }
  pub fn str(s: &str) -> Sexp { Sexp::Str(s.into()) }
  pub fn num(n: impl Into<BigInt>) -> Sexp { Sexp::Num(n.into()) }
  pub fn list(items: Vec<Sexp>) -> Sexp { Sexp::List(items.into()) }

  pub fn as_sym(&self) -> Option<&str> {
    if let Sexp::Sym(s) = self { Some(s) } else { None }
  }
  pub fn as_list(&self) -> Option<&[Sexp]> {
    if let Sexp::List(l) = self { Some(l) } else { None }
  }
  pub fn is_sym(&self, s: &str) -> bool { self.as_sym() == Some(s) }
  /// The head symbol of a list, if any.
  pub fn head(&self) -> Option<&str> { self.as_list().and_then(|l| l.first()).and_then(Sexp::as_sym) }
}

/// A static error: `name` is the definition at fault (printed as
/// `(error name :code CODE "message" extra... [:at (LINE COL)])`), `code` a
/// stable code. `at` is where in the source: the file (when it is not the
/// file checked, but one it imports), the line and the column, from 1.
#[derive(Clone, Debug)]
pub struct CanonError {
  pub name: String,
  pub code: &'static str,
  pub message: String,
  pub extra: Vec<Sexp>,
  pub at: Option<At>,
  /// The offending form, by address ([`node_key`]), until the loader turns
  /// it into `at` through the file's [`Spans`].
  pub node: Option<usize>,
}

/// A source position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct At {
  pub file: Option<String>,
  pub line: usize,
  pub col: usize,
}

impl CanonError {
  pub fn new(name: impl Into<String>, code: &'static str, message: impl Into<String>) -> CanonError {
    CanonError { name: name.into(), code, message: message.into(), extra: vec![], at: None, node: None }
  }
  pub fn with_extra(mut self, extra: Vec<Sexp>) -> CanonError {
    self.extra = extra;
    self
  }
  /// The error is about `x` (unless it names an inner form already). A
  /// list is named by its items ([`list_key`]), so that a copy of it (a
  /// hint kept with its theorem, read again at proof time) names it too.
  pub fn about(mut self, x: &Sexp) -> CanonError {
    if self.node.is_none() && self.at.is_none() {
      self.node = Some(list_key(x).unwrap_or_else(|| node_key(x)));
    }
    self
  }
  /// The error as the tool prints it.
  pub fn to_sexp(&self) -> Sexp {
    let mut v = vec![Sexp::sym("error"), Sexp::sym(&self.name), Sexp::sym(":code"), Sexp::sym(self.code), Sexp::str(&self.message)];
    v.extend(self.extra.iter().cloned());
    if let Some(a) = &self.at {
      v.push(Sexp::sym(":at"));
      v.push(a.to_sexp());
    }
    Sexp::list(v)
  }
}

impl At {
  /// `(LINE COL)`, or `("FILE" LINE COL)` in another file.
  pub fn to_sexp(&self) -> Sexp {
    let mut v = vec![];
    if let Some(f) = &self.file {
      v.push(Sexp::str(f));
    }
    v.push(Sexp::num(self.line));
    v.push(Sexp::num(self.col));
    Sexp::list(v)
  }
}

impl fmt::Display for CanonError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{} {}: {}", self.code, self.name, self.message) }
}

/// The key of a form in a [`Spans`] table: its address. A form read from a
/// file stays at one place in its parent list (or the vector of the file's
/// forms) while the file is loaded, so the address names it, and costs
/// nothing to carry.
pub fn node_key(x: &Sexp) -> usize { x as *const Sexp as usize }

/// The key of a nonempty list by its items: the address of their slice,
/// which every copy of the list shares, plus one (odd, so that it is never
/// a [`node_key`]).
pub fn list_key(x: &Sexp) -> Option<usize> {
  match x {
    Sexp::List(l) if !l.is_empty() => Some(l.as_ptr() as usize + 1),
    _ => None,
  }
}

/// Where each form of a file starts (a byte offset), by [`node_key`] (and a
/// list by [`list_key`] too); filled by [`read_spans`].
#[derive(Default, Debug)]
pub struct Spans {
  text: Rc<str>,
  by_node: HashMap<usize, u32>,
  /// Where each top-level form starts, by its index (after [`Spans::settle`]).
  tops: Vec<u32>,
}

impl Spans {
  /// Where a form of the file starts, if it is one.
  pub fn get(&self, x: usize) -> Option<usize> { self.by_node.get(&x).map(|&a| a as usize) }
  /// Where top-level form `i` starts (after [`Spans::settle`]).
  pub fn top(&self, i: usize) -> Option<usize> { self.tops.get(i).map(|&a| a as usize) }
  /// The table for after the file is loaded, when the vector of its forms
  /// `forms` (as read) is gone: their own keys are dropped (an address that
  /// is free may be taken by any form later), and each is kept by its
  /// index instead. The forms inside lists stay where they are while the
  /// lists live, and the file's forms keep the lists alive.
  pub fn settle(&mut self, forms: &[Sexp]) {
    self.tops = forms.iter().map(|f| self.by_node.remove(&node_key(f)).unwrap_or(0)).collect();
  }
  /// The line and column (from 1; the column in characters) of an offset.
  pub fn line_col(&self, pos: usize) -> (usize, usize) { line_col_of(&self.text, pos) }
}

/// The line and column (from 1; the column in characters) of an offset of `text`.
pub fn line_col_of(text: &str, pos: usize) -> (usize, usize) {
  let mut pos = pos.min(text.len());
  while !text.is_char_boundary(pos) {
    pos -= 1;
  }
  let before = &text[..pos];
  let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
  let start = before.rfind('\n').map_or(0, |i| i + 1);
  (line, before[start..].chars().count() + 1)
}

pub type Result<T> = std::result::Result<T, CanonError>;

// ---------------------------------------------------------------------------
// reading

/// The dialect this checker reads: a file's `#lang` line names it.
pub const DIALECT: &str = "provable-lisp";

/// Read every form of `text`, after its `#lang` line if it has one. `file`
/// names the source in errors.
pub fn read(text: &str, file: &str) -> Result<Vec<Sexp>> {
  Ok(read_full(text, file)?.0)
}

/// [`read`], and where each form starts (valid while the forms returned are
/// neither moved nor dropped: the vector, and the lists inside it).
pub fn read_spans(text: &str, file: &str) -> Result<(Vec<Sexp>, Spans)> {
  let (forms, spans, _) = read_spans_full(text, file)?;
  Ok((forms, spans))
}

/// [`read`], and the file's `#extract` lines (the target languages it
/// declares, in order; ADR 0008).
pub fn read_full(text: &str, file: &str) -> Result<(Vec<Sexp>, Vec<Sym>)> {
  let mut r = Reader { s: text.as_bytes(), text, i: 0, file, spans: None, extracts: vec![], lang_seen: false };
  let forms = r.all()?;
  Ok((forms, r.extracts))
}

/// [`read_spans`], and the file's `#extract` lines.
pub fn read_spans_full(text: &str, file: &str) -> Result<(Vec<Sexp>, Spans, Vec<Sym>)> {
  let mut spans = Spans { text: text.into(), by_node: HashMap::new(), tops: vec![] };
  let mut r = Reader { s: text.as_bytes(), text, i: 0, file, spans: Some(&mut spans), extracts: vec![], lang_seen: false };
  let forms = r.all()?;
  let extracts = std::mem::take(&mut r.extracts);
  Ok((forms, spans, extracts))
}

struct Reader<'a> {
  s: &'a [u8],
  text: &'a str,
  i: usize,
  file: &'a str,
  spans: Option<&'a mut Spans>,
  /// The `#extract` languages of the header, in order.
  extracts: Vec<Sym>,
  lang_seen: bool,
}

impl Reader<'_> {
  fn err(&self, msg: &str, at: usize) -> CanonError {
    let name = if self.file.is_empty() { "input" } else { self.file };
    let (line, col) = line_col_of(self.text, at);
    let mut e = CanonError::new(name, "E001", msg);
    e.at = Some(At { file: None, line, col });
    e
  }

  fn all(&mut self) -> Result<Vec<Sexp>> {
    let mut out = vec![];
    let mut starts = vec![];
    self.header()?;
    loop {
      self.skip();
      if self.i >= self.s.len() {
        break;
      }
      if self.s[self.i..].starts_with(b"#lang") {
        return Err(self.err("#lang declares the file's dialect, on its first line, before any form", self.i));
      }
      if self.s[self.i..].starts_with(b"#extract") {
        return Err(self.err("#extract declares a target language, on the file's first lines, before any form", self.i));
      }
      starts.push(self.i);
      out.push(self.one()?);
    }
    self.record(&out, &starts);
    Ok(out)
  }

  /// The header lines before the first form: the `#lang` line (at most one)
  /// and any `#extract` lines (ADR 0008).
  fn header(&mut self) -> Result<()> {
    loop {
      self.skip();
      if self.s[self.i..].starts_with(b"#lang") {
        if self.lang_seen {
          return Err(self.err("#lang declares the file's dialect, on its first line, before any form", self.i));
        }
        self.lang()?;
        self.lang_seen = true;
      } else if self.s[self.i..].starts_with(b"#extract") {
        let n = self.extract_line()?;
        self.extracts.push(n);
      } else {
        break;
      }
    }
    Ok(())
  }

  /// A file's dialect, Racket-style: `#lang provable-lisp` on its first line
  /// (after comments and blank lines, before any form). It is skipped like a
  /// comment; another dialect is an error, since this checker reads only
  /// Provable Lisp. A file without one is read as Provable Lisp.
  fn lang(&mut self) -> Result<()> {
    self.skip();
    if !self.s[self.i..].starts_with(b"#lang") {
      return Ok(());
    }
    let at = self.i;
    let end = self.s[at..].iter().position(|&b| b == b'\n').map_or(self.s.len(), |k| at + k);
    let name = self.text[at + 5..end].trim();
    if name != DIALECT {
      let msg = if name.is_empty() { format!("#lang needs a dialect: #lang {DIALECT}") } else { format!("unknown dialect {name}: this checker reads #lang {DIALECT}") };
      return Err(self.err(&msg, at));
    }
    self.i = end;
    Ok(())
  }

  /// A file's `#extract LANG` line: a target language `canon extract` renders
  /// the file to (ADR 0008). The language must be one canon knows.
  fn extract_line(&mut self) -> Result<Sym> {
    let at = self.i;
    let end = self.s[at..].iter().position(|&b| b == b'\n').map_or(self.s.len(), |k| at + k);
    let name = self.text[at + 8..end].trim();
    if name.is_empty() {
      return Err(self.err("#extract needs a language: #extract common-lisp", at));
    }
    if !crate::extract::known_language(name) {
      let known = crate::extract::language_names().join(", ");
      return Err(self.err(&format!("unknown extract language {name}: this checker extracts to {known}"), at));
    }
    self.i = end;
    Ok(name.into())
  }

  /// Record where the forms `xs` (in their final place) start.
  fn record(&mut self, xs: &[Sexp], starts: &[usize]) {
    if let Some(t) = self.spans.as_deref_mut() {
      for (x, &a) in xs.iter().zip(starts) {
        t.by_node.insert(node_key(x), a as u32);
        if let Some(k) = list_key(x) {
          t.by_node.insert(k, a as u32);
        }
      }
    }
  }

  fn skip(&mut self) {
    loop {
      while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() {
        self.i += 1;
      }
      if self.i < self.s.len() && self.s[self.i] == b';' {
        while self.i < self.s.len() && self.s[self.i] != b'\n' {
          self.i += 1;
        }
        continue;
      }
      return;
    }
  }

  fn one(&mut self) -> Result<Sexp> {
    self.skip();
    let start = self.i;
    match self.s.get(self.i) {
      Some(b'(') => {
        self.i += 1;
        let mut items = vec![];
        let mut starts = vec![];
        loop {
          self.skip();
          if self.i >= self.s.len() {
            return Err(self.err("unclosed (", start));
          }
          if self.s[self.i] == b')' {
            self.i += 1;
            break;
          }
          if self.spans.is_some() {
            starts.push(self.i);
          }
          items.push(self.one()?);
        }
        let l = Sexp::list(items);
        if let Sexp::List(xs) = &l {
          self.record(xs, &starts);
        }
        Ok(l)
      }
      Some(b')') => Err(self.err("unexpected )", start)),
      Some(b'"') => {
        let mut j = self.i + 1;
        let mut out = String::new();
        let bytes = self.s;
        while j < bytes.len() && bytes[j] != b'"' {
          if bytes[j] == b'\\' && j + 1 < bytes.len() {
            j += 1;
            match bytes[j] {
              b'n' => out.push('\n'),
              b't' => out.push('\t'),
              _ => {
                let c = self.text[j..].chars().next().unwrap();
                out.push(c);
                j += c.len_utf8() - 1;
              }
            }
            j += 1;
          } else {
            let c = self.text[j..].chars().next().unwrap();
            out.push(c);
            j += c.len_utf8();
          }
        }
        if j >= bytes.len() {
          return Err(self.err("unclosed string", start));
        }
        self.i = j + 1;
        Ok(Sexp::Str(out.into()))
      }
      _ => {
        let mut j = self.i;
        while j < self.s.len() && !matches!(self.s[j], b'(' | b')' | b'"' | b';') && !self.s[j].is_ascii_whitespace() {
          j += 1;
        }
        let tok = &self.text[self.i..j];
        self.i = j;
        if is_integer(tok) {
          return Ok(Sexp::Num(tok.parse().unwrap()));
        }
        Ok(Sexp::Sym(tok.into()))
      }
    }
  }
}

fn is_integer(tok: &str) -> bool {
  let d = tok.strip_prefix('-').unwrap_or(tok);
  !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit())
}

// ---------------------------------------------------------------------------
// printing

/// A string as JSON writes it (the JS implementation prints strings with
/// `JSON.stringify`).
pub fn json_string(s: &str) -> String {
  let mut out = String::with_capacity(s.len() + 2);
  out.push('"');
  for c in s.chars() {
    match c {
      '"' => out.push_str("\\\""),
      '\\' => out.push_str("\\\\"),
      '\n' => out.push_str("\\n"),
      '\r' => out.push_str("\\r"),
      '\t' => out.push_str("\\t"),
      '\u{8}' => out.push_str("\\b"),
      '\u{c}' => out.push_str("\\f"),
      c if (c as u32) < 0x20 => {
        let _ = write!(out, "\\u{:04x}", c as u32);
      }
      c => out.push(c),
    }
  }
  out.push('"');
  out
}

/// The s-expression on one line.
pub fn show(x: &Sexp) -> String {
  let mut s = String::new();
  show_into(x, &mut s);
  s
}

fn show_into(x: &Sexp, out: &mut String) {
  match x {
    Sexp::Sym(s) => out.push_str(s),
    Sexp::Num(n) => {
      let _ = write!(out, "{n}");
    }
    Sexp::Str(s) => out.push_str(&json_string(s)),
    Sexp::List(items) => {
      out.push('(');
      for (k, it) in items.iter().enumerate() {
        if k > 0 {
          out.push(' ');
        }
        show_into(it, out);
      }
      out.push(')');
    }
  }
}

impl fmt::Display for Sexp {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&show(self)) }
}

/// Pretty-print: a form that fits in 78 columns (after `indent`) stays on one
/// line; otherwise each argument goes on its own line, a keyword together with
/// its value.
pub fn pretty(x: &Sexp) -> String { pretty_at(x, 0) }

fn pretty_at(x: &Sexp, indent: usize) -> String {
  let flat = show(x);
  let items = match x {
    Sexp::List(items) if flat.chars().count() + indent > 78 => items,
    _ => return flat,
  };
  if items.is_empty() {
    return flat;
  }
  let pad = " ".repeat(indent + 2);
  // (a list first, as the first of a list of forms, breaks as the rest do)
  let mut s = format!("({}", pretty_at(&items[0], indent + 1));
  let mut k = 1;
  while k < items.len() {
    let item = &items[k];
    match item.as_sym() {
      Some(kw) if kw.starts_with(':') && k + 1 < items.len() => {
        let _ = write!(s, "\n{pad}{kw} {}", pretty_at(&items[k + 1], indent + 3 + kw.chars().count()));
        k += 2;
        continue;
      }
      _ => {}
    }
    let sep = if k == 1 && !matches!(item, Sexp::List(_)) { " ".to_string() } else { format!("\n{pad}") };
    s.push_str(&sep);
    s.push_str(&pretty_at(item, indent + 2));
    k += 1;
  }
  s.push(')');
  s
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn read_show_round_trip() {
    let src = "(defun f ((x Nat)) Nat (+ x -12)) ; comment\n\"a\\\"b\\n\" sym";
    let forms = read(src, "t").unwrap();
    assert_eq!(forms.len(), 3);
    assert_eq!(show(&forms[0]), "(defun f ((x Nat)) Nat (+ x -12))");
    assert_eq!(show(&forms[1]), "\"a\\\"b\\n\"");
    assert_eq!(show(&forms[2]), "sym");
  }

  #[test]
  fn lang_line() {
    let forms = read("; a comment first\n#lang provable-lisp\n(defun f () Nat 1)", "t").unwrap();
    assert_eq!(forms.len(), 1);
    assert_eq!(read("(f)", "t").unwrap().len(), 1, "no #lang: Provable Lisp");
    let e = read("#lang racket\n(f)", "t").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("unknown dialect racket: this checker reads #lang provable-lisp", Some((1, 1))));
    let e = read("(f)\n#lang provable-lisp", "t").unwrap_err();
    assert_eq!(e.at.map(|a| (a.line, a.col)), Some((2, 1)));
    assert_eq!(read("#lang", "t").unwrap_err().message, "#lang needs a dialect: #lang provable-lisp");
    let e = read("#lang provable-lisp\n#lang provable-lisp\n(f)", "t").unwrap_err();
    assert_eq!(e.at.map(|a| (a.line, a.col)), Some((2, 1)), "a second #lang in the header");
  }

  #[test]
  fn extract_lines() {
    let (forms, ex) = read_full("#lang provable-lisp\n#extract common-lisp\n#extract common-lisp\n(defun f () Nat 1)", "t").unwrap();
    assert_eq!(forms.len(), 1);
    assert_eq!(ex, vec!["common-lisp".into(), "common-lisp".into()], "repeated languages are kept, in order");
    assert_eq!(read_full("(f)", "t").unwrap().1, Vec::<Sym>::new(), "no #extract lines");
    assert_eq!(read_full("; c\n#extract common-lisp\n(f)", "t").unwrap().1, vec!["common-lisp".into()], "after comments");
    let e = read_full("#extract racket\n(f)", "t").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("unknown extract language racket: this checker extracts to common-lisp", Some((1, 1))));
    let e = read_full("#extract\n(f)", "t").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("#extract needs a language: #extract common-lisp", Some((1, 1))));
    let e = read_full("(f)\n#extract common-lisp", "t").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("#extract declares a target language, on the file's first lines, before any form", Some((2, 1))));
  }

  #[test]
  fn read_errors() {
    let e = read("(a (b)", "f").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("unclosed (", Some((1, 1))));
    let e = read("\n  )", "f").unwrap_err();
    assert_eq!((e.message.as_str(), e.at.map(|a| (a.line, a.col))), ("unexpected )", Some((2, 3))));
    assert_eq!(read("\"abc", "f").unwrap_err().code, "E001");
  }

  #[test]
  fn spans() {
    let (forms, sp) = read_spans("(a\n  (b \"é\" c)) x", "t").unwrap();
    let l = forms[0].as_list().unwrap();
    let inner = l[1].as_list().unwrap();
    let at = |x: &Sexp| sp.get(node_key(x)).map(|p| sp.line_col(p));
    assert_eq!(at(&forms[0]), Some((1, 1)));
    assert_eq!(at(&l[1]), Some((2, 3)));
    assert_eq!(at(&inner[2]), Some((2, 10)), "columns count characters");
    assert_eq!(at(&forms[1]), Some((2, 14)));
    assert_eq!(at(&Sexp::sym("a")), None);
    // (a copy of a list is found by its items)
    let copy = l[1].clone();
    assert_eq!(list_key(&copy).and_then(|k| sp.get(k)).map(|p| sp.line_col(p)), Some((2, 3)));
  }

  #[test]
  fn pretty_breaks_keywords() {
    let x = read("(stuck p :code E021 :hyps ((a-long-hypothesis x y z) (another-long-one x y z w)) :goal (some goal that is long))", "t").unwrap();
    let p = pretty(&x[0]);
    assert!(p.starts_with("(stuck p\n  :code E021\n  :hyps "), "{p}");
  }
}
