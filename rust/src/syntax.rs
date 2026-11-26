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
use std::rc::Rc;

/// A symbol: an interned-by-sharing string.
pub type Sym = Rc<str>;

#[derive(Clone, Debug, Hash)]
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

impl PartialEq for Sexp {
  fn eq(&self, other: &Sexp) -> bool {
    match (self, other) {
      (Sexp::Sym(a), Sexp::Sym(b)) => a == b,
      (Sexp::Num(a), Sexp::Num(b)) => a == b,
      (Sexp::Str(a), Sexp::Str(b)) => a == b,
      (Sexp::List(a), Sexp::List(b)) => a == b,
      _ => false,
    }
  }
}
impl Eq for Sexp {}

/// A static error: `name` is the definition at fault (printed as
/// `(error name :code CODE "message" extra...)`), `code` a stable code.
#[derive(Clone, Debug)]
pub struct CanonError {
  pub name: String,
  pub code: &'static str,
  pub message: String,
  pub extra: Vec<Sexp>,
}

impl CanonError {
  pub fn new(name: impl Into<String>, code: &'static str, message: impl Into<String>) -> CanonError {
    CanonError { name: name.into(), code, message: message.into(), extra: vec![] }
  }
  pub fn with_extra(mut self, extra: Vec<Sexp>) -> CanonError {
    self.extra = extra;
    self
  }
  /// The error as the tool prints it.
  pub fn to_sexp(&self) -> Sexp {
    let mut v = vec![Sexp::sym("error"), Sexp::sym(&self.name), Sexp::sym(":code"), Sexp::sym(self.code), Sexp::str(&self.message)];
    v.extend(self.extra.iter().cloned());
    Sexp::list(v)
  }
}

impl fmt::Display for CanonError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{} {}: {}", self.code, self.name, self.message) }
}

pub type Result<T> = std::result::Result<T, CanonError>;

// ---------------------------------------------------------------------------
// reading

/// Read every form of `text`. `file` names the source in errors.
pub fn read(text: &str, file: &str) -> Result<Vec<Sexp>> {
  let mut r = Reader { s: text.as_bytes(), text, i: 0, file };
  let mut out = vec![];
  loop {
    r.skip();
    if r.i >= r.s.len() {
      return Ok(out);
    }
    out.push(r.one()?);
  }
}

struct Reader<'a> {
  s: &'a [u8],
  text: &'a str,
  i: usize,
  file: &'a str,
}

impl Reader<'_> {
  fn err(&self, msg: &str, at: usize) -> CanonError {
    let name = if self.file.is_empty() { "input" } else { self.file };
    CanonError::new(name, "E001", format!("{msg} at {}", line_col(self.text, at)))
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
        loop {
          self.skip();
          if self.i >= self.s.len() {
            return Err(self.err("unclosed (", start));
          }
          if self.s[self.i] == b')' {
            self.i += 1;
            break;
          }
          items.push(self.one()?);
        }
        Ok(Sexp::list(items))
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

/// `line N` for a character offset.
pub fn line_col(text: &str, pos: usize) -> String {
  let line = text.as_bytes()[..pos.min(text.len())].iter().filter(|&&b| b == b'\n').count() + 1;
  format!("line {line}")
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
  let mut s = format!("({}", show(&items[0]));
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
  fn read_errors() {
    assert_eq!(read("(a (b)", "f").unwrap_err().message, "unclosed ( at line 1");
    assert_eq!(read("\n)", "f").unwrap_err().message, "unexpected ) at line 2");
    assert_eq!(read("\"abc", "f").unwrap_err().code, "E001");
  }

  #[test]
  fn pretty_breaks_keywords() {
    let x = read("(stuck p :code E021 :hyps ((a-long-hypothesis x y z) (another-long-one x y z w)) :goal (some goal that is long))", "t").unwrap();
    let p = pretty(&x[0]);
    assert!(p.starts_with("(stuck p\n  :code E021\n  :hyps "), "{p}");
  }
}
