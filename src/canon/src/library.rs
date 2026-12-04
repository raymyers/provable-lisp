//! The names a file sees, read from source text, for the language server's
//! hovers, completion and go-to-definition (`lsp.rs`): a port of the web
//! editor's `apps/web/library.js`. It reads the file's own declarations, those of
//! the files it imports, Base's (`src/lib/base.provable`), and the built-ins.
//! The built-ins are read from `apps/web/library.js` itself, its `B(..)` lines,
//! so that both editors describe them alike. Read from the text, the names
//! are there while the file does not check yet; the checker's own reading is
//! the one that counts.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Where a name is defined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Group {
  /// The file itself.
  File,
  /// A file it imports, at this path.
  Import(PathBuf),
  Base,
  Builtin,
}

/// A name: what it is, its one-line signature, its doc (the comment lines
/// above its form), and where its name is (a byte range of its file's text).
#[derive(Clone, Debug)]
pub struct Entry {
  /// `type`, `constructor`, `alias`, `function`, `theorem`, `interface`,
  /// `method`, `impl`, `operator` or `form`, as in `apps/web/library.js`.
  pub kind: String,
  pub name: String,
  pub sig: String,
  pub doc: String,
  pub group: Group,
  /// The type of a constructor, the interface of a method or law.
  pub parent: Option<String>,
  /// A theorem's parameters, as written.
  pub vars: Option<String>,
  /// The def a theorem is about: the head of its conclusion's left side.
  pub of: Option<String>,
  /// The name's range in its file's text (None for a built-in).
  pub at: Option<(usize, usize)>,
}

/// The comment lines right above offset `start` of `text` (no blank line between), without their `;`.
fn doc_above(text: &str, start: usize) -> String {
  let before = &text[..start];
  let mut lines: Vec<&str> = before.split('\n').collect();
  lines.pop(); // (the form's own line, up to the form)
  let mut doc = vec![];
  while let Some(l) = lines.last() {
    let t = l.trim_start();
    if !t.starts_with(';') {
      break;
    }
    doc.push(t.trim_start_matches(';').strip_prefix(' ').unwrap_or(t.trim_start_matches(';')).to_string());
    lines.pop();
  }
  doc.reverse();
  doc.join("\n").trim().to_string()
}

/// A form's text on one line: its atoms, single-spaced.
fn flat(text: &str, n: &Node) -> String {
  match &n.items {
    Some(xs) => format!("({})", xs.iter().map(|x| flat(text, x)).collect::<Vec<_>>().join(" ")),
    None => text[n.start..n.end].to_string(),
  }
}

/// A parameter list `((x Nat) (f (-> A B)))` as `(x Nat) (f (-> A B))`.
fn params(text: &str, n: Option<&Node>) -> String {
  match n.and_then(|n| n.items.as_ref()) {
    Some(xs) => xs.iter().map(|p| flat(text, p)).collect::<Vec<_>>().join(" "),
    None => String::new(),
  }
}

/// The def a theorem is about: its conclusion's left side's head, under `implies` and `=`.
fn about(text: &str, stmt: Option<&Node>) -> Option<String> {
  let mut c = stmt?;
  while c.items.as_ref().and_then(|xs| xs.first()).and_then(|h| h.atom(text)) == Some("implies") {
    c = c.items.as_ref()?.get(2)?;
  }
  if c.items.as_ref().and_then(|xs| xs.first()).and_then(|h| h.atom(text)) == Some("=") {
    c = c.items.as_ref()?.get(1)?;
  }
  c.items.as_ref()?.first()?.atom(text).map(str::to_string)
}

/// The name of a pattern: `Name` or `(Name A ..)`, with its range.
fn pattern_name<'a>(text: &'a str, n: Option<&'a Node>) -> Option<(&'a str, (usize, usize))> {
  let n = n?;
  let h = match &n.items {
    Some(xs) => xs.first()?,
    None => n,
  };
  h.atom(text).map(|a| (a, (h.start, h.end)))
}

/// The declarations of `text`, in source order; a `mutual` group's members each on their own.
pub fn declarations(text: &str, group: Group) -> Vec<Entry> {
  let mut out = vec![];
  for f in top_forms(text) {
    add(text, &f, &f, &group, &mut out);
  }
  out
}

fn add(text: &str, f: &Node, outer: &Node, group: &Group, out: &mut Vec<Entry>) {
  let Some(xs) = &f.items else { return };
  let Some(head) = xs.first().and_then(|h| h.atom(text)) else { return };
  let doc = doc_above(text, outer.start);
  let one = |k: usize| xs.get(k).map(|x| flat(text, x)).unwrap_or_default();
  let entry = |kind: &str, name: &str, at: (usize, usize), sig: String| Entry { kind: kind.into(), name: name.into(), sig, doc: doc.clone(), group: group.clone(), parent: None, vars: None, of: None, at: Some(at) };
  match head {
    "mutual" => {
      for (i, m) in xs[1..].iter().enumerate() {
        add(text, m, if i == 0 { outer } else { m }, group, out);
      }
    }
    "defun" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      let ps = params(text, xs.get(2));
      let sig = if ps.is_empty() { format!("({name}) → {}", one(3)) } else { format!("({name} {ps}) → {}", one(3)) };
      out.push(entry("function", name, at, sig));
    }
    "defconstant" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      // (defconstant name value), or (defconstant name Type value)
      let sig = if xs.len() >= 4 { format!("{name} : {} = {}", one(2), one(3)) } else { format!("{name} = {}", one(2)) };
      out.push(entry("constant", name, at, sig));
    }
    "deftype" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      let pat = one(1);
      let ctors: Vec<String> = xs[2..].iter().map(|c| flat(text, c)).collect();
      out.push(entry("type", name, at, format!("{pat} = {}", ctors.join(" | "))));
      for c in &xs[2..] {
        let Some((cn, cat)) = pattern_name(text, Some(c)) else { continue };
        let fields = c.items.as_ref().map(|cs| cs[1..].iter().map(|x| flat(text, x)).collect::<Vec<_>>().join(" ")).unwrap_or_default();
        let sig = if fields.is_empty() { format!("{cn} : {pat}") } else { format!("({cn} {fields}) : {pat}") };
        out.push(Entry { parent: Some(name.into()), doc: String::new(), ..entry("constructor", cn, cat, sig) });
      }
    }
    "defalias" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      out.push(entry("alias", name, at, format!("{} = {}", one(1), one(2))));
    }
    "defthm" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      out.push(Entry { vars: Some(params(text, xs.get(2))), of: about(text, xs.get(3)), ..entry("theorem", name, at, one(3)) });
    }
    "definterface" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      out.push(entry("interface", name, at, one(1)));
      for m in &xs[2..] {
        let Some(ms) = &m.items else { continue };
        let Some(mh) = ms.first().and_then(|h| h.atom(text)) else { continue };
        if mh == "defprop" {
          let Some((law, lat)) = pattern_name(text, ms.get(1)) else { continue };
          let stmt = ms.get(3).map(|x| flat(text, x)).unwrap_or_default();
          out.push(Entry {
            parent: Some(name.into()),
            vars: Some(params(text, ms.get(2))),
            doc: "A law of the interface: each impl must satisfy it.".into(),
            ..entry("theorem", &format!("{name}.{law}"), lat, stmt)
          });
        } else {
          let sig = format!("({mh} {}) → {}", params(text, ms.get(1)), ms.get(2).map(|x| flat(text, x)).unwrap_or_default());
          out.push(Entry { parent: Some(name.into()), doc: format!("A method of {name}."), ..entry("method", mh, (ms[0].start, ms[0].end), sig) });
        }
      }
    }
    "defimpl" => {
      let Some((name, at)) = pattern_name(text, xs.get(1)) else { return };
      out.push(entry("impl", name, at, one(2)));
    }
    _ => {}
  }
}

/// The built-ins and the forms: the `B('kind', 'name', 'sig', 'doc')` lines of `apps/web/library.js`.
pub fn builtins() -> &'static [Entry] {
  static B: OnceLock<Vec<Entry>> = OnceLock::new();
  B.get_or_init(|| {
    include_str!("../../../apps/web/library.js")
      .lines()
      .filter_map(|l| {
        let args = js_strings(l.trim().strip_prefix("B(")?);
        let [kind, name, sig, doc] = <[String; 4]>::try_from(args).ok()?;
        Some(Entry { kind, name, sig, doc, group: Group::Builtin, parent: None, vars: None, of: None, at: None })
      })
      .collect()
  })
}

/// The single-quoted JavaScript strings of a line, in order.
fn js_strings(l: &str) -> Vec<String> {
  let mut out = vec![];
  let mut cs = l.chars();
  while let Some(c) = cs.next() {
    if c != '\'' {
      continue;
    }
    let mut s = String::new();
    while let Some(c) = cs.next() {
      match c {
        '\\' => s.extend(cs.next()),
        '\'' => break,
        c => s.push(c),
      }
    }
    out.push(s);
  }
  out
}

/// Base's declarations.
pub fn base() -> &'static [Entry] {
  static B: OnceLock<Vec<Entry>> = OnceLock::new();
  B.get_or_init(|| declarations(crate::elab::BASE_SOURCE, Group::Base))
}

/// Every name `text` (the file at `path`) sees: its own, its imports' (read
/// with `read`, transitively), Base's and the built-ins, in that order.
pub fn library(text: &str, path: &Path, read: &dyn Fn(&Path) -> Option<String>) -> Vec<Entry> {
  let mut out = declarations(text, Group::File);
  let mut seen = HashSet::from([path.to_path_buf()]);
  let mut todo = imports(text, path);
  while let Some(p) = todo.pop() {
    if !seen.insert(p.clone()) {
      continue;
    }
    let Some(t) = read(&p) else { continue };
    todo.extend(imports(&t, &p));
    out.extend(declarations(&t, Group::Import(p)));
  }
  out.extend(base().iter().cloned());
  out.extend(builtins().iter().cloned());
  out
}

/// The files `text` (at `path`) imports, by `(import "name")`, beside it.
fn imports(text: &str, path: &Path) -> Vec<PathBuf> {
  let dir = path.parent().unwrap_or(Path::new(""));
  top_forms(text)
    .iter()
    .filter_map(|f| {
      let xs = f.items.as_ref()?;
      if xs.first()?.atom(text)? != "import" {
        return None;
      }
      let s = xs.get(1)?;
      let lit = text.get(s.start..s.end)?.strip_prefix('"')?.strip_suffix('"')?;
      Some(dir.join(lit))
    })
    .collect()
}

/// The entry for `name`: the first that is not a constructor, else the first.
pub fn lookup<'a>(entries: &'a [Entry], name: &str) -> Option<&'a Entry> {
  entries.iter().find(|e| e.name == name && e.kind != "constructor").or_else(|| entries.iter().find(|e| e.name == name))
}

/// What a hover shows of `e`, as Markdown: its signature, its kind and
/// where it is (and, for a def, the theorems about it, of `entries`), its doc.
pub fn describe(e: &Entry, entries: &[Entry]) -> String {
  let kind = match e.kind.as_str() {
    "function" => "def",
    "alias" => "type alias",
    "constant" => "constant",
    "operator" => "built-in operator",
    k => k,
  };
  let place = match &e.group {
    Group::File => "this file".to_string(),
    Group::Import(p) => p.file_name().map_or_else(|| p.display().to_string(), |n| n.to_string_lossy().into_owned()),
    Group::Base => "Base library".into(),
    Group::Builtin => "built in".into(),
  };
  let mut about = format!("{kind}{} · {place}", e.parent.as_ref().map(|p| format!(" of {p}")).unwrap_or_default());
  if e.kind == "function" || e.kind == "method" {
    let rs: Vec<&str> = entries.iter().filter(|x| x.kind == "theorem" && x.of.as_deref() == Some(e.name.as_str())).map(|x| x.name.as_str()).collect();
    if !rs.is_empty() {
      let n = if rs.len() == 1 { "a theorem".to_string() } else { format!("{} theorems", rs.len()) };
      about.push_str(&format!(" · {n} about it: {}{}", rs[..rs.len().min(5)].join(", "), if rs.len() > 5 { ", …" } else { "" }));
    }
  }
  let sig = match (&e.vars, e.kind.as_str()) {
    (Some(v), "theorem") => format!("(defthm {} ({v}) {})", e.name, e.sig),
    _ => e.sig.clone(),
  };
  let mut md = format!("```lisp\n{sig}\n```\n{about}");
  if !e.doc.is_empty() {
    md.push_str(&format!("\n\n{}", e.doc));
  }
  md
}

/// The name at offset `pos` of `text` (a symbol's characters around it) and its range.
pub fn word_at(text: &str, pos: usize) -> Option<(&str, (usize, usize))> {
  let b = text.as_bytes();
  let is_sym = |c: u8| !matches!(c, b'(' | b')' | b'"' | b';') && !c.is_ascii_whitespace();
  let (mut a, mut z) = (pos.min(b.len()), pos.min(b.len()));
  while a > 0 && is_sym(b[a - 1]) {
    a -= 1;
  }
  while z < b.len() && is_sym(b[z]) {
    z += 1;
  }
  (a < z).then(|| (&text[a..z], (a, z)))
}

/// Whether offset `pos` of `text` is in a comment or a string (on its line).
pub fn in_comment_or_string(text: &str, pos: usize) -> bool {
  let start = text[..pos.min(text.len())].rfind('\n').map_or(0, |i| i + 1);
  let mut s = false;
  let mut cs = text[start..pos.min(text.len())].chars();
  while let Some(c) = cs.next() {
    match (s, c) {
      (true, '\\') => {
        cs.next();
      }
      (true, '"') => s = false,
      (false, '"') => s = true,
      (false, ';') => return true,
      _ => {}
    }
  }
  s
}

// ---------------------------------------------------------------------------
// the text: forms with their places (as the editor's forms.js reads them)

/// A form read from the text, with its byte range.
pub(crate) struct Node {
  pub start: usize,
  pub end: usize,
  /// A list's items; None for an atom or a string.
  pub items: Option<Vec<Node>>,
}

impl Node {
  pub fn atom<'a>(&self, text: &'a str) -> Option<&'a str> {
    if self.items.is_some() || text.as_bytes()[self.start] == b'"' {
      return None;
    }
    Some(&text[self.start..self.end])
  }

  /// The name of a definition form: its second item, or the head of a
  /// pattern (`(deftype (Bind E) ..)`), as a byte range.
  pub fn name(&self, text: &str) -> Option<(usize, usize)> {
    let n = self.items.as_ref()?.get(1)?;
    let n = match &n.items {
      Some(xs) => xs.first()?,
      None => n,
    };
    n.atom(text).map(|_| (n.start, n.end))
  }

  /// The definitions of a form (a `mutual` group's members, each): head, name, range of the name.
  pub fn items(&self, text: &str) -> Vec<(String, String, (usize, usize))> {
    let Some(xs) = &self.items else { return vec![] };
    let Some(head) = xs.first().and_then(|h| h.atom(text)) else { return vec![] };
    if head == "mutual" {
      return xs[1..].iter().flat_map(|m| m.items(text)).collect();
    }
    match self.name(text) {
      Some(r) => vec![(head.to_string(), text[r.0..r.1].to_string(), r)],
      None => vec![],
    }
  }

  /// The range of definition `name` in this form, or of a measure or law
  /// item it owns (`f.measure.1`, `NatLe.refl`).
  pub fn name_of(&self, text: &str, name: &str) -> Option<(usize, usize)> {
    let items = self.items(text);
    items.iter().find(|(_, n, _)| n == name).or_else(|| items.iter().find(|(_, n, _)| name.starts_with(&format!("{n}.")))).map(|(_, _, r)| *r)
  }
}

/// The top-level forms of `text` as far as they read (after a `#lang` line).
pub(crate) fn top_forms(text: &str) -> Vec<Node> {
  let mut r = Reader { s: text, i: 0 };
  r.skip();
  if text[r.i..].starts_with("#lang") {
    while r.i < text.len() && text.as_bytes()[r.i] != b'\n' {
      r.i += 1;
    }
  }
  let mut out = vec![];
  loop {
    r.skip();
    if r.i >= text.len() {
      return out;
    }
    match r.form() {
      Some(n) => out.push(n),
      None => return out,
    }
  }
}

pub(crate) struct Reader<'a> {
  pub s: &'a str,
  pub i: usize,
}

impl Reader<'_> {
  pub fn skip(&mut self) {
    let b = self.s.as_bytes();
    loop {
      while self.i < b.len() && b[self.i].is_ascii_whitespace() {
        self.i += 1;
      }
      if self.i < b.len() && b[self.i] == b';' {
        while self.i < b.len() && b[self.i] != b'\n' {
          self.i += 1;
        }
        continue;
      }
      return;
    }
  }

  pub fn form(&mut self) -> Option<Node> {
    let b = self.s.as_bytes();
    self.skip();
    let start = self.i;
    match b.get(self.i)? {
      b'(' => {
        self.i += 1;
        let mut items = vec![];
        loop {
          self.skip();
          match b.get(self.i)? {
            b')' => {
              self.i += 1;
              return Some(Node { start, end: self.i, items: Some(items) });
            }
            _ => items.push(self.form()?),
          }
        }
      }
      b')' => None,
      b'"' => {
        self.i += 1;
        while self.i < b.len() && b[self.i] != b'"' {
          self.i += if b[self.i] == b'\\' { 2 } else { 1 };
        }
        if self.i >= b.len() {
          return None;
        }
        self.i += 1;
        Some(Node { start, end: self.i, items: None })
      }
      _ => {
        while self.i < b.len() && !matches!(b[self.i], b'(' | b')' | b'"' | b';') && !b[self.i].is_ascii_whitespace() {
          self.i += 1;
        }
        Some(Node { start, end: self.i, items: None })
      }
    }
  }
}


#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn declarations_and_builtins() {
    let t = "; Concatenate.\n(defun app ((xs (List A)) (ys (List A))) (List A) xs)\n(deftype (Bind E) (bind (v E)))\n(defthm app-nil ((xs (List A))) (= (app xs nil) xs))";
    let ds = declarations(t, Group::File);
    let names: Vec<&str> = ds.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(names, ["app", "Bind", "bind", "app-nil"]);
    assert_eq!(ds[0].sig, "(app (xs (List A)) (ys (List A))) → (List A)");
    assert_eq!(ds[0].doc, "Concatenate.");
    assert_eq!(ds[3].of.as_deref(), Some("app"));
    let md = describe(&ds[0], &ds);
    assert!(md.contains("def · this file · a theorem about it: app-nil"), "{md}");
    // (apps/web/library.js's B(..) lines: the built-ins and the forms)
    let b = builtins();
    assert!(b.iter().any(|e| e.name == "match" && e.doc.contains("exhaustive")));
    assert!(b.iter().any(|e| e.name == "defthm" && e.kind == "form"));
    assert!(b.len() >= 45, "{}", b.len());
    assert!(base().iter().any(|e| e.kind == "function"));
  }

  #[test]
  fn lang_line() {
    let t = "; c\n#lang provable-lisp\n(defun f () Nat 1)";
    let fs = top_forms(t);
    assert_eq!(fs.len(), 1);
    assert_eq!(fs[0].name(t).map(|r| &t[r.0..r.1]), Some("f"));
  }

  #[test]
  fn words() {
    let t = "(f ab-c) ; x \"s y\"";
    assert_eq!(word_at(t, 4).map(|w| w.0), Some("ab-c"));
    assert!(in_comment_or_string(t, t.find('x').unwrap()));
    assert!(!in_comment_or_string(t, 4));
    assert!(in_comment_or_string("(f \"a b\")", 6));
  }
}
