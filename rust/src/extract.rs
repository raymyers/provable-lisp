//! Extraction: a Canon file's types and defuns as code in another language
//! (ADR `docs/adr/0008-extract.md`).
//!
//! A file declares its targets with `#extract LANG` lines (read into
//! [`crate::elab::FileInfo::extracts`]); `canon extract FILE [LANG] [-o DIR]`
//! renders the file and its import closure through a [`Target`]. Adding a
//! language is one module under `extract/` plus one line in [`targets`];
//! the driver below (the import closure, one output file per Canon file,
//! the per-file walk over types, interfaces, impls and defs) is shared, so
//! a target implements only the rendering hooks.

pub mod common_lisp;

use crate::elab::{FileId, ItemKind, Program};
use crate::syntax::{CanonError, Result};
use crate::types::Ty;
use std::collections::HashSet;

static TARGETS: &[&'static dyn Target] = &[&common_lisp::COMMON_LISP];

/// Every target canon knows, by its `#extract` name.
pub fn targets() -> &'static [&'static dyn Target] {
  TARGETS
}

/// Whether `name` is a `#extract` language canon knows.
pub fn known_language(name: &str) -> bool {
  targets().iter().any(|t| t.name() == name)
}

/// The `#extract` language names, comma-separated, for error messages.
pub fn language_names() -> Vec<&'static str> {
  targets().iter().map(|t| t.name()).collect()
}

/// The target named `lang`, if canon knows it.
pub fn target(lang: &str) -> Option<&'static dyn Target> {
  targets().iter().copied().find(|t| t.name() == lang)
}

/// One rendered file: its target file name (`lib.lisp` for `lib.lisp` in
/// Common Lisp) and its text.
pub struct ExtractedFile {
  pub name: String,
  pub text: String,
}

/// A target language: how a checked Canon program renders as its code.
///
/// The default [`Target::emit_file`] walks one file of the import closure —
/// its types and interfaces in source order, then its impls and defs — and
/// calls the hooks below; a language whose needs differ (say, one that wants
/// the forms in exact source order) overrides `emit_file` itself.
pub trait Target: Sync {
  /// The `#extract` name, e.g. `common-lisp`.
  fn name(&self) -> &'static str;
  /// The target's file extension, e.g. `lisp`.
  fn ext(&self) -> &'static str;
  /// One comment line.
  fn comment(&self, text: &str) -> String;
  /// The header line naming the extracted Canon file.
  fn header(&self, name: &str) -> String {
    self.comment(name)
  }
  /// How this file loads another extracted file (its stem, without
  /// extension) when the files sit side by side (`-o DIR`).
  fn load(&self, stem: &str) -> String {
    self.comment(&format!("load {stem}"))
  }
  /// The target's runtime prelude: the built-in types and operators whose
  /// semantics differ from the language's own. Emitted at the top of the
  /// base file.
  fn prelude(&self) -> String {
    String::new()
  }

  /// A `deftype`.
  fn emit_type(&self, prog: &Program, t: &crate::elab::TypeDef, out: &mut String);
  /// A `definterface`.
  fn emit_iface(&self, prog: &Program, i: &crate::elab::Iface, out: &mut String);
  /// A `defimpl`.
  fn emit_impl(&self, prog: &Program, im: &crate::elab::Impl, out: &mut String);
  /// A `defun` (a `(mutual ..)` member like any other).
  fn emit_def(&self, prog: &Program, d: &crate::elab::Def, out: &mut String);
  /// A core expression.
  fn expr(&self, prog: &Program, e: &crate::elab::Expr, out: &mut String);

  /// Called once before the files are rendered, with the whole closure: a
  /// target checks the names it will define here (E040).
  fn prepare(&self, _prog: &Program, _files: &[FileId]) -> Result<()> {
    Ok(())
  }

  /// Render one file of the import closure. `top`: it is the file asked for
  /// (the others are what it imports). `standalone`: the output sits beside
  /// the other extracted files (with `-o`), so it loads its imports.
  fn emit_file(&self, prog: &Program, file: FileId, top: bool, standalone: bool, out: &mut String) {
    let _ = top;
    let fi = prog.file(file);
    out.push_str(&self.header(&fi.name));
    out.push('\n');
    out.push_str(&self.comment(&format!("extracted by canon extract {} from {}", self.name(), fi.name)));
    out.push('\n');
    if fi.base {
      let p = self.prelude();
      if !p.is_empty() {
        out.push_str(&p);
        out.push('\n');
      }
    } else if standalone {
      for d in base_first(prog, file) {
        if d != file {
          out.push_str(&self.load(stem(&prog.file(d).name)));
          out.push('\n');
        }
      }
    }
    self.emit_items(prog, file, out);
  }

  /// The walk over one file's items: its types and interfaces in source
  /// order, then its impls and defs.
  fn emit_items(&self, prog: &Program, file: FileId, out: &mut String) {
    for it in &prog.items {
      if it.file != file {
        continue;
      }
      match &it.kind {
        ItemKind::Type => {
          let t = &prog.types[&it.name];
          if !t.builtin {
            self.emit_type(prog, t, out);
          }
        }
        ItemKind::Iface => self.emit_iface(prog, &prog.ifaces[&it.name], out),
        _ => {}
      }
    }
    for n in &prog.impl_order {
      let im = &prog.impls[n];
      if im.file == file {
        self.emit_impl(prog, im, out);
      }
    }
    for n in &prog.def_order {
      let d = &prog.defs[n];
      if d.file == file {
        self.emit_def(prog, d, out);
      }
    }
  }
}

/// The files a file's extraction covers: its import closure with the base
/// first, dependencies before the files that import them.
pub fn closure(prog: &Program, file: FileId) -> Vec<FileId> {
  let mut out = vec![];
  let mut seen = HashSet::new();
  if let Some(b) = prog.files.iter().position(|f| f.base) {
    visit(prog, b, &mut out, &mut seen);
  }
  visit(prog, file, &mut out, &mut seen);
  out
}

/// `closure`, minus the file itself: what it loads.
fn base_first(prog: &Program, file: FileId) -> Vec<FileId> {
  closure(prog, file).into_iter().filter(|&f| f != file).collect()
}

fn visit(prog: &Program, id: FileId, out: &mut Vec<FileId>, seen: &mut HashSet<FileId>) {
  if !seen.insert(id) {
    return;
  }
  for &i in &prog.file(id).imports {
    visit(prog, i, out, seen);
  }
  out.push(id);
}

/// A Canon file name's stem: `lib.lisp` is `lib`.
pub fn stem(name: &str) -> &str {
  name.rsplit_once('.').map(|(s, _)| s).unwrap_or(name)
}

/// Render `file` and its import closure to the target `lang`, one
/// [`ExtractedFile`] per Canon file, dependencies first. `standalone`: the
/// files load each other (the `-o DIR` case).
pub fn extract(prog: &Program, file: FileId, lang: &str, standalone: bool) -> Result<Vec<ExtractedFile>> {
  let t = target(lang).ok_or_else(|| {
    let known = language_names().join(", ");
    CanonError::new(&prog.file(file).name, "E001", format!("unknown extract language {lang}: this checker extracts to {known}"))
  })?;
  let files = closure(prog, file);
  t.prepare(prog, &files)?;
  Ok(files.iter().map(|&f| {
    let mut text = String::new();
    t.emit_file(prog, f, f == file, standalone, &mut text);
    ExtractedFile { name: format!("{}.{}", stem(&prog.file(f).name), t.ext()), text }
  }).collect())
}

/// A Canon type as source text, for the extracted code's comments.
pub fn show_ty(t: &Ty) -> String {
  match t {
    Ty::Con(n, a) if a.is_empty() => n.to_string(),
    Ty::Con(n, a) => format!("({} {})", n, a.iter().map(show_ty).collect::<Vec<_>>().join(" ")),
    Ty::Tv(n) => n.to_string(),
    Ty::Meta(m) => format!("?{m}"),
    Ty::Fn(a, r) => format!("(-> {} {})", a.iter().map(show_ty).collect::<Vec<_>>().join(" "), show_ty(r)),
    Ty::Iface(n, a) if a.is_empty() => n.to_string(),
    Ty::Iface(n, a) => format!("({} {})", n, a.iter().map(show_ty).collect::<Vec<_>>().join(" ")),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn registry() {
    assert!(known_language("common-lisp"));
    assert!(!known_language("racket"));
    assert_eq!(language_names(), vec!["common-lisp"]);
    assert_eq!(target("common-lisp").unwrap().ext(), "lisp");
    assert_eq!(stem("lib.lisp"), "lib");
    assert_eq!(stem("base.lisp"), "base");
  }

  #[test]
  fn ty_shown_as_source() {
    use crate::types::{con, list_of, nat, tv};
    assert_eq!(show_ty(&nat()), "Nat");
    assert_eq!(show_ty(&list_of(tv("A"))), "(List A)");
    assert_eq!(show_ty(&con("Maybe", vec![list_of(nat())].into())), "(Maybe (List Nat))");
  }
}
