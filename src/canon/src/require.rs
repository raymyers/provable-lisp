//! `canon check FILE --require REQUIRED.provable`: the trial checker (plan 0003, M8.2).
//!
//! What a task requires is not a kind of file but a check, as ACL2's `:by`
//! in a trial's `check.sh`. REQUIRED.provable (with the files it imports) holds
//! `defthm` statements and the definitions they mention. It passes when
//!
//! - FILE, with what it imports, checks with mm0-c's verdict (`PROVEN`: every
//!   item proven, the kernel agreeing);
//! - for each required `defthm`, FILE's closure has a theorem of that name
//!   whose statement is exactly the required one: the same parameters (names
//!   and types) and the same body, both elaborated in FILE's scope, so a
//!   difference of layout or comments does not count and one of meaning does;
//! - each other definition of REQUIRED (`deftype`, `defalias`, `defun`, `definterface`,
//!   `defimpl`) is in FILE's closure as the same form (compared as read, so
//!   up to layout and comments): a theorem about `mget` means FILE's `mget`.
//!
//! REQUIRED.provable is not checked on its own: its statements may mention the
//! functions FILE is to define (there is no `declare`), and its definitions
//! may call them, as `run` calls `put` in the store trial.

use crate::elab::{absolute, FsSource, Program, Source};
use crate::syntax::{read, CanonError, Sexp};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

fn sym(s: &str) -> Sexp { Sexp::sym(s) }
fn list(v: Vec<Sexp>) -> Sexp { Sexp::list(v) }

/// The forms of `path` and of what it imports (imported files first), each once.
fn closure_forms(path: &Path, out: &mut Vec<Sexp>, seen: &mut Vec<PathBuf>) -> Result<(), CanonError> {
  let path = absolute(path);
  if seen.contains(&path) {
    return Ok(());
  }
  seen.push(path.clone());
  let name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
  let Some(text) = FsSource.read(&path) else { return Err(CanonError::new(&name, "E002", format!("no file {}", path.display()))) };
  let forms = read(&text, &name)?;
  for f in &forms {
    if let Some([h, Sexp::Str(rel)]) = f.as_list() {
      if h.is_sym("import") {
        closure_forms(&path.parent().unwrap_or(Path::new(".")).join(&**rel), out, seen)?;
      }
    }
  }
  out.extend(forms.into_iter().filter(|f| f.head() != Some("import")));
  Ok(())
}

/// The name a definition form defines: `(deftype (Tree A) ..)` defines Tree.
fn def_name(f: &Sexp) -> Option<String> {
  let x = f.as_list()?.get(1)?;
  x.as_sym().or_else(|| x.as_list()?.first()?.as_sym()).map(str::to_string)
}

const DEFS: &[&str] = &["deftype", "defalias", "defun", "defconstant", "definterface", "defimpl"];

/// A theorem's statement in a form two of them compare by: the parameters
/// sorted by name, with their types, and the elaborated body.
fn statement(prog: &Program, name: &str) -> Option<String> {
  let p = prog.props.get(name)?;
  let mut ps: Vec<String> = p.params.iter().map(|q| format!("{} {:?}", q.name, q.ty)).collect();
  ps.sort();
  Some(format!("{ps:?} {:?}", p.body))
}

/// Check FILE against REQUIRED; FILE's gate and verdict were `proven`. Prints
/// one line, `(require REQUIRED FILE problem.. PROVEN|OPEN)`, and returns
/// whether it passed.
pub fn check(file: &str, required: &str, proven: bool, print: &mut dyn FnMut(&Sexp)) -> bool {
  let mut problems: Vec<Sexp> = vec![];
  let file_abs = absolute(Path::new(file));
  let rname = Path::new(required).file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_else(|| required.to_string());
  let fname = file_abs.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
  let done = |mut problems: Vec<Sexp>, ok: bool, print: &mut dyn FnMut(&Sexp)| {
    let mut l = vec![sym("require"), sym(&rname), sym(&fname)];
    l.append(&mut problems);
    l.push(sym(if ok { "PROVEN" } else { "OPEN" }));
    print(&list(l));
    ok
  };
  let mut req = vec![];
  if let Err(e) = closure_forms(Path::new(required), &mut req, &mut vec![]) {
    print(&e.to_sexp());
    return done(problems, false, print);
  }
  // FILE's own forms, by kind and name, to compare REQUIRED's definitions with
  let mut have: HashMap<(String, String), Sexp> = HashMap::new();
  let mut fforms = vec![];
  if let Err(e) = closure_forms(&file_abs, &mut fforms, &mut vec![]) {
    print(&e.to_sexp());
    return done(problems, false, print);
  }
  for f in fforms {
    if let (Some(h), Some(n)) = (f.head().map(str::to_string), def_name(&f)) {
      have.insert((h, n), f);
    }
  }
  let mut thms = 0;
  for f in &req {
    let Some(h) = f.head() else { continue };
    let Some(n) = def_name(f) else { continue };
    if DEFS.contains(&h) {
      match have.get(&(h.to_string(), n.clone())) {
        None => problems.push(list(vec![sym("definition-missing"), sym(&n)])),
        Some(g) if g != f => problems.push(list(vec![sym("definition-differs"), sym(&n)])),
        _ => {}
      }
      continue;
    }
    if h != "defthm" {
      continue;
    }
    thms += 1;
    let Some(l) = f.as_list().filter(|l| l.len() >= 4) else {
      problems.push(list(vec![sym("malformed"), sym(&n)]));
      continue;
    };
    // the required statement, elaborated in FILE's scope under a fresh name
    let fresh = format!("required--{n}");
    let text = format!("(import {})\n(defthm {fresh} {} {} :rule-classes nil)\n", Sexp::str(&file_abs.to_string_lossy()), l[2], l[3]);
    let vpath = file_abs.with_file_name(format!(".require-{n}.provable"));
    let src = Virtual { path: vpath.clone(), text };
    let mut prog = Program::new();
    let r = prog.load_base().and_then(|_| prog.load_file(&vpath, &src));
    if let Err(e) = r {
      problems.push(list(vec![sym("not-stated"), sym(&n), sym(":error"), e.to_sexp()]));
      continue;
    }
    let found = prog.props.get(n.as_str()).filter(|p| !prog.files[p.file].base);
    match found {
      None => problems.push(list(vec![sym("missing"), sym(&n)])),
      Some(p) if statement(&prog, &n) != statement(&prog, &fresh) => {
        let src_of = |s: &Sexp| s.as_list().map(|l| list(l[2..4.min(l.len())].to_vec())).unwrap_or(s.clone());
        problems.push(list(vec![sym("differs"), sym(&n), sym(":required"), list(l[2..4].to_vec()), sym(":found"), src_of(&p.src)]));
      }
      _ => {}
    }
  }
  if thms == 0 {
    problems.push(list(vec![sym("no-theorems"), sym(&rname)]));
  }
  let ok = proven && problems.is_empty();
  done(problems, ok, print)
}

/// FILE system reads, but the one virtual file from memory.
struct Virtual {
  path: PathBuf,
  text: String,
}

impl Source for Virtual {
  fn read(&self, path: &Path) -> Option<String> { if path == self.path { Some(self.text.clone()) } else { FsSource.read(path) } }
}
