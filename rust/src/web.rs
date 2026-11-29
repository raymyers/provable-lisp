//! The browser build (wasm32-unknown-unknown): plain C-ABI exports for the
//! editor's Web Worker (`web/canon-wasm.js`), with no bindings generator.
//!
//! The files of a check come in one buffer, `name NUL text NUL name NUL text
//! ..`, the first being the file checked. Each output line (what `canon check`
//! prints) goes to the imported `canon.emit` as it is made. The proof is kept
//! for `canon_result`, and the worker checks it with mm0-c's own wasm build:
//! nothing here is trusted, as on the command line.

use crate::ask::{ask, Answer};
use crate::elab::{Program, Source};
use crate::gate::{gate_with, GateOptions};
use crate::syntax::{pretty, read, CanonError, Sexp};
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::Path;

#[link(wasm_import_module = "canon")]
unsafe extern "C" {
  #[link_name = "emit"]
  fn js_emit(ptr: *const u8, len: usize);
  #[link_name = "now_ms"]
  fn js_now_ms() -> f64;
}

pub fn now_ms() -> f64 { unsafe { js_now_ms() } }

fn emit(s: &str) { unsafe { js_emit(s.as_ptr(), s.len()) } }

thread_local! {
  /// The last check's proof: `.mmb` bytes and `.mm0` text.
  static RESULT: RefCell<(Vec<u8>, Vec<u8>)> = const { RefCell::new((vec![], vec![])) };
}

/// Files by name: a path is looked up by its text, then by its file name.
struct Table(HashMap<String, String>);
impl Source for Table {
  fn read(&self, path: &Path) -> Option<String> {
    let full = path.to_string_lossy();
    let full = full.trim_start_matches('/');
    let base = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    self.0.get(full).or_else(|| self.0.get(&base)).cloned()
  }
}

fn files(input: &[u8]) -> (String, Table) {
  let text = String::from_utf8_lossy(input);
  let parts: Vec<&str> = text.split('\0').collect();
  let mut m = HashMap::new();
  let mut first = String::new();
  for c in parts.chunks(2) {
    if let [name, body] = c {
      if first.is_empty() {
        first = name.to_string();
      }
      m.insert(name.to_string(), body.to_string());
    }
  }
  (first, Table(m))
}

fn load(input: &[u8]) -> Result<(Program, usize, String), (CanonError, String)> {
  let (main, table) = files(input);
  let mut prog = Program::new();
  prog.load_base().map_err(|e| (e, main.clone()))?;
  let id = prog.load_file(Path::new(&main), &table).map_err(|e| (e, main.clone()))?;
  Ok((prog, id, main))
}

fn hook() {
  static ONCE: std::sync::Once = std::sync::Once::new();
  ONCE.call_once(|| std::panic::set_hook(Box::new(|p| emit(&pretty(&Sexp::list(vec![Sexp::sym("internal-error"), Sexp::str(&p.to_string())]))))));
}

/// A buffer of `n` bytes for the caller to fill.
#[unsafe(no_mangle)]
pub extern "C" fn canon_alloc(n: usize) -> *mut u8 {
  let mut v = Vec::<u8>::with_capacity(n.max(1));
  let p = v.as_mut_ptr();
  std::mem::forget(v);
  p
}

/// Free a buffer from `canon_alloc`.
///
/// # Safety
/// `p` and `n` must be from one `canon_alloc` call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn canon_free(p: *mut u8, n: usize) { drop(unsafe { Vec::from_raw_parts(p, 0, n.max(1)) }) }

/// `canon check` on the files in `input` (see the module comment): 1 when
/// every item is proven. The proof is then `canon_result(0)` (`.mmb`) and
/// `canon_result(1)` (`.mm0`), for mm0-c.
///
/// # Safety
/// `input` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn canon_check(input: *const u8, len: usize) -> u32 {
  hook();
  let input = unsafe { std::slice::from_raw_parts(input, len) };
  RESULT.with(|r| *r.borrow_mut() = (vec![], vec![]));
  let (prog, id, _) = match load(input) {
    Ok(x) => x,
    Err((e, main)) => {
      emit(&pretty(&e.to_sexp()));
      emit(&pretty(&Sexp::list(vec![Sexp::sym("gate"), Sexp::sym(&main), Sexp::sym("OPEN")])));
      return 0;
    }
  };
  let opts = GateOptions { session: true, ..GateOptions::default() };
  let r = gate_with(&prog, id, &opts, &mut |x| emit(&pretty(x)));
  if let Some((mmb, mm0)) = r.session {
    RESULT.with(|c| *c.borrow_mut() = (mmb, mm0.into_bytes()));
  }
  r.proven as u32
}

/// `canon ask` on the files in `input` and the query `q` (`(eval ..)`,
/// `(test ..)`, `(simp ..)`, `(rules f)`): each answer goes to `emit`.
///
/// # Safety
/// `input` and `q` must point to `len` and `qlen` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn canon_ask(input: *const u8, len: usize, q: *const u8, qlen: usize) -> u32 {
  hook();
  let input = unsafe { std::slice::from_raw_parts(input, len) };
  let q = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(q, qlen) }).into_owned();
  let run = || -> Result<(), CanonError> {
    let (mut prog, id, _) = load(input).map_err(|(e, _)| e)?;
    let q = read(&q, "query")?;
    if q.len() != 1 {
      return Err(CanonError::new("query", "E001", "a query is one form, such as (eval term)"));
    }
    for a in ask(&mut prog, id, &q[0])? {
      match a {
        Answer::Sexp(x) => emit(&pretty(&x)),
        Answer::Text(s) => emit(&s),
      }
    }
    Ok(())
  };
  match run() {
    Ok(()) => 1,
    Err(e) => {
      emit(&pretty(&e.to_sexp()));
      0
    }
  }
}

/// Where the last check's result `k` is (0: `.mmb`, 1: `.mm0`).
#[unsafe(no_mangle)]
pub extern "C" fn canon_result_ptr(k: u32) -> *const u8 { RESULT.with(|r| if k == 0 { r.borrow().0.as_ptr() } else { r.borrow().1.as_ptr() }) }

/// The length of the last check's result `k`.
#[unsafe(no_mangle)]
pub extern "C" fn canon_result_len(k: u32) -> usize { RESULT.with(|r| if k == 0 { r.borrow().0.len() } else { r.borrow().1.len() }) }
