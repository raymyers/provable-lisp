//! The browser build (wasm32-unknown-unknown): plain C-ABI exports for the
//! editor's Web Worker (`apps/web/provable-wasm.js`), with no bindings generator.
//!
//! The files of a check come in one buffer, `name NUL text NUL name NUL text
//! ..`, the first being the file checked. Each output line (what `provable check`
//! prints) goes to the imported `provable.emit` as it is made. The proof is kept
//! for `provable_result`, and the worker checks it with mm0-c's own wasm build:
//! nothing here is trusted, as on the command line.

use crate::ask::Answer;
use crate::elab::{Program, Source};
use crate::gate::{gate_with, Checker, GateOptions};
use crate::syntax::{pretty, Error, Sexp};
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::Path;

#[link(wasm_import_module = "provable")]
unsafe extern "C" {
  #[link_name = "emit"]
  fn js_emit(ptr: *const u8, len: usize);
  #[link_name = "now_ms"]
  fn js_now_ms() -> f64;
}

pub fn now_ms() -> f64 { unsafe { js_now_ms() } }

/// The system allocator, counting the bytes in use (`provable_heap`: the
/// incremental test's check that a rollback frees what it cut).
struct Counting;
static LIVE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PEAK: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
fn grew(n: usize) {
  let now = LIVE.fetch_add(n, std::sync::atomic::Ordering::Relaxed) + n;
  PEAK.fetch_max(now, std::sync::atomic::Ordering::Relaxed);
}
unsafe impl std::alloc::GlobalAlloc for Counting {
  unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
    grew(l.size());
    unsafe { std::alloc::System.alloc(l) }
  }
  unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
    LIVE.fetch_sub(l.size(), std::sync::atomic::Ordering::Relaxed);
    unsafe { std::alloc::System.dealloc(p, l) }
  }
  unsafe fn realloc(&self, p: *mut u8, l: std::alloc::Layout, n: usize) -> *mut u8 {
    grew(n);
    LIVE.fetch_sub(l.size(), std::sync::atomic::Ordering::Relaxed);
    unsafe { std::alloc::System.realloc(p, l, n) }
  }
}
#[global_allocator]
static ALLOC: Counting = Counting;

/// The bytes the allocator has handed out and not taken back.
#[unsafe(no_mangle)]
pub extern "C" fn provable_heap() -> usize { LIVE.load(std::sync::atomic::Ordering::Relaxed) }

/// The most bytes in use since the last call (which starts a new count).
#[unsafe(no_mangle)]
pub extern "C" fn provable_heap_peak() -> usize { PEAK.swap(LIVE.load(std::sync::atomic::Ordering::Relaxed), std::sync::atomic::Ordering::Relaxed) }

fn emit(s: &str) { unsafe { js_emit(s.as_ptr(), s.len()) } }

thread_local! {
  /// The last check's proof: `.mmb` bytes and `.mm0` text.
  static RESULT: RefCell<(Vec<u8>, Vec<u8>)> = const { RefCell::new((vec![], vec![])) };
  /// The editor's incremental checker, kept between calls.
  static CHECKER: RefCell<Checker> = RefCell::new(Checker::new());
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

fn load(input: &[u8]) -> Result<(Program, usize, String), (Error, String)> { load_with(input, false) }

/// `tolerant`: a form in error is left out (a query runs on the rest of the file).
fn load_with(input: &[u8], tolerant: bool) -> Result<(Program, usize, String), (Error, String)> {
  let (main, table) = files(input);
  let mut prog = Program::new();
  prog.load_base().map_err(|e| (e, main.clone()))?;
  prog.tolerant = tolerant;
  let id = prog.load_file(Path::new(&main), &table).map_err(|e| (e, main.clone()))?;
  Ok((prog, id, main))
}

fn hook() {
  static ONCE: std::sync::Once = std::sync::Once::new();
  ONCE.call_once(|| std::panic::set_hook(Box::new(|p| emit(&pretty(&Sexp::list(vec![Sexp::sym("internal-error"), Sexp::str(&p.to_string())]))))));
}

/// A buffer of `n` bytes for the caller to fill.
#[unsafe(no_mangle)]
pub extern "C" fn provable_alloc(n: usize) -> *mut u8 {
  let mut v = Vec::<u8>::with_capacity(n.max(1));
  let p = v.as_mut_ptr();
  std::mem::forget(v);
  p
}

/// Free a buffer from `provable_alloc`.
///
/// # Safety
/// `p` and `n` must be from one `provable_alloc` call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_free(p: *mut u8, n: usize) { drop(unsafe { Vec::from_raw_parts(p, 0, n.max(1)) }) }

/// `provable check` on the files in `input` (see the module comment): 1 when
/// every item is proven. The proof is then `provable_result(0)` (`.mmb`) and
/// `provable_result(1)` (`.mm0`), for mm0-c.
///
/// # Safety
/// `input` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_check(input: *const u8, len: usize) -> u32 {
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

/// The incremental check (the editor's worker): take the files in `input`
/// after an edit, and return how many top-level forms are kept (checked
/// before and unchanged up to comments and layout). Then `provable_step` until
/// it returns 0, then `provable_finish`.
///
/// # Safety
/// `input` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_update(input: *const u8, len: usize) -> u32 {
  hook();
  let input = unsafe { std::slice::from_raw_parts(input, len) };
  let (main, table) = files(input);
  // (the last proof is the worker's now: free it before the next is built)
  RESULT.with(|r| *r.borrow_mut() = (vec![], vec![]));
  CHECKER.with(|c| c.borrow_mut().update(&main, &table)) as u32
}

/// The number of top-level forms of the last update's file (0: it did not load).
#[unsafe(no_mangle)]
pub extern "C" fn provable_units() -> u32 { CHECKER.with(|c| c.borrow().len()) as u32 }

/// Check the next top-level form: emit what it printed, then its gate lines.
/// 0 when every form is checked, else 1 + the number of gate lines.
#[unsafe(no_mangle)]
pub extern "C" fn provable_step() -> u32 {
  hook();
  let Some(out) = CHECKER.with(|c| c.borrow_mut().step()) else { return 0 };
  for x in out.printed.iter().chain(&out.status) {
    emit(&pretty(x));
  }
  1 + out.status.len() as u32
}

/// A kept form's output, as `provable_step` gave it when it was checked: emit
/// what form `k` printed, then its gate lines. 0 when `k` is not kept, else 1
/// + the number of gate lines. (The editor rebuilds the kept forms' results
/// from these after an update, rather than from what it showed before.)
#[unsafe(no_mangle)]
pub extern "C" fn provable_kept(k: u32) -> u32 {
  hook();
  CHECKER.with(|c| {
    let c = c.borrow();
    let Some(out) = c.kept().get(k as usize) else { return 0 };
    for x in out.printed.iter().chain(&out.status) {
      emit(&pretty(x));
    }
    1 + out.status.len() as u32
  })
}

/// After the last step: emit the gate's line (or the load error), keep the
/// proof for `provable_result`, and return 1 when every item is proven.
#[unsafe(no_mangle)]
pub extern "C" fn provable_finish() -> u32 {
  hook();
  let f = CHECKER.with(|c| c.borrow().finish());
  for x in &f.lines {
    emit(&pretty(x));
  }
  let (mmb, mm0) = f.proof.unwrap_or_default();
  RESULT.with(|r| *r.borrow_mut() = (mmb, mm0.into_bytes()));
  f.proven as u32
}

/// `provable ask` on the files in `input` and the query `q` (`(eval ..)`,
/// `(test ..)`, `(simp ..)`, `(rules f)`): each answer goes to `emit`.
///
/// # Safety
/// `input` and `q` must point to `len` and `qlen` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_ask(input: *const u8, len: usize, q: *const u8, qlen: usize) -> u32 {
  hook();
  let input = unsafe { std::slice::from_raw_parts(input, len) };
  let q = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(q, qlen) }).into_owned();
  let run = || -> Result<(), Error> {
    let (mut prog, id, _) = load_with(input, true).map_err(|(e, _)| e)?;
    for a in crate::ask::ask_text(&mut prog, id, &q)? {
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

/// The text in `input` in the syntax `to` (0: sexpr, 1: pythonic; ADR 0010),
/// in the canonical layout: emitted, and 1; or its reading error, and 0.
///
/// # Safety
/// `input` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_convert(input: *const u8, len: usize, to: u32) -> u32 {
  hook();
  let text = String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(input, len) }).into_owned();
  let to = if to == 1 { crate::doc::Syntax::Pythonic } else { crate::doc::Syntax::Sexpr };
  match crate::doc::convert(&text, "", to) {
    Ok(out) => {
      emit(&out);
      1
    }
    Err(e) => {
      emit(&pretty(&e.to_sexp()));
      0
    }
  }
}

/// The name in `name`/`len`.
unsafe fn name_of(name: *const u8, len: usize) -> String { String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(name, len) }).into_owned() }

/// The proof record of a theorem the incremental check proved (`steps.rs`):
/// emitted, and 1; 0 when no form checked so far proved it.
///
/// # Safety
/// `name` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_steps(name: *const u8, len: usize) -> u32 {
  hook();
  let n = unsafe { name_of(name, len) };
  match CHECKER.with(|c| c.borrow().steps_of(&n).map(pretty)) {
    Some(s) => {
      emit(&s);
      1
    }
    None => 0,
  }
}

/// The MM0 an item of a checked form added (`mm0view.rs`): emitted, and 1; 0
/// when no form checked so far has that name.
///
/// # Safety
/// `name` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_mm0(name: *const u8, len: usize) -> u32 {
  hook();
  let n = unsafe { name_of(name, len) };
  match CHECKER.with(|c| c.borrow().mm0_of(&n, crate::gate::MM0_PROOF_CAP)) {
    Some(s) => {
      emit(&s);
      1
    }
    None => 0,
  }
}

/// Where the last check's result `k` is (0: `.mmb`, 1: `.mm0`).
#[unsafe(no_mangle)]
pub extern "C" fn provable_result_ptr(k: u32) -> *const u8 { RESULT.with(|r| if k == 0 { r.borrow().0.as_ptr() } else { r.borrow().1.as_ptr() }) }

/// The length of the last check's result `k`.
#[unsafe(no_mangle)]
pub extern "C" fn provable_result_len(k: u32) -> usize { RESULT.with(|r| if k == 0 { r.borrow().0.len() } else { r.borrow().1.len() }) }

/// The editor's checker of suggestions (its second worker): check in the
/// full suggestion mode, so that a failed theorem keeps what its trials need.
#[unsafe(no_mangle)]
pub extern "C" fn provable_set_full(on: u32) { CHECKER.with(|c| c.borrow_mut().set_full(on == 1)) }

/// Move the checker to just after theorem `name`'s form: 0 when there, 1
/// after checking one more form (call again), 2 when there is no such theorem.
///
/// # Safety
/// `name` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_seek(name: *const u8, len: usize) -> u32 {
  hook();
  let n = unsafe { name_of(name, len) };
  match CHECKER.with(|c| c.borrow_mut().seek(&n)) {
    Some(true) => 0,
    Some(false) => 1,
    None => 2,
  }
}

/// Start the trials of theorem `name`'s suggestions, within `steps`
/// simplifier steps in all (0: the default): 1 + how many there are, or 0.
///
/// # Safety
/// `name` must point to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn provable_verify_begin(name: *const u8, len: usize, steps: u32) -> u32 {
  hook();
  let n = unsafe { name_of(name, len) };
  let mut b = crate::suggest::Budget::check();
  if steps > 0 {
    b.total = steps as usize;
  }
  CHECKER.with(|c| c.borrow_mut().verify_begin(&n, b)).map_or(0, |k| 1 + k as u32)
}

/// Run the next trial: emit the suggestion with what it found, and 1; 0 when done.
#[unsafe(no_mangle)]
pub extern "C" fn provable_verify_next() -> u32 {
  hook();
  match CHECKER.with(|c| c.borrow_mut().verify_next()) {
    Some(x) => {
      emit(&pretty(&x));
      1
    }
    None => 0,
  }
}

/// Emit the theorem's checkpoints with what the trials found.
#[unsafe(no_mangle)]
pub extern "C" fn provable_verify_end() -> u32 {
  hook();
  let cps = CHECKER.with(|c| c.borrow_mut().verify_end());
  for x in &cps {
    emit(&pretty(x));
  }
  cps.len() as u32
}

/// Base's source (`src/lib/base.provable`), emitted, for the editor's browser
/// of definitions.
#[unsafe(no_mangle)]
pub extern "C" fn provable_base() -> u32 {
  hook();
  emit(crate::elab::BASE_SOURCE);
  1
}

/// The error codes, one emitted line each: `CODE\tTITLE\tWHAT` (what
/// `provable explain CODE` prints first), for the editor's error chips.
#[unsafe(no_mangle)]
pub extern "C" fn provable_codes() -> u32 {
  hook();
  for (code, title, what, _, _) in crate::docs::CODES {
    emit(&format!("{code}\t{title}\t{what}"));
  }
  crate::docs::CODES.len() as u32
}
