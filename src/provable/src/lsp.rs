//! `provable lsp`: a language server over stdio, for editors (the Zed extension,
//! `apps/editors/zed`). It checks each open file as the editor's page does: one
//! incremental [`Checker`] per file (ADR 0005), so an edit checks again only
//! the forms from the first changed one, and what the forms before it printed
//! is kept. After each form it publishes:
//!
//! - errors and warnings, at their `:at` (or on the item's name);
//! - a false theorem, with its counterexample, and a theorem not proved, with
//!   its key checkpoint, on the theorem's name.
//!
//! Hovering a theorem's name shows how it was proved (its steps) or where it
//! is stuck (its checkpoints). A checkpoint's suggested lemmas are quick fixes
//! that add the lemma before the theorem; once a file is checked, and while
//! nothing else is to check, each failed theorem's suggestions are tried (as
//! the editor's second worker does, `Checker::verify_begin`), and the quick
//! fixes become those that make the theorem prove, then those that clear its
//! checkpoint.
//!
//! Every other name gets a hover (its signature, where it is defined, its
//! doc, and the theorems about a def), completion and go-to-definition, from
//! the names the file sees as `library.rs` reads them from the text: the
//! file's, its imports', Base's and the built-ins.
//!
//! Checking runs on one worker thread (a [`Checker`] holds `Rc`s and stays on
//! it); the main thread reads messages and answers from what the worker last
//! published, as plain data. A change that arrives while a file is being
//! checked stops that check after the current form.

use crate::elab::Source;
use crate::gate::{Checker, StepOutput};
use crate::library::{describe, in_comment_or_string, library, lookup, top_forms, word_at, Group, Node, Reader};
use crate::syntax::{pretty, Sexp};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// How long a file must stay unchanged before it is checked.
const DEBOUNCE: Duration = Duration::from_millis(200);

/// Run the server on stdin and stdout until `exit`; the process's exit code.
pub fn serve() -> u8 {
  let out: Out = Arc::new(Mutex::new(std::io::stdout()));
  let shared = Arc::new(Shared::default());
  let worker = {
    let (shared, out) = (shared.clone(), out.clone());
    std::thread::spawn(move || work(&shared, &out))
  };
  let stdin = std::io::stdin();
  let mut input = stdin.lock();
  let mut shut_down = false;
  while let Some(msg) = read_message(&mut input) {
    let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
    let id = msg.get("id").cloned();
    let params = msg.get("params").cloned().unwrap_or(Value::Null);
    match (method, id) {
      ("initialize", Some(id)) => {
        // (the marks are inlay hints: an editor that says it can ask for them again is told when they change)
        let refresh = params["capabilities"]["workspace"]["inlayHint"]["refreshSupport"].as_bool().unwrap_or(false);
        shared.refresh.store(refresh, std::sync::atomic::Ordering::Relaxed);
        reply(&out, id, capabilities())
      }
      // (an answer to a request of ours, the refresh: nothing to do)
      ("", _) => {}
      ("textDocument/inlayHint", Some(id)) => reply(&out, id, shared.inlay_hints(&params)),
      ("shutdown", Some(id)) => {
        shut_down = true;
        reply(&out, id, Value::Null);
      }
      ("exit", _) => break,
      ("textDocument/didOpen", _) => {
        let d = &params["textDocument"];
        let (Some(uri), Some(text)) = (d["uri"].as_str(), d["text"].as_str()) else { continue };
        shared.open(uri, text, d["version"].as_i64());
      }
      ("textDocument/didChange", _) => {
        let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
        // (full sync: the last change is the whole text)
        let text = params["contentChanges"].as_array().and_then(|c| c.last()).and_then(|c| c["text"].as_str());
        if let Some(text) = text {
          shared.change(uri, text, params["textDocument"]["version"].as_i64());
        }
      }
      // (a saved file may be imported by another open one: check those again)
      ("textDocument/didSave", _) => shared.recheck_all(),
      ("textDocument/didClose", _) => {
        let uri = params["textDocument"]["uri"].as_str().unwrap_or("").to_string();
        shared.close(&uri);
        notify(&out, "textDocument/publishDiagnostics", json!({ "uri": uri, "diagnostics": [] }));
      }
      ("textDocument/hover", Some(id)) => reply(&out, id, shared.hover(&params)),
      ("textDocument/codeAction", Some(id)) => reply(&out, id, shared.code_actions(&params)),
      ("textDocument/completion", Some(id)) => reply(&out, id, shared.completion(&params)),
      ("textDocument/definition", Some(id)) => reply(&out, id, shared.definition(&params)),
      (_, Some(id)) => {
        let e = json!({ "jsonrpc": "2.0", "id": id, "error": { "code": -32601, "message": format!("provable lsp: no method {method}") } });
        send(&out, &e);
      }
      _ => {}
    }
  }
  shared.stop();
  let _ = worker.join();
  if shut_down { 0 } else { 1 }
}

fn capabilities() -> Value {
  json!({
    "capabilities": {
      "textDocumentSync": { "openClose": true, "change": 1, "save": { "includeText": false } },
      "hoverProvider": true,
      "codeActionProvider": { "codeActionKinds": ["quickfix"] },
      "completionProvider": {},
      "definitionProvider": true,
      "inlayHintProvider": true,
    },
    "serverInfo": { "name": "provable", "version": env!("CARGO_PKG_VERSION") },
  })
}

// ---------------------------------------------------------------------------
// transport

type Out = Arc<Mutex<std::io::Stdout>>;

/// One message: `Content-Length` headers, a blank line, a JSON body. None at
/// the end of the input.
fn read_message(r: &mut impl BufRead) -> Option<Value> {
  loop {
    let mut len = None;
    loop {
      let mut line = String::new();
      if r.read_line(&mut line).ok()? == 0 {
        return None;
      }
      let line = line.trim_end();
      if line.is_empty() {
        break;
      }
      if let Some((k, v)) = line.split_once(':')
        && k.eq_ignore_ascii_case("content-length")
      {
        len = v.trim().parse::<usize>().ok();
      }
    }
    let Some(len) = len else { continue };
    let mut body = vec![0; len];
    r.read_exact(&mut body).ok()?;
    if let Ok(v) = serde_json::from_slice(&body) {
      return Some(v);
    }
  }
}

fn send(out: &Out, v: &Value) {
  let body = v.to_string();
  let mut o = out.lock().unwrap();
  let _ = write!(o, "Content-Length: {}\r\n\r\n{body}", body.len());
  let _ = o.flush();
}

fn reply(out: &Out, id: Value, result: Value) { send(out, &json!({ "jsonrpc": "2.0", "id": id, "result": result })) }

fn notify(out: &Out, method: &str, params: Value) { send(out, &json!({ "jsonrpc": "2.0", "method": method, "params": params })) }

// ---------------------------------------------------------------------------
// documents, shared between the reader and the worker

#[derive(Default)]
struct Shared {
  state: Mutex<State>,
  wake: Condvar,
  /// Whether the editor takes `workspace/inlayHint/refresh`.
  refresh: std::sync::atomic::AtomicBool,
}

#[derive(Default)]
struct State {
  docs: HashMap<String, Doc>,
  /// Files to check, oldest change first.
  queue: VecDeque<String>,
  /// Files closed since the worker last looked: their checkers go.
  closed: Vec<String>,
  /// What the worker last found in each file, for hovers and quick fixes.
  reports: HashMap<String, Report>,
  stop: bool,
}

struct Doc {
  path: PathBuf,
  text: String,
  version: Option<i64>,
  changed: Instant,
}

impl Shared {
  fn open(&self, uri: &str, text: &str, version: Option<i64>) {
    let mut s = self.state.lock().unwrap();
    s.docs.insert(uri.to_string(), Doc { path: uri_path(uri), text: text.to_string(), version, changed: Instant::now() });
    s.closed.retain(|u| u != uri);
    enqueue(&mut s, uri);
    self.wake.notify_all();
  }

  fn change(&self, uri: &str, text: &str, version: Option<i64>) {
    let mut s = self.state.lock().unwrap();
    let Some(d) = s.docs.get_mut(uri) else { return };
    d.text = text.to_string();
    d.version = version;
    d.changed = Instant::now();
    enqueue(&mut s, uri);
    self.wake.notify_all();
  }

  fn recheck_all(&self) {
    let mut s = self.state.lock().unwrap();
    let uris: Vec<String> = s.docs.keys().cloned().collect();
    for u in uris {
      enqueue(&mut s, &u);
    }
    self.wake.notify_all();
  }

  fn close(&self, uri: &str) {
    let mut s = self.state.lock().unwrap();
    s.docs.remove(uri);
    s.reports.remove(uri);
    s.queue.retain(|u| u != uri);
    s.closed.push(uri.to_string());
    self.wake.notify_all();
  }

  fn stop(&self) {
    self.state.lock().unwrap().stop = true;
    self.wake.notify_all();
  }

  fn hover(&self, params: &Value) -> Value {
    let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
    let Some((text, path, read)) = self.snapshot(uri) else { return Value::Null };
    let lines = Lines::new(&text);
    let Some(at) = lines.offset(&params["position"]) else { return Value::Null };
    // a theorem's name: how it was proved, or where it is stuck (while the
    // text is the one the worker checked)
    {
      let s = self.state.lock().unwrap();
      if let Some(r) = s.reports.get(uri).filter(|r| r.lines.text == text)
        && let Some(h) = r.hovers.iter().find(|h| h.range.0 <= at && at <= h.range.1)
      {
        return json!({ "contents": { "kind": "markdown", "value": h.text }, "range": r.lines.range(h.range) });
      }
    }
    // any other name: what it is
    if in_comment_or_string(&text, at) {
      return Value::Null;
    }
    let Some((word, range)) = word_at(&text, at) else { return Value::Null };
    let entries = library(&text, &path, &read);
    match lookup(&entries, word) {
      Some(e) => json!({ "contents": { "kind": "markdown", "value": describe(e, &entries) }, "range": lines.range(range) }),
      None => Value::Null,
    }
  }

  /// Completion: every name the file sees, its own first.
  fn completion(&self, params: &Value) -> Value {
    let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
    let Some((text, path, read)) = self.snapshot(uri) else { return json!([]) };
    if Lines::new(&text).offset(&params["position"]).is_some_and(|at| in_comment_or_string(&text, at)) {
      return json!([]);
    }
    let entries = library(&text, &path, &read);
    let mut seen = HashSet::new();
    let items: Vec<Value> = entries
      .iter()
      .filter(|e| seen.insert(e.name.clone()))
      .map(|e| {
        let rank = match e.group {
          Group::File => 0,
          Group::Import(_) => 1,
          Group::Base => 2,
          Group::Builtin => 3,
        };
        let detail = if e.sig.chars().count() > 60 { format!("{}…", e.sig.chars().take(59).collect::<String>()) } else { e.sig.clone() };
        json!({
          "label": e.name,
          "kind": completion_kind(&e.kind),
          "detail": detail,
          "documentation": { "kind": "markdown", "value": describe(e, &entries) },
          "sortText": format!("{rank}{}", e.name),
        })
      })
      .collect();
    json!(items)
  }

  /// Go to definition: the name's place in the file or a file it imports.
  fn definition(&self, params: &Value) -> Value {
    let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
    let Some((text, path, read)) = self.snapshot(uri) else { return Value::Null };
    let Some(at) = Lines::new(&text).offset(&params["position"]) else { return Value::Null };
    let Some((word, _)) = word_at(&text, at) else { return Value::Null };
    let entries = library(&text, &path, &read);
    let Some(e) = lookup(&entries, word) else { return Value::Null };
    let (Some(r), Some((target, t))) = (e.at, match &e.group {
      Group::File => Some((uri.to_string(), text.clone())),
      Group::Import(p) => read(p).map(|t| (path_uri(p), t)),
      _ => None,
    }) else {
      return Value::Null;
    };
    json!({ "uri": target, "range": Lines::new(&t).range(r) })
  }

  /// A file's text and path, and a reader of the files it may import (the
  /// open files' texts, then the disk).
  #[allow(clippy::type_complexity)]
  fn snapshot(&self, uri: &str) -> Option<(String, PathBuf, Box<dyn Fn(&Path) -> Option<String>>)> {
    let s = self.state.lock().unwrap();
    let d = s.docs.get(uri)?;
    let open: HashMap<PathBuf, String> = s.docs.values().map(|d| (d.path.clone(), d.text.clone())).collect();
    Some((d.text.clone(), d.path.clone(), Box::new(move |p: &Path| open.get(p).cloned().or_else(|| std::fs::read_to_string(p).ok()))))
  }

  /// Each form's mark, as an inlay hint at the end of the form's first line.
  fn inlay_hints(&self, params: &Value) -> Value {
    let s = self.state.lock().unwrap();
    let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
    let Some(r) = s.reports.get(uri) else { return json!([]) };
    let from = r.lines.offset(&params["range"]["start"]).unwrap_or(0);
    let to = r.lines.offset(&params["range"]["end"]).unwrap_or(usize::MAX);
    let hints: Vec<Value> = r.marks.iter().filter(|m| from <= m.at && m.at <= to).map(|m| json!({ "position": r.lines.position(m.at), "label": m.label, "paddingLeft": true, "tooltip": m.tip })).collect();
    json!(hints)
  }

  fn code_actions(&self, params: &Value) -> Value {
    let s = self.state.lock().unwrap();
    let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
    let Some(r) = s.reports.get(uri) else { return json!([]) };
    let (Some(from), Some(to)) = (r.lines.offset(&params["range"]["start"]), r.lines.offset(&params["range"]["end"])) else { return json!([]) };
    let acts: Vec<Value> = r
      .fixes
      .iter()
      .filter(|f| f.range.0 <= to && from <= f.range.1)
      .map(|f| {
        let at = r.lines.position(f.insert_at);
        json!({
          "title": f.title,
          "kind": "quickfix",
          "edit": { "changes": { uri: [{ "range": { "start": at, "end": at }, "newText": f.text }] } },
        })
      })
      .collect();
    json!(acts)
  }
}

fn enqueue(s: &mut State, uri: &str) {
  if !s.queue.iter().any(|u| u == uri) {
    s.queue.push_back(uri.to_string());
  }
}

/// The LSP kind of a completion of a name of `kind`.
fn completion_kind(kind: &str) -> u8 {
  match kind {
    "function" => 3,
    "method" => 2,
    "constructor" => 4,
    "type" | "alias" => 22,
    "interface" => 8,
    "impl" => 9,
    "theorem" => 18,
    "constant" => 21,
    "operator" => 24,
    _ => 14,
  }
}

/// The `file://` URI of a path (percent-encoding what a URI path cannot hold).
fn path_uri(p: &Path) -> String {
  let mut u = String::from("file://");
  for b in p.to_string_lossy().bytes() {
    if b.is_ascii_alphanumeric() || b"/-_.~".contains(&b) {
      u.push(b as char);
    } else {
      u.push_str(&format!("%{b:02X}"));
    }
  }
  u
}

/// The path of a `file://` URI (percent-decoded).
fn uri_path(uri: &str) -> PathBuf {
  let p = uri.strip_prefix("file://").unwrap_or(uri);
  let b = p.as_bytes();
  let mut out = Vec::with_capacity(b.len());
  let mut i = 0;
  while i < b.len() {
    if b[i] == b'%'
      && i + 2 < b.len()
      && let Ok(x) = u8::from_str_radix(&p[i + 1..i + 3], 16)
    {
      out.push(x);
      i += 3;
      continue;
    }
    out.push(b[i]);
    i += 1;
  }
  PathBuf::from(String::from_utf8_lossy(&out).into_owned())
}

/// The open files' texts, then the disk.
struct Overlay(HashMap<PathBuf, String>);
impl Source for Overlay {
  fn read(&self, path: &Path) -> Option<String> { self.0.get(path).cloned().or_else(|| std::fs::read_to_string(path).ok()) }
}

// ---------------------------------------------------------------------------
// the worker

/// What the worker does next.
enum Job {
  /// Check a file (uri, path, text, version) against the open files.
  Check(String, PathBuf, String, Option<i64>, Overlay),
  /// Try the suggestions of a checked file's failed theorems.
  Trials(String, Overlay),
  Stop,
}

/// A file's last finished check.
struct Last {
  path: PathBuf,
  text: String,
  version: Option<i64>,
  finish: Vec<Sexp>,
  /// Each failed theorem's suggestions as tried (`Item::checked`).
  tried: HashMap<String, Vec<Sexp>>,
}

fn work(shared: &Shared, out: &Out) {
  let mut checkers: HashMap<String, Checker> = HashMap::new();
  // (the suggestions' trials run on checkers of their own, in the full
  // suggestion mode, as the editor's second worker does)
  let mut trial_checkers: HashMap<String, Checker> = HashMap::new();
  let mut last: HashMap<String, Last> = HashMap::new();
  let mut to_try: Vec<String> = vec![];
  loop {
    let job = {
      let mut s = shared.state.lock().unwrap();
      loop {
        if s.stop {
          break Job::Stop;
        }
        for u in std::mem::take(&mut s.closed) {
          checkers.remove(&u);
          trial_checkers.remove(&u);
          last.remove(&u);
          to_try.retain(|x| *x != u);
        }
        let overlay = |s: &State| Overlay(s.docs.values().map(|d| (d.path.clone(), d.text.clone())).collect());
        // the next file to check, once it has stayed unchanged for DEBOUNCE
        if let Some(uri) = s.queue.front().cloned() {
          let Some(d) = s.docs.get(&uri) else {
            s.queue.pop_front();
            continue;
          };
          let wait = DEBOUNCE.saturating_sub(d.changed.elapsed());
          if !wait.is_zero() {
            s = shared.wake.wait_timeout(s, wait).unwrap().0;
            continue;
          }
          let (path, text, version) = (d.path.clone(), d.text.clone(), d.version);
          s.queue.pop_front();
          break Job::Check(uri, path, text, version, overlay(&s));
        }
        // with nothing to check: the trials
        if let Some(uri) = to_try.first().cloned() {
          break Job::Trials(uri, overlay(&s));
        }
        s = shared.wake.wait(s).unwrap();
      }
    };
    let busy = || {
      let s = shared.state.lock().unwrap();
      s.stop || !s.queue.is_empty()
    };
    match job {
      Job::Stop => return,
      Job::Check(uri, path, text, version, overlay) => {
        to_try.retain(|x| *x != uri);
        last.remove(&uri);
        // (Checker::new, not the default: it records the proof steps that hovers show)
        #[allow(clippy::unwrap_or_default)]
        let checker = checkers.entry(uri.clone()).or_insert_with(Checker::new);
        checker.update(&path.to_string_lossy(), &overlay);
        let newer = || shared.state.lock().unwrap().queue.iter().any(|u| *u == uri);
        let mut done = true;
        // (at once: what is kept from before the edit is marked, the rest is waiting)
        publish(shared, out, &uri, checker, &path, &text, version, None, &HashMap::new());
        while checker.step().is_some() {
          if newer() {
            done = false;
            break;
          }
          publish(shared, out, &uri, checker, &path, &text, version, None, &HashMap::new());
        }
        if done {
          let finish = checker.finish().lines;
          publish(shared, out, &uri, checker, &path, &text, version, Some(&finish), &HashMap::new());
          last.insert(uri.clone(), Last { path, text, version, finish, tried: HashMap::new() });
          to_try.push(uri);
        }
      }
      Job::Trials(uri, overlay) => {
        let (Some(checker), Some(l)) = (checkers.get(&uri), last.get_mut(&uri)) else {
          to_try.retain(|x| *x != uri);
          continue;
        };
        let pending: Vec<String> = failed_with_suggestions(checker).into_iter().filter(|n| !l.tried.contains_key(n)).collect();
        let tc = trial_checkers.entry(uri.clone()).or_insert_with(|| {
          let mut c = Checker::new();
          c.set_full(true);
          c
        });
        if !pending.is_empty() {
          tc.update(&l.path.to_string_lossy(), &overlay);
        }
        let mut stopped = false;
        'names: for name in pending {
          // to just after the theorem, then each trial: stopping at an edit
          loop {
            if busy() {
              stopped = true;
              break 'names;
            }
            match tc.seek(&name) {
              Some(true) => break,
              Some(false) => continue,
              None => {
                l.tried.insert(name.clone(), vec![]);
                continue 'names;
              }
            }
          }
          if tc.verify_begin(&name, crate::suggest::Budget::check()).is_none() {
            l.tried.insert(name.clone(), vec![]);
            continue;
          }
          let mut items = vec![];
          loop {
            if busy() {
              tc.verify_end();
              stopped = true;
              break 'names;
            }
            match tc.verify_next() {
              Some(it) => items.push(it),
              None => break,
            }
          }
          tc.verify_end();
          l.tried.insert(name, items);
          publish(shared, out, &uri, checker, &l.path, &l.text, l.version, Some(&l.finish), &l.tried);
        }
        if !stopped {
          to_try.retain(|x| *x != uri);
        }
      }
    }
  }
}

/// The theorems of a checked file that failed with suggested lemmas.
fn failed_with_suggestions(checker: &Checker) -> Vec<String> {
  let mut out = vec![];
  for o in checker.kept() {
    for l in &o.printed {
      let Some(v) = l.as_list() else { continue };
      if l.head() != Some("checkpoint") || key(v, ":suggest").and_then(Sexp::as_list).is_none_or(<[Sexp]>::is_empty) {
        continue;
      }
      if let Some(n) = v.get(1).and_then(Sexp::as_sym)
        && !out.iter().any(|x: &String| x == n)
      {
        out.push(n.to_string());
      }
    }
  }
  out
}

/// Publish what `checker` has found in a file, and keep it for hovers and quick fixes.
#[allow(clippy::too_many_arguments)]
fn publish(shared: &Shared, out: &Out, uri: &str, checker: &Checker, path: &Path, text: &str, version: Option<i64>, finish: Option<&[Sexp]>, tried: &HashMap<String, Vec<Sexp>>) {
  let lines = Lines::new(text);
  let r = report(checker, &top_forms(text), text, &lines, path, finish, tried);
  notify(out, "textDocument/publishDiagnostics", json!({ "uri": uri, "version": version, "diagnostics": r.diagnostics }));
  let marks = marks(checker, &top_forms(text), text, finish.is_some());
  let changed = {
    let mut s = shared.state.lock().unwrap();
    let changed = s.reports.get(uri).is_none_or(|old| old.marks != marks);
    s.reports.insert(uri.to_string(), Report { lines, hovers: r.hovers, fixes: r.fixes, marks });
    changed
  };
  if changed && shared.refresh.load(std::sync::atomic::Ordering::Relaxed) {
    send(out, &json!({ "jsonrpc": "2.0", "id": "provable/marks", "method": "workspace/inlayHint/refresh" }));
  }
}

/// A form's mark: where (a byte offset, the end of the form's first line), what it shows, and its tooltip.
#[derive(PartialEq)]
struct Mark {
  at: usize,
  label: String,
  tip: String,
}

/// The mark of each form of the file, as the web editor's gutter has them:
/// accepted, not accepted, being checked, or waiting (none for a form left
/// unchecked at the end, after a load error).
fn marks(checker: &Checker, forms: &[Node], text: &str, finished: bool) -> Vec<Mark> {
  let start = checker.main_start();
  let kept = checker.kept();
  let mut out = vec![];
  for (k, form) in forms.iter().enumerate() {
    let at = text[form.start..form.end].find('\n').map_or(form.end, |i| form.start + i);
    let (label, tip) = match kept.get(start + k) {
      Some(o) => unit_mark(o, form, text),
      None if finished => continue,
      None if start + k == kept.len() => ("… checking".to_string(), "provable is checking this form".to_string()),
      None => ("·".to_string(), "not checked yet: provable checks the forms in order".to_string()),
    };
    out.push(Mark { at, label, tip });
  }
  out
}

fn unit_mark(o: &StepOutput, form: &Node, text: &str) -> (String, String) {
  let name_of = |l: &Sexp| l.as_list().and_then(|v| v.get(1)).and_then(Sexp::as_sym).unwrap_or("").to_string();
  if o.printed.iter().any(|l| l.head() == Some("error")) {
    return ("✗ error".into(), "not accepted: see the error".into());
  }
  let mut waits = None;
  let mut passed = false;
  for l in &o.status {
    let code = l.as_list().and_then(|v| key(v, ":code")).and_then(Sexp::as_sym);
    match l.head() {
      Some("proven") => {}
      Some("passed") => passed = true,
      Some("false") => return ("✗ false".into(), format!("{} is false: a counterexample is on its name", name_of(l))),
      Some("blocked") => waits = Some(name_of(l)),
      _ if code == Some("E030") => return ("✗ measure not proved".into(), format!("{}: a recursive call's measure is not proved to decrease", name_of(l))),
      _ => return ("✗ not proved".into(), format!("{} is not proved: its checkpoint is on its name", name_of(l))),
    }
  }
  if let Some(n) = waits {
    return ("– waits".into(), format!("{n} waits on an item before it that is not proved"));
  }
  let thm = form.items(text).first().is_some_and(|(h, ..)| h == "defthm");
  let warn = o.printed.iter().any(|l| l.head() == Some("warning"));
  if passed {
    return ("✓ passed".into(), "the test passed (it is run, not proved)".into());
  }
  match (thm, warn) {
    (true, false) => ("✓ proved".into(), "proved, in the logic's proof file".into()),
    (true, true) => ("✓ proved, with a warning".into(), "proved; see the warning".into()),
    (false, false) => ("✓".into(), "accepted".into()),
    (false, true) => ("✓ with a warning".into(), "accepted; see the warning".into()),
  }
}

// ---------------------------------------------------------------------------
// reports

/// What the worker found in a file, for the reader's hovers and quick fixes.
struct Report {
  lines: Lines,
  hovers: Vec<Hover>,
  fixes: Vec<Fix>,
  marks: Vec<Mark>,
}

/// A hover: a byte range of the text, and markdown.
struct Hover {
  range: (usize, usize),
  text: String,
}

/// A quick fix on a byte range: insert `text` at `insert_at`.
struct Fix {
  range: (usize, usize),
  title: String,
  insert_at: usize,
  text: String,
}

struct Found {
  diagnostics: Vec<Value>,
  hovers: Vec<Hover>,
  fixes: Vec<Fix>,
}

/// The diagnostics, hovers and quick fixes of what `checker` has checked so
/// far; `finish`, the end's lines, when every form is checked (a load error).
fn report(checker: &Checker, forms: &[Node], text: &str, lines: &Lines, path: &Path, finish: Option<&[Sexp]>, tried: &HashMap<String, Vec<Sexp>>) -> Found {
  let mut f = Found { diagnostics: vec![], hovers: vec![], fixes: vec![] };
  let file_name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
  // (the units of the files it imports come first: what they found is theirs)
  let start = checker.main_start();
  for (k, out) in checker.kept().iter().enumerate().skip(start) {
    let Some(form) = forms.get(k - start) else { break };
    unit_report(&mut f, checker, out, form, text, lines, &file_name, tried);
  }
  for l in finish.unwrap_or(&[]) {
    if l.head() == Some("error") {
      let (range, where_) = at_range(l, text, lines, &file_name);
      let range = range.unwrap_or_else(|| forms.first().and_then(|n| n.name(text)).unwrap_or((0, 0)));
      f.diagnostics.push(diagnostic(lines, range, 1, l, &message_of(l, where_)));
    }
  }
  f
}

#[allow(clippy::too_many_arguments)]
fn unit_report(f: &mut Found, checker: &Checker, out: &StepOutput, form: &Node, text: &str, lines: &Lines, file_name: &str, tried: &HashMap<String, Vec<Sexp>>) {
  // the checkpoints of each theorem, in order
  let mut checkpoints: HashMap<&str, Vec<&Sexp>> = HashMap::new();
  for l in &out.printed {
    if l.head() == Some("checkpoint")
      && let Some(n) = l.as_list().and_then(|v| v.get(1)).and_then(Sexp::as_sym)
    {
      checkpoints.entry(n).or_default().push(l);
    }
  }
  let name_range = |name: &str| form.name_of(text, name).or_else(|| form.name(text)).unwrap_or((form.start, form.start + 1));
  for l in &out.printed {
    let sev = match l.head() {
      Some("error") => 1,
      Some("warning") => 2,
      _ => continue,
    };
    let name = l.as_list().and_then(|v| v.get(1)).and_then(Sexp::as_sym).unwrap_or("");
    let (range, where_) = at_range(l, text, lines, file_name);
    let range = range.unwrap_or_else(|| name_range(name));
    f.diagnostics.push(diagnostic(lines, range, sev, l, &message_of(l, where_)));
  }
  for l in &out.status {
    let Some(v) = l.as_list() else { continue };
    let (Some(head), Some(name)) = (l.head(), v.get(1).and_then(Sexp::as_sym)) else { continue };
    if head == "proven" || head == "passed" {
      continue;
    }
    let range = name_range(name);
    let mut msg = match head {
      "false" => {
        let cex = key(v, ":counterexample").and_then(Sexp::as_list).unwrap_or(&[]);
        let binds: Vec<String> = cex.iter().filter_map(|b| b.as_list()).filter(|b| b.len() == 2).map(|b| format!("{} = {}", show_flat(&b[0]), show_flat(&b[1]))).collect();
        if let (Some(l), Some(r)) = (key(v, ":left"), key(v, ":right")) {
          format!("{name} is false: the left side is {}, the right side is {}", show_flat(l), show_flat(r))
        } else if binds.is_empty() {
          format!("{name} is false")
        } else { format!("{name} is false, for {}", binds.join(", ")) }
      }
      _ => {
        let code = key(v, ":code").and_then(Sexp::as_sym);
        match (code, checkpoints.get(name).and_then(|c| c.last())) {
          (Some("E030"), _) => format!("{name}: its measure is not proved to decrease (E030)"),
          (_, Some(cp)) => stuck_message(name, cp),
          _ => format!("{name} is not proved{}", code.map(|c| format!(" ({c})")).unwrap_or_default()),
        }
      }
    };
    if let Some(items) = tried.get(name) {
      let n = items.iter().filter(|it| lemma_of(it).is_some() && it.as_list().and_then(|v| key(v, ":checked")).and_then(Sexp::as_list).is_some_and(|c| c.iter().any(|x| x.is_sym("makes-theorem-prove")))).count();
      msg.push_str(&match n {
        0 => "\nno suggested lemma makes it prove".to_string(),
        1 => "\n1 suggested lemma makes it prove (quick fix)".to_string(),
        n => format!("\n{n} suggested lemmas make it prove (quick fixes)"),
      });
    }
    f.diagnostics.push(diagnostic(lines, range, 1, l, &msg));
    // quick fixes: a suggested lemma added before the theorem, those the
    // trials found to make it prove first (and of those, the ones that prove); until the trials are done, the
    // checkpoints' suggestions as they are (tested on examples only)
    match tried.get(name) {
      Some(items) => {
        let mut ranked = vec![];
        for it in items {
          let Some(iv) = it.as_list() else { continue };
          let (Some(thm), Some(c)) = (lemma_of(it), key(iv, ":checked").and_then(Sexp::as_list)) else { continue };
          let has = |w: &str| c.iter().any(|x| x.is_sym(w));
          // (a lemma that proves comes first: one that needs a proof of its own moves the problem)
          let rank = if has("makes-theorem-prove") { 0 } else if has("clears-checkpoint") { 2 } else { continue } + usize::from(!has("proves"));
          let lemma = thm.as_list().and_then(|t| t.get(1)).and_then(Sexp::as_sym).unwrap_or("lemma");
          let effect = if rank < 2 { format!("makes {name} prove") } else { "clears the checkpoint".to_string() };
          let own = if has("proves") { ", and proves" } else if has("needs-proof") { ", but needs a proof itself" } else { "" };
          ranked.push((rank, Fix { range, title: format!("Add lemma {lemma}: {effect}{own}"), insert_at: form.start, text: format!("{}\n\n", pretty(thm)) }));
        }
        ranked.sort_by_key(|(r, _)| *r);
        f.fixes.extend(ranked.into_iter().map(|(_, x)| x));
      }
      None => {
        let mut seen = vec![];
        for cp in checkpoints.get(name).into_iter().flatten() {
          for s in key(cp.as_list().unwrap(), ":suggest").and_then(Sexp::as_list).unwrap_or(&[]) {
            let Some(thm) = lemma_of(s) else { continue };
            let lemma = thm.as_list().and_then(|t| t.get(1)).and_then(Sexp::as_sym).unwrap_or("lemma");
            if seen.contains(&lemma) {
              continue;
            }
            seen.push(lemma);
            f.fixes.push(Fix { range, title: format!("Add lemma {lemma} (suggested; not tried yet)"), insert_at: form.start, text: format!("{}\n\n", pretty(thm)) });
          }
        }
      }
    }
  }
  // hovers: each theorem's name, with its steps or its checkpoints
  for (head, name, range) in form.items(text) {
    if head != "defthm" {
      continue;
    }
    let failed = out.status.iter().any(|l| l.as_list().and_then(|v| v.get(1)).and_then(Sexp::as_sym) == Some(name.as_str()) && l.head() != Some("proven"));
    let text = if failed {
      match checkpoints.get(name.as_str()) {
        Some(cps) => format!("**{name}** is not proved. Its checkpoints:\n\n```lisp\n{}\n```", cps.iter().map(|c| pretty(c)).collect::<Vec<_>>().join("\n")),
        None => continue,
      }
    } else {
      match checker.steps_of(&name) {
        Some(s) => format!("**{name}** is proved:\n\n```lisp\n{}\n```", clip_lines(&pretty(s), 80)),
        None => format!("**{name}** is proved."),
      }
    };
    f.hovers.push(Hover { range, text });
  }
}

/// The `(defthm ..)` of a suggestion `(lemma (defthm ..) ..)`.
fn lemma_of(s: &Sexp) -> Option<&Sexp> {
  let v = s.as_list()?;
  if v.first()?.is_sym("lemma") { v.get(1) } else { None }
}

/// `name` is stuck at checkpoint `cp`: its goal, and what it is waiting on.
fn stuck_message(name: &str, cp: &Sexp) -> String {
  let v = cp.as_list().unwrap();
  let goal_name = key(v, ":goal-name").map(|g| match g {
    Sexp::Str(s) => s.to_string(),
    g => show_flat(g),
  });
  let mut m = format!("{name} is not proved: stuck at {}", goal_name.as_deref().unwrap_or("a goal"));
  if let Some(hyps) = key(v, ":hyps").and_then(Sexp::as_list).filter(|h| !h.is_empty()) {
    m.push_str(&format!("\n  given {}", hyps.iter().map(show_flat).collect::<Vec<_>>().join(", ")));
  }
  if let Some(g) = key(v, ":goal") {
    m.push_str(&format!("\n  goal {}", show_flat(g)));
  }
  if let Some(sug) = key(v, ":suggest").and_then(Sexp::as_list).filter(|s| !s.is_empty()) {
    m.push_str(&format!("\n{} suggested lemma{} (quick fix; hover the name for the checkpoints)", sug.len(), if sug.len() == 1 { "" } else { "s" }));
  }
  m
}

/// An error's or warning's message: its text, and where in another file.
fn message_of(l: &Sexp, where_: Option<String>) -> String {
  let v = l.as_list().unwrap();
  let msg = v.iter().find_map(|x| match x {
    Sexp::Str(s) => Some(s.to_string()),
    _ => None,
  });
  let mut m = msg.unwrap_or_else(|| show_flat(l));
  if let Some(w) = where_ {
    m = format!("{w}: {m}");
  }
  m
}

fn diagnostic(lines: &Lines, range: (usize, usize), severity: u8, l: &Sexp, message: &str) -> Value {
  let mut d = json!({ "range": lines.range(range), "severity": severity, "source": "provable", "message": message });
  if let Some(c) = l.as_list().and_then(|v| key(v, ":code")).and_then(Sexp::as_sym) {
    d["code"] = json!(c);
  }
  d
}

/// The value after `:k` in a printed line.
fn key<'a>(v: &'a [Sexp], k: &str) -> Option<&'a Sexp> { v.iter().position(|x| x.is_sym(k)).and_then(|i| v.get(i + 1)) }

/// A line's `:at`: a byte range of `text` (the token or form there), or, for
/// a place in another file, that place in words.
fn at_range(l: &Sexp, text: &str, lines: &Lines, file_name: &str) -> (Option<(usize, usize)>, Option<String>) {
  let Some(at) = l.as_list().and_then(|v| key(v, ":at")).and_then(Sexp::as_list) else { return (None, None) };
  let num = |x: &Sexp| match x {
    Sexp::Num(n) => n.to_string().parse::<usize>().ok(),
    _ => None,
  };
  match at {
    [Sexp::Str(f), line, col] if !f.ends_with(file_name) || file_name.is_empty() => (None, Some(format!("{f}:{}:{}", show_flat(line), show_flat(col)))),
    [line, col] | [_, line, col] => match (num(line), num(col)) {
      (Some(line), Some(col)) => {
        let start = lines.char_offset(line, col, text);
        (Some((start, token_end(text, start))), None)
      }
      _ => (None, None),
    },
    _ => (None, None),
  }
}

/// The end of the token or form starting at `start`.
fn token_end(text: &str, start: usize) -> usize {
  let b = text.as_bytes();
  if start >= b.len() {
    return start;
  }
  match b[start] {
    b'(' => {
      let mut r = Reader { s: text, i: start };
      r.form().map_or(start + 1, |n| n.end)
    }
    b'"' => {
      let mut i = start + 1;
      while i < b.len() && b[i] != b'"' {
        i += if b[i] == b'\\' { 2 } else { 1 };
      }
      (i + 1).min(b.len())
    }
    _ => {
      let mut i = start;
      while i < b.len() && !matches!(b[i], b'(' | b')' | b'"' | b';') && !b[i].is_ascii_whitespace() {
        i += 1;
      }
      i.max(start + 1).min(b.len())
    }
  }
}

fn show_flat(x: &Sexp) -> String { crate::syntax::show(x) }

fn clip_lines(s: &str, n: usize) -> String {
  let lines: Vec<&str> = s.lines().collect();
  if lines.len() <= n { s.to_string() } else { format!("{}\n;; … {} more lines", lines[..n].join("\n"), lines.len() - n) }
}

/// Line starts of a text, for LSP positions (lines from 0, characters in
/// UTF-16 code units) and the checker's `:at` (lines and characters from 1).
#[derive(Clone)]
struct Lines {
  text: String,
  starts: Vec<usize>,
}

impl Lines {
  fn new(text: &str) -> Lines {
    let mut starts = vec![0];
    starts.extend(text.match_indices('\n').map(|(i, _)| i + 1));
    Lines { text: text.to_string(), starts }
  }

  fn position(&self, off: usize) -> Value {
    let off = off.min(self.text.len());
    let line = self.starts.partition_point(|&s| s <= off) - 1;
    let start = self.starts[line];
    let ch: usize = self.text[start..off].chars().map(char::len_utf16).sum();
    json!({ "line": line, "character": ch })
  }

  fn range(&self, r: (usize, usize)) -> Value { json!({ "start": self.position(r.0), "end": self.position(r.1) }) }

  /// The byte offset of an LSP position.
  fn offset(&self, p: &Value) -> Option<usize> {
    let line = p["line"].as_u64()? as usize;
    let ch = p["character"].as_u64()? as usize;
    let start = *self.starts.get(line)?;
    let end = self.starts.get(line + 1).copied().unwrap_or(self.text.len());
    let mut units = 0;
    for (i, c) in self.text[start..end].char_indices() {
      if units >= ch {
        return Some(start + i);
      }
      units += c.len_utf16();
    }
    Some(end)
  }

  /// The byte offset of the checker's `(LINE COL)`.
  fn char_offset(&self, line: usize, col: usize, text: &str) -> usize {
    let Some(&start) = self.starts.get(line.saturating_sub(1)) else { return text.len() };
    text[start..].char_indices().nth(col.saturating_sub(1)).map_or(text.len(), |(i, _)| start + i)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn forms_and_names() {
    let t = "#lang provable-lisp\n; c\n(defun f ((n Nat)) Nat n)\n(mutual (defun ev ((n Nat)) Bool t) (defun od ((n Nat)) Bool t))\n(deftype (Bind E) (bind (v E)))";
    let fs = top_forms(t);
    assert_eq!(fs.len(), 3);
    assert_eq!(fs[0].name(t).map(|r| &t[r.0..r.1]), Some("f"));
    let names: Vec<String> = fs[1].items(t).into_iter().map(|x| x.1).collect();
    assert_eq!(names, ["ev", "od"]);
    assert_eq!(fs[2].name(t).map(|r| &t[r.0..r.1]), Some("Bind"));
    assert_eq!(fs[0].name_of(t, "f.measure.1").map(|r| &t[r.0..r.1]), Some("f"));
  }

  #[test]
  fn positions() {
    let t = "ab\n(é x)\n";
    let l = Lines::new(t);
    assert_eq!(l.position(t.find('x').unwrap()), json!({ "line": 1, "character": 3 }));
    assert_eq!(l.offset(&json!({ "line": 1, "character": 3 })), t.find('x'));
    assert_eq!(l.char_offset(2, 4, t), t.find('x').unwrap());
    assert_eq!(token_end(t, 3), t.find(')').unwrap() + 1);
  }

  #[test]
  fn uri_paths() { assert_eq!(uri_path("file:///a%20b/c.lisp"), PathBuf::from("/a b/c.lisp")); }
}
