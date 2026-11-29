//! `canon advise FILE NAME`: the advisor (ADR 0003 decision 8, plan M6).
//!
//! The committed waterfall never searches. When a `defthm` fails, the
//! advisor reruns it, reads its key checkpoints (the `(checkpoint …)`
//! reports of `canon check`, in Canon syntax) and proposes edits to the
//! file. Nothing here is part of the checked semantics: a proof never
//! depends on the advisor, and an edit it proposes is ordinary source.
//!
//! Candidates, in this order:
//! - **generalized checkpoints:** a checkpoint's clause as a lemma, after
//!   cross-fertilizing with an equality hypothesis (its one side replaced by
//!   the other in the goal, the hypothesis dropped), with each subterm that
//!   occurs twice or more replaced by a fresh variable;
//! - **near-miss conditions:** the condition of a rule that matched a term
//!   of the clause and did not fire, as a lemma under the clause's hypotheses;
//! - **`:suggest` lemmas** of the checkpoint report.
//!
//! Each candidate is verified (M6.2): 2,000 tests, then the committed check
//! of a scratch copy of the file with the lemma inserted as a `defthm` before
//! the theorem (`--only LEMMA,NAME`, in a child process, so a candidate that
//! crashes the prover or runs away costs only its run). The lemma must prove
//! there, on its own, and the edit counts only if the theorem then proves and
//! mm0-c accepts the file up to it. A lemma that proves but leaves the
//! theorem open is kept, and the checkpoints of that run give the candidates
//! for a second lemma. At most [`BUDGET`] candidates are proved, in a fixed
//! order, so a run is bounded and deterministic.

use crate::elab::{absolute, FileId, FsSource, Program, Source};
use crate::gate::{gate_with, GateOptions};
use crate::syntax::{CanonError, Result, Sexp, Sym};
use crate::types::Ty;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};

/// The theorem's source file with the advisor's edits, other files as on disk.
struct Overlay {
  path: PathBuf,
  text: String,
}

impl Source for Overlay {
  fn read(&self, path: &Path) -> Option<String> { if absolute(path) == self.path { Some(self.text.clone()) } else { FsSource.read(path) } }
}

fn load(path: &Path, text: &str) -> Result<(Program, FileId)> {
  let mut prog = Program::new();
  prog.load_base()?;
  let src = Overlay { path: absolute(path), text: text.to_string() };
  let id = prog.load_file(path, &src)?;
  Ok((prog, id))
}

/// How long one check of a scratch copy may run.
const CHECK_SECONDS: u64 = 60;

/// `canon check` on a text for FILE (with `--only NAMES`, with `--verdict`):
/// everything it prints. It runs as a child process (`canon advise-check`,
/// the text on its standard input), so a candidate that crashes the prover
/// or runs away costs only its run; None when the run fails or times out.
fn check(path: &Path, text: &str, only: Option<&[String]>, verdict: bool) -> Option<Vec<Sexp>> {
  use std::io::{Read, Write};
  use std::process::{Command, Stdio};
  let exe = std::env::current_exe().ok()?;
  let mut cmd = Command::new(exe);
  cmd.arg("advise-check").arg(path);
  if let Some(o) = only {
    cmd.arg("--only").arg(o.join(","));
  }
  if verdict {
    cmd.arg("--verdict");
  }
  let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().ok()?;
  let mut stdin = child.stdin.take()?;
  let text = text.to_string();
  let writer = std::thread::spawn(move || {
    let _ = stdin.write_all(text.as_bytes());
  });
  let mut stdout = child.stdout.take()?;
  let reader = std::thread::spawn(move || {
    let mut s = String::new();
    let _ = stdout.read_to_string(&mut s);
    s
  });
  let start = std::time::Instant::now();
  let done = loop {
    match child.try_wait() {
      Ok(Some(st)) => break st.code().is_some(),
      Ok(None) if start.elapsed().as_secs() < CHECK_SECONDS => std::thread::sleep(std::time::Duration::from_millis(20)),
      _ => {
        let _ = child.kill();
        let _ = child.wait();
        break false;
      }
    }
  };
  let _ = writer.join();
  let out = reader.join().ok()?;
  if !done {
    if debug() {
      eprintln!("[advise]   (the check crashed or ran out of time)");
    }
    return None;
  }
  crate::syntax::read(&out, "advise").ok()
}

/// `canon advise-check FILE [--only NAMES] [--verdict]`, FILE's text on
/// standard input: the advisor's child process (see [`check`]).
pub fn check_child(args: &[String]) -> u8 {
  use std::io::Read;
  let Some(file) = args.first() else { return 2 };
  let mut text = String::new();
  if std::io::stdin().read_to_string(&mut text).is_err() {
    return 2;
  }
  let only = args.iter().position(|a| a == "--only").and_then(|i| args.get(i + 1)).map(|s| s.split(',').map(str::to_string).collect());
  let print = |x: &Sexp| println!("{}", crate::syntax::pretty(x));
  match load(Path::new(file), &text) {
    Ok((prog, id)) => {
      let opts = GateOptions { only, verdict: args.iter().any(|a| a == "--verdict"), ..GateOptions::default() };
      gate_with(&prog, id, &opts, &mut |x| print(x));
      0
    }
    Err(e) => {
      print(&e.to_sexp());
      1
    }
  }
}

/// The status of `name` in the gate line of a check's output: `proven`,
/// `false`, `open` .., with the line.
fn status<'a>(out: &'a [Sexp], name: &str) -> Option<(&'a str, &'a Sexp)> {
  let g = out.iter().rev().find(|x| x.head() == Some("gate"))?;
  g.as_list()?.iter().find_map(|l| {
    let v = l.as_list()?;
    (v.len() >= 2 && v[1].is_sym(name)).then(|| (v[0].as_sym().unwrap_or(""), l))
  })
}

/// A key checkpoint, read back from its report.
#[derive(Clone, Debug)]
struct Checkpoint {
  goal_name: String,
  hyps: Vec<Sexp>,
  goal: Sexp,
  /// The conditions of the near-misses.
  near: Vec<Sexp>,
  /// The `(lemma X …)` suggestions' X.
  suggested: Vec<Sexp>,
}

fn checkpoints(out: &[Sexp], name: &str) -> Vec<Checkpoint> {
  let mut cps = vec![];
  for x in out {
    let Some(l) = x.as_list() else { continue };
    if l.len() < 2 || !l[0].is_sym("checkpoint") || !l[1].is_sym(name) {
      continue;
    }
    let get = |k: &str| l.iter().position(|y| y.is_sym(k)).and_then(|i| l.get(i + 1));
    let items = |k: &str| get(k).and_then(Sexp::as_list).map(<[Sexp]>::to_vec).unwrap_or_default();
    let Some(goal) = get(":goal").cloned() else { continue };
    let near = items(":near-misses").iter().filter_map(|n| n.as_list().and_then(|v| v.get(1)).cloned()).collect();
    let suggested = items(":suggest").iter().filter(|s| s.head() == Some("lemma")).filter_map(|s| s.as_list().and_then(|v| v.get(1)).cloned()).collect();
    let goal_name = match get(":goal-name") {
      Some(Sexp::Str(s)) => s.to_string(),
      _ => String::new(),
    };
    cps.push(Checkpoint { goal_name, hyps: items(":hyps"), goal, near, suggested });
  }
  cps
}

/// A candidate lemma: its statement, the checkpoint it came from, how.
#[derive(Clone, Debug)]
struct Candidate {
  body: Sexp,
  from: String,
  by: &'static str,
}

fn app(h: &str, xs: Vec<Sexp>) -> Sexp {
  let mut v = vec![Sexp::sym(h)];
  v.extend(xs);
  Sexp::list(v)
}

fn replace(x: &Sexp, a: &Sexp, b: &Sexp) -> Sexp {
  if x == a {
    return b.clone();
  }
  match x.as_list() {
    Some(l) => Sexp::list(l.iter().map(|y| replace(y, a, b)).collect()),
    None => x.clone(),
  }
}

fn size(x: &Sexp) -> usize { x.as_list().map_or(1, |l| l.iter().map(size).sum()) }

fn atoms(x: &Sexp, acc: &mut BTreeSet<String>) {
  match x {
    Sexp::Sym(s) => {
      acc.insert(s.to_string());
    }
    Sexp::List(l) => l.iter().for_each(|y| atoms(y, acc)),
    _ => {}
  }
}

/// The statement `(implies (and hyps) goal)`, its equation oriented for a
/// rule (the left side is what it rewrites): a call of a def on the left,
/// and of two such calls the larger.
fn statement(prog: &Program, hyps: &[Sexp], goal: &Sexp) -> Sexp {
  let call = |x: &Sexp| x.head().is_some_and(|h| prog.defs.contains_key(h));
  let goal = match goal.as_list() {
    Some([h, a, b]) if h.is_sym("=") && (call(b), size(b)) > (call(a), size(a)) => app("=", vec![b.clone(), a.clone()]),
    _ => goal.clone(),
  };
  match hyps {
    [] => goal,
    [h] => app("implies", vec![h.clone(), goal]),
    _ => app("implies", vec![app("and", hyps.to_vec()), goal]),
  }
}

/// The conclusion of a statement, under its hypotheses.
fn conclusion(x: &Sexp) -> &Sexp {
  let mut c = x;
  while c.head() == Some("implies") {
    c = &c.as_list().unwrap()[2];
  }
  c
}

/// A statement that says nothing: `true`, or `(= a a)` under any hypotheses.
fn trivial(x: &Sexp) -> bool {
  let mut c = x;
  while c.head() == Some("implies") {
    c = &c.as_list().unwrap()[2];
  }
  if c.is_sym("true") {
    return true;
  }
  matches!(c.as_list(), Some([h, a, b]) if h.is_sym("=") && a == b)
}

struct Gen<'a> {
  prog: &'a Program,
  /// Names a fresh variable may not take.
  taken: BTreeSet<String>,
}

impl Gen<'_> {
  fn is_var(&self, x: &Sexp) -> bool {
    // (as `Program::free_vars`: operators and the forms of the language are no variables)
    x.as_sym().is_some_and(|s| {
      !matches!(s, "true" | "false" | "nil" | "not" | "and" | "or" | "implies" | "if" | "let" | "match" | "_")
        && !s.starts_with(|c: char| "-+*/%<>=?".contains(c))
        && !self.prog.ctors.contains_key(s)
        && !self.prog.defs.contains_key(s)
    })
  }

  fn has_var(&self, x: &Sexp) -> bool {
    match x {
      Sexp::List(l) => l[1..].iter().any(|y| self.has_var(y)),
      _ => self.is_var(x),
    }
  }

  /// The compound subterms with a variable, under the logical connectives,
  /// with how often each occurs (in order of first occurrence).
  fn subterms(&self, x: &Sexp, acc: &mut Vec<(Sexp, usize)>) {
    let Some(l) = x.as_list() else { return };
    let connective = l.first().is_some_and(|h| ["and", "or", "not", "implies", "if", "=", "<", "<=", ">", ">="].iter().any(|c| h.is_sym(c)));
    if !connective && self.has_var(x) {
      match acc.iter_mut().find(|(y, _)| y == x) {
        Some((_, n)) => *n += 1,
        None => acc.push((x.clone(), 1)),
      }
    }
    l[1..].iter().for_each(|y| self.subterms(y, acc));
  }

  /// A fresh variable for a term, named after the term's type (`ys` for a list, `k` for a number).
  fn fresh(&mut self, t: &Sexp) -> Sexp {
    let ret = t.head().and_then(|h| self.prog.defs.get(h).map(|d| d.ret.clone()).or_else(|| self.prog.ctors.get(h).map(|c| Ty::Con(c.ty_name.clone(), vec![].into()))));
    let names: &[&str] = match ret.as_ref().and_then(Ty::con_name) {
      Some("List") => &["ys", "zs", "ws", "vs", "us"],
      Some("Nat") | Some("Int") => &["k", "j", "m", "i"],
      Some("Bool") => &["b", "c"],
      _ => &["y", "z", "w"],
    };
    let mut i = 0;
    loop {
      let n = if i < names.len() { names[i].to_string() } else { format!("{}{}", names[0], i - names.len() + 1) };
      if !self.taken.contains(&n) {
        self.taken.insert(n.clone());
        return Sexp::sym(&n);
      }
      i += 1;
    }
  }

  /// The clause with each of `terms` replaced by a fresh variable.
  fn generalize(&mut self, hyps: &[Sexp], goal: &Sexp, terms: &[Sexp]) -> (Vec<Sexp>, Sexp) {
    let mut hs = hyps.to_vec();
    let mut g = goal.clone();
    for t in terms {
      let v = self.fresh(t);
      hs = hs.iter().map(|h| replace(h, t, &v)).collect();
      g = replace(&g, t, &v);
    }
    (hs, g)
  }
}

/// The hypotheses about the goal's variables only (a hypothesis that brings
/// in another variable, such as an induction hypothesis about a term that was
/// generalized away, is dropped).
fn relevant(g: &Gen<'_>, hyps: &[Sexp], goal: &Sexp) -> Vec<Sexp> {
  let mut gv = BTreeSet::new();
  atoms(goal, &mut gv);
  gv.retain(|a| g.is_var(&Sexp::sym(a)));
  hyps
    .iter()
    .filter(|h| {
      let mut hv = BTreeSet::new();
      atoms(h, &mut hv);
      hv.iter().filter(|a| g.is_var(&Sexp::sym(a))).all(|a| gv.contains(a))
    })
    .cloned()
    .collect()
}

/// The candidates of a checkpoint, best first.
fn candidates_of(prog: &Program, thm_vars: &[Sym], cp: &Checkpoint) -> Vec<Candidate> {
  let mut taken = BTreeSet::new();
  cp.hyps.iter().chain(std::iter::once(&cp.goal)).for_each(|x| atoms(x, &mut taken));
  taken.extend(thm_vars.iter().map(|v| v.to_string()));
  // the clause, and the clause cross-fertilized with each equality hypothesis
  let mut clauses: Vec<(Vec<Sexp>, Sexp)> = vec![(cp.hyps.clone(), cp.goal.clone())];
  for (i, h) in cp.hyps.iter().enumerate() {
    let Some([e, a, b]) = h.as_list() else { continue };
    if !e.is_sym("=") {
      continue;
    }
    for (from, to) in [(b, a), (a, b)] {
      if from.as_list().is_none() && to.as_list().is_none() {
        continue;
      }
      let g2 = replace(&cp.goal, from, to);
      if g2 != cp.goal {
        let rest: Vec<Sexp> = cp.hyps.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, x)| x.clone()).collect();
        clauses.push((rest, g2));
      }
    }
  }
  let mut gn = Gen { prog, taken };
  let mut tiers: [Vec<Sexp>; 3] = [vec![], vec![], vec![]];
  for (k, (hyps, goal)) in clauses.iter().enumerate() {
    let mut subs = vec![];
    for x in hyps.iter().chain(std::iter::once(goal)) {
      gn.subterms(x, &mut subs);
    }
    let rep: Vec<Sexp> = subs.iter().filter(|(_, n)| *n >= 2).map(|(t, _)| t.clone()).collect();
    // the maximal repeated terms together, then each repeated term alone
    let maximal: Vec<Sexp> = rep.iter().filter(|t| !rep.iter().any(|u| u != *t && contains(u, t))).cloned().collect();
    let mut sets: Vec<Vec<Sexp>> = vec![];
    if !maximal.is_empty() {
      sets.push(maximal.clone());
    }
    for t in &rep {
      if !sets.contains(&vec![t.clone()]) {
        sets.push(vec![t.clone()]);
      }
    }
    for set in sets.iter().take(4) {
      let saved = gn.taken.clone();
      let (hs, g) = gn.generalize(hyps, goal, set);
      gn.taken = saved;
      tiers[0].push(statement(prog, &[], &g));
      tiers[1].push(statement(prog, &relevant(&gn, &hs, &g), &g));
    }
    // a fertilized clause is a new clause even ungeneralized
    if k > 0 {
      tiers[2].push(statement(prog, &[], goal));
      tiers[2].push(statement(prog, &relevant(&gn, hyps, goal), goal));
    }
  }
  let mut out: Vec<Candidate> = tiers.into_iter().flatten().map(|body| Candidate { body, from: cp.goal_name.clone(), by: "generalize" }).collect();
  for c in &cp.near {
    if !c.is_sym("true") {
      out.push(Candidate { body: statement(prog, &relevant(&gn, &cp.hyps, c), c), from: cp.goal_name.clone(), by: "near-miss" });
    }
  }
  for s in &cp.suggested {
    out.push(Candidate { body: s.clone(), from: cp.goal_name.clone(), by: "suggest" });
  }
  out
}

fn contains(x: &Sexp, y: &Sexp) -> bool { x == y || x.as_list().is_some_and(|l| l.iter().any(|z| contains(z, y))) }

/// A type in source syntax; an unsolved type is a type variable (`A`, `B` ..).
fn ty_sexp(prog: &Program, t: &Ty, tvs: &mut HashMap<u32, String>, used: &mut BTreeSet<String>) -> Sexp {
  match prog.metas.prune(t) {
    Ty::Con(n, a) | Ty::Iface(n, a) => {
      if a.is_empty() {
        Sexp::Sym(n)
      } else {
        let mut v = vec![Sexp::Sym(n)];
        v.extend(a.iter().map(|x| ty_sexp(prog, x, tvs, used)));
        Sexp::list(v)
      }
    }
    Ty::Tv(n) => Sexp::Sym(n),
    Ty::Meta(m) => {
      if let Some(n) = tvs.get(&m) {
        return Sexp::sym(n);
      }
      let n = (b'A'..=b'Z').map(|c| (c as char).to_string()).find(|c| !used.contains(c)).unwrap_or_else(|| "T".into());
      used.insert(n.clone());
      tvs.insert(m, n.clone());
      Sexp::sym(&n)
    }
    Ty::Fn(a, r) => {
      let mut v = vec![Sexp::sym("->")];
      v.extend(a.iter().map(|x| ty_sexp(prog, x, tvs, used)));
      v.push(ty_sexp(prog, &r, tvs, used));
      Sexp::list(v)
    }
  }
}

/// The candidate as a `defthm` named `name`, its variables typed by
/// inference (the theorem's own variables keep their types); None when it
/// is no term.
fn defthm(prog: &mut Program, thm: &str, name: &str, body: &Sexp) -> Option<(Sexp, Vec<crate::elab::Param>, crate::elab::Expr)> {
  let known: Vec<(Sym, Ty)> = prog.props.get(thm).map(|p| p.params.iter().map(|q| (q.name.clone(), q.ty.clone())).collect()).unwrap_or_default();
  let (params, e) = prog.term_typed(body, &known, name).ok()?;
  let mut used: BTreeSet<String> = BTreeSet::new();
  for p in &params {
    let mut tv = BTreeSet::new();
    crate::types::type_vars(&p.ty, &mut tv);
    used.extend(tv.iter().map(|s| s.to_string()));
  }
  let mut tvs = HashMap::new();
  let ps: Vec<Sexp> = params.iter().map(|p| Sexp::list(vec![Sexp::Sym(p.name.clone()), ty_sexp(prog, &p.ty, &mut tvs, &mut used)])).collect();
  Some((app("defthm", vec![Sexp::sym(name), Sexp::list(ps), body.clone()]), params, e))
}

/// A name for the advisor's `k`th lemma (from 1) that the file does not use.
fn lemma_name(prog: &Program, thm: &str, k: usize) -> String {
  let base = if k == 1 { format!("{thm}-lemma") } else { format!("{thm}-lemma-{k}") };
  let used = |n: &str| prog.items.iter().any(|it| &*it.name == n) || prog.defs.contains_key(n) || prog.props.contains_key(n);
  let mut n = base.clone();
  let mut i = 1;
  while used(&n) {
    n = format!("{base}-{i}");
    i += 1;
  }
  n
}

/// How many candidates the advisor may prove (each is a run of the
/// committed check on a scratch copy): its bound in time.
pub const BUDGET: usize = 12;
/// How many candidates it may test (2,000 cases each).
const MAX_TESTED: usize = 100;
/// How many verified edits it prints (it stops at the first).
const MAX_EDITS: usize = 1;
/// How many lemmas an edit may add: a lemma that proves but leaves the
/// theorem open is kept, and the checkpoints of that run give the next.
const MAX_LEMMAS: usize = 2;

pub struct AdviseOptions {
  /// Print the candidates, unverified (M6.1).
  pub candidates: bool,
  /// How many candidates may be proved ([`BUDGET`]).
  pub budget: usize,
}

impl Default for AdviseOptions {
  fn default() -> Self { AdviseOptions { candidates: false, budget: BUDGET } }
}

/// Where the top-level form `(defthm NAME …)` starts and ends in a text.
fn find_form(text: &str, name: &str) -> Option<(usize, usize)> {
  let b = text.as_bytes();
  let (mut depth, mut i, mut start) = (0usize, 0usize, None);
  while i < b.len() {
    match b[i] {
      b';' => {
        while i < b.len() && b[i] != b'\n' {
          i += 1;
        }
        continue;
      }
      b'"' => {
        i += 1;
        while i < b.len() && b[i] != b'"' {
          i += if b[i] == b'\\' { 2 } else { 1 };
        }
      }
      b'(' => {
        if depth == 0 {
          let mut w = text[i + 1..].split(|c: char| c.is_whitespace() || c == '(' || c == ')').filter(|x| !x.is_empty());
          if w.next() == Some("defthm") && w.next() == Some(name) {
            start = Some(i);
          }
        }
        depth += 1;
      }
      b')' => {
        depth = depth.saturating_sub(1);
        if depth == 0 {
          if let Some(s) = start {
            return Some((s, i + 1));
          }
        }
      }
      _ => {}
    }
    i += 1;
  }
  None
}

/// The text with the lemmas inserted before the theorem's form.
fn with_lemmas(text: &str, at: usize, lemmas: &[Sexp]) -> String {
  let mut s = text[..at].to_string();
  for l in lemmas {
    s.push_str(&crate::syntax::pretty(l));
    s.push('\n');
  }
  s.push_str(&text[at..]);
  s
}

/// A candidate tested: it elaborates and 2,000 tests pass (none untestable).
fn passes(prog: &mut Program, thm: &str, lname: &str, body: &Sexp) -> Option<Sexp> {
  let (d, params, e) = defthm(prog, thm, lname, body)?;
  let prog: &Program = prog;
  let r = crate::testing::Tester::new(prog).test(&params, &e, crate::testing::Options::default()).ok()?;
  (r.ok && r.untestable.is_none()).then_some(d)
}

/// `canon advise FILE NAME`: what it prints, and whether it found an edit
/// (or the theorem proves already).
pub fn advise(file: &str, name: &str, opts: &AdviseOptions, print: &mut dyn FnMut(&Sexp)) -> Result<bool> {
  let path = Path::new(file);
  let text = std::fs::read_to_string(path).map_err(|e| CanonError::new(file, "E002", format!("no file {file}: {e}")))?;
  let (mut prog, _) = load(path, &text)?;
  let (Some((at, end)), true) = (find_form(&text, name), prog.thms.contains_key(name)) else {
    return Err(CanonError::new(name, "E002", format!("{name} is not a defthm of {file}")));
  };
  let Some(out) = check(path, &text, Some(&[name.to_string()]), false) else {
    return Err(CanonError::new(name, "E021", format!("checking {name} crashed or ran out of time")));
  };
  let head = |rest: Vec<Sexp>| {
    let mut v = vec![Sexp::sym(if opts.candidates { "candidates" } else { "advise" }), Sexp::sym(name)];
    v.extend(rest);
    Sexp::list(v)
  };
  match status(&out, name) {
    Some(("proven", _)) => {
      print(&head(vec![Sexp::sym(":proven")]));
      return Ok(true);
    }
    Some(("false", l)) => {
      print(l);
      print(&head(vec![Sexp::sym(":false")]));
      return Ok(false);
    }
    _ => {}
  }
  let thm_vars: Vec<Sym> = prog.props.get(name).map(|p| p.params.iter().map(|q| q.name.clone()).collect()).unwrap_or_default();
  let gather = |prog: &Program, out: &[Sexp], seen: &mut Vec<Sexp>| -> Vec<Candidate> {
    let mut cands = vec![];
    for cp in checkpoints(out, name) {
      for c in candidates_of(prog, &thm_vars, &cp) {
        if !trivial(&c.body) && !seen.contains(&c.body) {
          seen.push(c.body.clone());
          cands.push(c);
        }
      }
    }
    cands
  };
  let mut seen = vec![];
  let cands = gather(&prog, &out, &mut seen);
  if opts.candidates {
    let lname = lemma_name(&prog, name, 1);
    let mut lines = vec![];
    for c in &cands {
      if let Some((d, _, _)) = defthm(&mut prog, name, &lname, &c.body) {
        lines.push(Sexp::list(vec![Sexp::sym("lemma"), d, Sexp::sym(":from"), Sexp::str(&c.from), Sexp::sym(":by"), Sexp::sym(c.by)]));
      }
    }
    print(&head(lines));
    return Ok(false);
  }
  // breadth first: each level tries every candidate after the lemmas kept
  // so far, which proved but left the theorem open
  let (mut proved, mut tested) = (0usize, 0usize);
  let mut edits: Vec<Vec<Sexp>> = vec![];
  let mut tried: Vec<Sexp> = vec![];
  let mut level: Vec<(Vec<Sexp>, Vec<Candidate>)> = vec![(vec![], cands)];
  'levels: for depth in 1..=MAX_LEMMAS {
    let mut next = vec![];
    for (stack, cands) in std::mem::take(&mut level) {
      let lname = lemma_name(&prog, name, depth);
      for c in cands {
        if proved >= opts.budget || tested >= MAX_TESTED || edits.len() >= MAX_EDITS {
          break 'levels;
        }
        // (the same conclusion under more hypotheses is weaker: skipped once
        // the stronger statement has passed its tests)
        if tried.contains(conclusion(&c.body)) {
          continue;
        }
        tested += 1;
        let Some(d) = passes(&mut prog, name, &lname, &c.body) else { continue };
        tried.push(conclusion(&c.body).clone());
        proved += 1;
        let mut lemmas = stack.clone();
        lemmas.push(d);
        let mut names: Vec<String> = lemmas.iter().map(|l| l.as_list().unwrap()[1].to_string()).collect();
        names.push(name.to_string());
        let scratch = with_lemmas(&text, at, &lemmas);
        if debug() {
          eprintln!("[advise] {name} level {depth}: {}", lemmas.iter().map(crate::syntax::show).collect::<Vec<_>>().join(" "));
        }
        let Some(run) = check(path, &scratch, Some(&names), false) else { continue };
        if debug() {
          eprintln!("[advise]   {}", run.iter().rev().find(|x| x.head() == Some("gate")).map(crate::syntax::show).unwrap_or_default());
        }
        if !names[..names.len() - 1].iter().all(|n| matches!(status(&run, n), Some(("proven", _)))) {
          continue;
        }
        if matches!(status(&run, name), Some(("proven", _))) {
          // the committed check of the file up to the theorem, with mm0-c's verdict
          let upto = &scratch[..end + scratch.len() - text.len()];
          if verdict_ok(path, upto) {
            edits.push(lemmas);
          }
        } else if depth < MAX_LEMMAS {
          let more = gather(&prog, &run, &mut seen);
          next.push((lemmas, more));
        }
      }
    }
    if !edits.is_empty() {
      break;
    }
    level = next;
  }
  if edits.is_empty() {
    print(&head(vec![Sexp::sym(":tried"), Sexp::num(proved as u64)]));
    return Ok(false);
  }
  let lines = edits.into_iter().map(|ls| {
    let mut v = vec![Sexp::sym(if ls.len() == 1 { "lemma" } else { "lemmas" })];
    v.extend(ls);
    Sexp::list(v)
  });
  print(&head(lines.collect()));
  Ok(true)
}

/// `CANON_ADVISE_DEBUG=1`: each candidate proved, on stderr.
fn debug() -> bool { std::env::var_os("CANON_ADVISE_DEBUG").is_some() }

/// `canon check --verdict` on a text for the file: mm0-c accepts what it proves.
fn verdict_ok(path: &Path, text: &str) -> bool {
  let Some(out) = check(path, text, None, true) else { return false };
  let v = out.iter().find(|x| x.head() == Some("verdict"));
  let ok = v.is_some_and(|x| !x.as_list().unwrap().iter().any(|y| y.head() == Some("rejected")));
  if !ok {
    eprintln!("canon advise: mm0-c did not accept the edited file: {}", v.map(crate::syntax::pretty).unwrap_or_default());
  }
  ok
}

#[cfg(test)]
mod tests {
  use super::*;

  fn r(s: &str) -> Sexp { crate::syntax::read(s, "t").unwrap()[0].clone() }

  #[test]
  fn finds_the_theorem_form() {
    let text = "; (defthm t1 ...) in a comment\n(defun f ((n Nat)) Nat \"(defthm t1\" n)\n(defthm t10 ((n Nat)) (= n n))\n(defthm t1 ((n Nat))\n  (= (f n) n))\n";
    let (a, b) = find_form(text, "t1").unwrap();
    assert_eq!(&text[a..b], "(defthm t1 ((n Nat))\n  (= (f n) n))");
    assert!(find_form(text, "t2").is_none());
    let s = with_lemmas(text, a, &[r("(defthm l ((n Nat)) (= n n))")]);
    assert!(s.contains("(defthm l ((n Nat)) (= n n))\n(defthm t1 "), "{s}");
  }

  #[test]
  fn generalizes_after_fertilizing() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    let cp = Checkpoint {
      goal_name: "Subgoal *1/1'".into(),
      hyps: vec![r("(= (len (append t nil)) (len t))")],
      goal: r("(= (len (append (append t nil) (cons h nil))) (+ 1 (len t)))"),
      near: vec![],
      suggested: vec![],
    };
    let cs: Vec<String> = candidates_of(&prog, &[], &cp).iter().map(|c| c.body.to_string()).collect();
    // fertilized with the hypothesis, then (append t nil), now twice, generalized
    assert!(cs.contains(&"(= (len (append ys (cons h nil))) (+ 1 (len ys)))".to_string()), "{cs:?}");
    // the clause itself, which the waterfall failed to prove, is no candidate
    assert!(!cs.contains(&cp.goal.to_string()), "{cs:?}");
    // unfertilized: generalized, alone and under the hypothesis
    assert!(cs.contains(&"(= (len (append ys (cons h nil))) (+ 1 (len t)))".to_string()), "{cs:?}");
    assert!(cs.contains(&"(implies (= (len ys) (len t)) (= (len (append ys (cons h nil))) (+ 1 (len t))))".to_string()), "{cs:?}");
  }
}
