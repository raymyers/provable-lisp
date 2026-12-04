//! `provable advise FILE NAME`: the advisor (ADR 0003 decision 8, plan M6).
//!
//! The committed waterfall never searches. When a `defthm` fails, the
//! advisor reruns it, reads its key checkpoints (the `(checkpoint …)`
//! reports of `provable check`, in Provable Lisp syntax) and proposes edits to the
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
//!
//! Then hints (M6.3), each added to the theorem's `:hints` in a scratch copy
//! and verified the same way (at most [`HINT_BUDGET`]): the waterfall's other
//! induction candidates as `:induct`, disabling a rule that looped or
//! near-missed (or a def that opened most), and `:use` of an earlier theorem
//! whose rule did not fire. A verified hint is printed after the lemmas.

use crate::elab::{absolute, FileId, FsSource, Program, Source};
use crate::gate::{gate_with, GateOptions};
use crate::syntax::{Error, Result, Sexp, Sym};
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

/// `provable check` on a text for FILE (with `--only NAMES`, with `--verdict`):
/// everything it prints. It runs as a child process (`provable advise-check`,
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

/// `provable advise-check FILE [--only NAMES] [--verdict]`, FILE's text on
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
pub(crate) struct Checkpoint {
  pub goal_name: String,
  hyps: Vec<Sexp>,
  goal: Sexp,
  /// `:where`: each name (a variable of the theorem, or a call) with the
  /// constructor term it stands for in this checkpoint.
  wheres: Vec<(Sexp, Sexp)>,
  /// The near-misses' rules, with their conditions.
  near_rules: Vec<(String, Sexp)>,
  /// `:looped`'s rules and `:opened`'s defs (a checkpoint out of steps).
  looped: Vec<String>,
  opened: Vec<String>,
}

pub(crate) fn checkpoints(out: &[Sexp], name: &str) -> Vec<Checkpoint> {
  let mut cps = vec![];
  for x in out {
    let Some(l) = x.as_list() else { continue };
    if l.len() < 2 || !l[0].is_sym("checkpoint") || !l[1].is_sym(name) {
      continue;
    }
    let get = |k: &str| l.iter().position(|y| y.is_sym(k)).and_then(|i| l.get(i + 1));
    let items = |k: &str| get(k).and_then(Sexp::as_list).map(<[Sexp]>::to_vec).unwrap_or_default();
    // (a checkpoint out of steps has no goal, only what looped or opened)
    let goal = get(":goal").cloned().unwrap_or_else(|| Sexp::sym("true"));
    let goal_name = match get(":goal-name") {
      Some(Sexp::Str(s)) => s.to_string(),
      _ => String::new(),
    };
    let pair = |x: &Sexp| x.as_list().filter(|v| v.len() == 2).map(|v| (v[0].clone(), v[1].clone()));
    let wheres = items(":where").iter().filter_map(pair).collect();
    let near_rules = items(":near-misses").iter().filter_map(pair).filter_map(|(n, c)| Some((n.as_sym()?.to_string(), c))).collect();
    let looped = items(":looped").iter().filter_map(|x| x.as_sym().map(str::to_string)).collect();
    let opened = items(":opened").iter().filter_map(|x| x.as_list().and_then(|v| v.first()).and_then(Sexp::as_sym).map(str::to_string)).collect();
    cps.push(Checkpoint { goal_name, hyps: items(":hyps"), goal, wheres, near_rules, looped, opened });
  }
  cps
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

/// Whether an atom of a term is a variable (as `Program::free_vars`:
/// operators and the forms of the language are no variables).
fn is_var(prog: &Program, x: &Sexp) -> bool {
  x.as_sym().is_some_and(|s| {
    !matches!(s, "true" | "false" | "nil" | "not" | "and" | "or" | "implies" | "if" | "let" | "match" | "_")
      && !s.starts_with(|c: char| "-+*/%<>=?:".contains(c))
      && !prog.ctors.contains_key(s)
      && !prog.defs.contains_key(s)
  })
}

// ---------------------------------------------------------------------------
// Hint candidates (M6.3)

/// A hint the advisor proposes: a key and its value, on a goal name.
#[derive(Clone, Debug, PartialEq)]
pub struct HintEdit {
  pub goal: String,
  pub key: &'static str,
  pub val: Sexp,
}

impl HintEdit {
  /// `(hint ("Goal" :induct (f x)))`
  pub fn to_sexp(&self) -> Sexp { app("hint", vec![Sexp::list(vec![Sexp::str(&self.goal), Sexp::sym(self.key), self.val.clone()])]) }
}

/// How many hint candidates of each kind are tried: the other induction
/// schemes, `:in-theory (disable ..)`, `:use`.
const MAX_HINTS_OF_KIND: [usize; 3] = [4, 4, 4];
/// How many hint candidates are checked (each a run of the committed check).
pub const HINT_BUDGET: usize = 12;

use crate::report::hint_goal;

/// A checkpoint's term over the theorem's variables, as a hint on its goal
/// takes it: each `:where` constructor term replaced by its name; None when a
/// variable of the case's own remains (no hint can name it).
fn back(prog: &Program, cp: &Checkpoint, thm_vars: &[Sym], t: &Sexp) -> Option<Sexp> {
  let mut ws = cp.wheres.clone();
  ws.sort_by_key(|(_, v)| std::cmp::Reverse(size(v)));
  let mut x = t.clone();
  for (k, v) in &ws {
    x = replace(&x, v, k);
  }
  let mut at = BTreeSet::new();
  atoms(&x, &mut at);
  at.iter().all(|a| !is_var(prog, &Sexp::sym(a)) || thm_vars.iter().any(|v| &**v == a.as_str())).then_some(x)
}

/// Every compound subterm of a term, outermost first.
fn all_subterms(x: &Sexp, acc: &mut Vec<Sexp>) {
  if let Some(l) = x.as_list() {
    acc.push(x.clone());
    l.iter().for_each(|y| all_subterms(y, acc));
  }
}

/// Match a pattern over the variables `vars` against a term, extending the
/// bindings `b` (left as they were on failure).
fn pmatch(p: &Sexp, x: &Sexp, vars: &[Sym], b: &mut Vec<(Sym, Sexp)>) -> bool {
  let saved = b.len();
  let ok = pmatch1(p, x, vars, b);
  if !ok {
    b.truncate(saved);
  }
  ok
}

fn pmatch1(p: &Sexp, x: &Sexp, vars: &[Sym], b: &mut Vec<(Sym, Sexp)>) -> bool {
  if let Some(v) = p.as_sym().and_then(|s| vars.iter().find(|v| &***v == s)) {
    if let Some((_, t)) = b.iter().find(|(w, _)| w == v) {
      return t == x;
    }
    b.push((v.clone(), x.clone()));
    return true;
  }
  match (p.as_list(), x.as_list()) {
    (Some(a), Some(c)) => a.len() == c.len() && a.iter().zip(c).all(|(p, x)| pmatch1(p, x, vars, b)),
    _ => p == x,
  }
}

/// A statement's hypotheses (an `implies` chain, `and`s taken apart) and conclusion.
fn hyps_concl(body: &Sexp) -> (Vec<Sexp>, Sexp) {
  let mut hs = vec![];
  let mut c = body.clone();
  while let Some([i, h, rest]) = c.as_list().map(|l| l.to_vec()).as_deref() {
    if !i.is_sym("implies") {
      break;
    }
    match h.as_list() {
      Some(l) if h.head() == Some("and") => hs.extend(l[1..].iter().cloned()),
      _ => hs.push(h.clone()),
    }
    c = rest.clone();
  }
  (hs, c)
}

/// The defthms before `name` in the file, in file order.
fn earlier_thms<'p>(prog: &'p Program, name: &str) -> Vec<&'p crate::elab::Prop> {
  let end = prog.items.iter().position(|it| &*it.name == name).unwrap_or(prog.items.len());
  prog.items[..end].iter().filter(|it| prog.thms.contains_key(&*it.name)).filter_map(|it| prog.props.get(&*it.name)).collect()
}

/// `(:instance thm (v t) ..)` from bindings over the checkpoint's terms,
/// completed by matching the theorem's conclusion (either side of an
/// equation) against the checkpoint's terms; None when a binding cannot be
/// written over the theorem's variables. A variable left unbound is the
/// theorem's own of the same name, as `:use` reads it.
fn instance(prog: &Program, cp: &Checkpoint, thm_vars: &[Sym], thm: &crate::elab::Prop, mut b: Vec<(Sym, Sexp)>) -> Option<Sexp> {
  let vars: Vec<Sym> = thm.params.iter().map(|p| p.name.clone()).collect();
  let (_, c) = hyps_concl(thm.src.as_list()?.get(3)?);
  if b.len() < vars.len() {
    let pats: Vec<Sexp> = match c.as_list() {
      Some([e, l, r]) if e.is_sym("=") => vec![l.clone(), r.clone()],
      Some([n, p]) if n.is_sym("not") => vec![p.clone()],
      _ => vec![c.clone()],
    };
    let mut terms = vec![];
    cp.hyps.iter().chain(std::iter::once(&cp.goal)).for_each(|x| all_subterms(x, &mut terms));
    'pats: for p in &pats {
      for t in &terms {
        let mut b2 = b.clone();
        if pmatch(p, t, &vars, &mut b2) && b2.len() == vars.len() {
          b = b2;
          break 'pats;
        }
      }
    }
  }
  let mut binds = vec![];
  for v in &vars {
    match b.iter().find(|(w, _)| w == v) {
      Some((_, t)) => {
        let t = back(prog, cp, thm_vars, t)?;
        if !t.is_sym(v) {
          binds.push(Sexp::list(vec![Sexp::Sym(v.clone()), t]));
        }
      }
      None if thm_vars.contains(v) => {}
      None => return None,
    }
  }
  if binds.is_empty() {
    return Some(Sexp::Sym(thm.name.clone()));
  }
  let mut v = vec![Sexp::sym(":instance"), Sexp::Sym(thm.name.clone())];
  v.extend(binds);
  Some(Sexp::list(v))
}

/// The `:use` candidates of a checkpoint: an earlier theorem whose rule did
/// not fire there, by a near-miss (its condition matched against the
/// theorem's hypotheses), then one whose conclusion is the checkpoint's goal
/// (a theorem that is no rule, W003 or `:rule-classes nil`, never fires).
fn use_candidates(prog: &Program, name: &str, cp: &Checkpoint, thm_vars: &[Sym]) -> Vec<Sexp> {
  let earlier = earlier_thms(prog, name);
  let mut out = vec![];
  for (r, cond) in &cp.near_rules {
    let Some(thm) = earlier.iter().find(|t| &*t.name == r.as_str()) else { continue };
    let vars: Vec<Sym> = thm.params.iter().map(|p| p.name.clone()).collect();
    let Some(body) = thm.src.as_list().and_then(|l| l.get(3)) else { continue };
    let (hs, _) = hyps_concl(body);
    for h in &hs {
      let mut b = vec![];
      if pmatch(h, cond, &vars, &mut b) {
        out.extend(instance(prog, cp, thm_vars, thm, b));
        break;
      }
    }
  }
  for thm in &earlier {
    let vars: Vec<Sym> = thm.params.iter().map(|p| p.name.clone()).collect();
    let Some(body) = thm.src.as_list().and_then(|l| l.get(3)) else { continue };
    let (hs, c) = hyps_concl(body);
    let mut b = vec![];
    if !pmatch(&c, &cp.goal, &vars, &mut b) {
      continue;
    }
    // (the hypotheses bind the variables the conclusion does not have, from the checkpoint's)
    for h in &hs {
      for ch in &cp.hyps {
        if pmatch(h, ch, &vars, &mut b) {
          break;
        }
      }
    }
    out.extend(instance(prog, cp, thm_vars, thm, b));
  }
  out.into_iter().map(|u| Sexp::list(vec![u])).collect()
}

/// The `:induct` candidates: the waterfall's induction candidates for the
/// theorem's goal (`Prover::induction_candidates`), best first, as hints, but
/// the first, which the waterfall took (unless a hint chose another); then
/// the calls with an argument that is no variable generalized to one of its
/// variables, and the calls merged into a candidate, each alone.
fn induct_candidates(prog: &Program, name: &str) -> Vec<Sexp> {
  // (outside the checked semantics, a prover of its own: should it fail on
  // a program the session handles, there are no induction hints, quietly)
  let hook = std::panic::take_hook();
  std::panic::set_hook(Box::new(|_| {}));
  let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| induct_candidates1(prog, name)));
  std::panic::set_hook(hook);
  if debug() && r.is_err() {
    eprintln!("[advise] {name}: no induction candidates (the prover failed)");
  }
  let (mut out, more) = r.ok().flatten().unwrap_or_default();
  let hinted = prog.thms.get(name).is_some_and(|s| s.for_goal("Goal").any(|h| matches!(h, crate::hints::Hint::Induct(_))));
  if !hinted && !out.is_empty() {
    out.remove(0);
  }
  out.extend(more);
  out
}

fn induct_candidates1(prog: &Program, name: &str) -> Option<(Vec<Sexp>, Vec<Sexp>)> {
  use crate::kernel::{Ctx, Node, VarInfo, E};
  use crate::logic::{mangle, Logic};
  let p = prog.props.get(name)?.clone();
  let mut lg0 = Logic::new(prog).ok()?;
  // (as the session sets up a theorem: its defs admitted, then the prover's defs refreshed)
  let mut pr = crate::prover::Prover::new(&mut lg0);
  let mut calls = vec![];
  crate::elab::walk(&p.body, &mut |x| {
    if let crate::elab::ExprK::Call { name, .. } = &x.k {
      calls.push(name.clone());
    }
  });
  for c in calls {
    pr.admit(&c).ok()?;
  }
  pr.refresh_defs();
  let lg = &mut *pr.lg;
  let (obj, fun) = (lg.obj(), lg.env.sort_id("fun"));
  let keys = lg.template_keys(&p.params);
  let vals: Vec<&crate::elab::Param> = p.params.iter().filter(|q| !q.ty.is_template()).collect();
  let mut vinfo: Vec<VarInfo> = keys.iter().map(|k| VarInfo { name: Logic::fun_var_name(k), sort: fun, bound: false }).collect();
  vinfo.extend(vals.iter().map(|q| VarInfo { name: format!("v_{}", mangle(&q.name)), sort: obj, bound: false }));
  vinfo.push(VarInfo { name: "w".into(), sort: obj, bound: true });
  let mut cx = Ctx::new(&lg.env, vinfo);
  let wv = cx.var(cx.vars.len() - 1);
  lg.st.lam_var = Some((cx.id, wv));
  let mut names: Vec<Sym> = keys.clone();
  names.extend(vals.iter().map(|q| q.name.clone()));
  let sc: Vec<(Sym, E)> = names.iter().enumerate().map(|(i, n)| (n.clone(), cx.var(i))).collect();
  let mut hyps = vec![];
  for (i, q) in vals.iter().enumerate() {
    let v = cx.var(keys.len() + i);
    if let Some(h) = lg.type_hyp(&mut cx, &q.ty, v).ok()? {
      hyps.push(h);
    }
  }
  let mut goal = lg.term(&mut cx, &p.body, &sc, &[]).ok()?;
  for &h in hyps.iter().rev() {
    goal = cx.app_n(&lg.env, "IMPLIES", &[h, goal]).ok()?;
  }
  let defs: HashMap<String, Sym> = prog.defs.keys().map(|k| (format!("c_{}", mangle(k)), k.clone())).collect();
  pr.refresh_defs();
  let cands = pr.induction_candidates(&mut cx, goal, hyps.len()).ok()?;
  fn src(cx: &Ctx, terms: &[crate::kernel::Term], defs: &HashMap<String, Sym>, names: &[Sym], e: E) -> Option<Sexp> {
    match cx.node(e) {
      Node::Var(i) => names.get(*i as usize).map(|n| Sexp::Sym(n.clone())),
      Node::App(t, xs) => {
        let mut v = vec![Sexp::Sym(defs.get(&terms[*t as usize].name)?.clone())];
        for &a in xs.iter() {
          v.push(src(cx, terms, defs, names, a)?);
        }
        Some(Sexp::list(v))
      }
      _ => None,
    }
  }
  let terms = &pr.lg.env.terms;
  let call = |f: u32, args: &[E]| -> Option<Sexp> {
    if terms[f as usize].name.starts_with("p_") {
      // (a type predicate's scheme: induction on the variable's type)
      return args.last().and_then(|&a| src(&cx, terms, &defs, &names, a)).filter(|x| x.as_sym().is_some());
    }
    let mut v = vec![Sexp::Sym(defs.get(&terms[f as usize].name)?.clone())];
    for &a in args {
      v.push(src(&cx, terms, &defs, &names, a)?);
    }
    Some(Sexp::list(v))
  };
  // (a candidate that cannot be written in source keeps its place, so the first is still the waterfall's)
  let primary: Vec<Sexp> = cands.iter().map(|c| call(c.f, &c.args).unwrap_or_else(|| Sexp::sym("_"))).collect();
  // the calls merged into a scheme, each a scheme of its own; then each call
  // with an argument that is no variable, that argument replaced by a
  // variable of it (an accumulator generalized: `(rva xs ys)` for
  // `(rva xs (app ys zs))`)
  let mut more: Vec<Sexp> = vec![];
  let all: Vec<(u32, &[E])> = cands.iter().flat_map(|c| std::iter::once((c.f, &c.args[..])).chain(c.merged.iter().map(|(g, a)| (*g, &a[..])))).collect();
  for (f, args) in &all {
    let Some(x) = call(*f, args).filter(|x| x.as_list().is_some()) else { continue };
    let l = x.as_list().unwrap();
    let mut v = l.to_vec();
    let mut changed = false;
    for i in 1..v.len() {
      if v[i].as_list().is_none() {
        continue;
      }
      let mut at = BTreeSet::new();
      atoms(&v[i], &mut at);
      if let Some(a) = names.iter().find(|n| at.contains(&n.to_string()) && !l[1..].iter().any(|y| y.is_sym(n))) {
        v[i] = Sexp::Sym(a.clone());
        changed = true;
      }
    }
    if changed {
      more.push(Sexp::list(v));
    }
  }
  // (a merged type predicate inducts on the variable its scheme already steps)
  for (f, args) in &all {
    if !cands.iter().any(|c| c.f == *f && c.args[..] == **args) {
      more.extend(call(*f, args).filter(|x| x.as_list().is_some()));
    }
  }
  Some((primary, more))
}

/// The hint candidates, in order: the other induction schemes; disabling a
/// rule that looped or near-missed, or a def that opened most; then per
/// checkpoint `:use` of a theorem whose rule did not fire; at most
/// [`MAX_HINTS_OF_KIND`] of each kind, none twice.
pub(crate) fn hint_candidates(prog: &Program, name: &str, cps: &[Checkpoint]) -> Vec<HintEdit> {
  let thm_vars: Vec<Sym> = prog.props.get(name).map(|p| p.params.iter().map(|q| q.name.clone()).collect()).unwrap_or_default();
  let mut kinds: [Vec<HintEdit>; 3] = Default::default();
  let on = |goal: &str, key: &'static str, val: Sexp| HintEdit { goal: goal.to_string(), key, val };
  for t in induct_candidates(prog, name) {
    if !t.is_sym("_") {
      kinds[0].push(on("Goal", ":induct", t));
    }
  }
  for cp in cps {
    let names = cp.looped.iter().chain(cp.near_rules.iter().map(|(n, _)| n)).chain(&cp.opened);
    for n in names.filter(|n| n.as_str() != name && (prog.thms.contains_key(n.as_str()) || prog.defs.contains_key(n.as_str()))) {
      kinds[1].push(on("Goal", ":in-theory", app("disable", vec![Sexp::sym(n)])));
    }
  }
  for cp in cps {
    let Some(g) = hint_goal(&cp.goal_name) else { continue };
    for u in use_candidates(prog, name, cp, &thm_vars) {
      kinds[2].push(on(&g, ":use", u));
    }
  }
  let mut out: Vec<HintEdit> = vec![];
  for (k, hs) in kinds.into_iter().enumerate() {
    let mut n = 0;
    for h in hs {
      if n < MAX_HINTS_OF_KIND[k] && !out.contains(&h) {
        out.push(h);
        n += 1;
      }
    }
  }
  out
}

// ---------------------------------------------------------------------------
// Edits of the file's text (M6.2, M6.4): everything else is kept as it is.

/// The spans of the elements of the list that opens at `open` (a `(`), and
/// the position of its `)`. A `'` is an element of its own, as the reader has it.
fn elements(text: &str, open: usize) -> Option<(Vec<(usize, usize)>, usize)> {
  let b = text.as_bytes();
  let mut i = open + 1;
  let mut out = vec![];
  loop {
    while i < b.len() && (b[i].is_ascii_whitespace() || b[i] == b';') {
      if b[i] == b';' {
        while i < b.len() && b[i] != b'\n' {
          i += 1;
        }
      } else {
        i += 1;
      }
    }
    match b.get(i)? {
      b')' => return Some((out, i)),
      b'(' => {
        let (_, close) = elements(text, i)?;
        out.push((i, close + 1));
        i = close + 1;
      }
      b'"' => {
        let s = i;
        i += 1;
        while *b.get(i)? != b'"' {
          i += if b[i] == b'\\' { 2 } else { 1 };
        }
        i += 1;
        out.push((s, i));
      }
      _ => {
        let s = i;
        while i < b.len() && !matches!(b[i], b'(' | b')' | b'"' | b';') && !b[i].is_ascii_whitespace() {
          i += 1;
        }
        out.push((s, i));
      }
    }
  }
}

/// The text with a hint added to the theorem's `:hints`: a new `:hints`
/// option, a new goal in it, a new key on the goal, or the value merged into
/// the key's (`:use`, `:expand`, `:cases` take more items; `:induct`'s is
/// replaced; `(disable ..)` takes more names). None when it cannot be added.
pub(crate) fn with_hint(text: &str, name: &str, h: &HintEdit) -> Option<String> {
  let (at, _) = find_form(text, name)?;
  let (els, close) = elements(text, at)?;
  let tok = |(s, e): (usize, usize)| &text[s..e];
  let splice = |s: usize, e: usize, new: &str| format!("{}{}{}", &text[..s], new, &text[e..]);
  let val = crate::syntax::show(&h.val);
  let entry = format!("({} {} {})", crate::syntax::json_string(&h.goal), h.key, val);
  let Some(hi) = els.iter().position(|&sp| tok(sp) == ":hints") else {
    return Some(splice(close, close, &format!("\n  :hints ({entry})")));
  };
  let &(ls, _) = els.get(hi + 1)?;
  let (goals, gclose) = elements(text, ls)?;
  for &(gs, _) in &goals {
    let Some((ges, geclose)) = elements(text, gs) else { continue };
    let Some(first) = ges.first() else { continue };
    let gname = crate::syntax::read(tok(*first), "hint").ok()?;
    if !matches!(gname.first(), Some(Sexp::Str(s)) if s.eq_ignore_ascii_case(&h.goal)) {
      continue;
    }
    let Some(ki) = ges.iter().position(|&sp| tok(sp).eq_ignore_ascii_case(h.key)) else {
      return Some(splice(geclose, geclose, &format!(" {} {}", h.key, val)));
    };
    let &(vs, ve) = ges.get(ki + 1)?;
    let items: Vec<String> = h.val.as_list()?.iter().map(crate::syntax::show).collect();
    return match h.key {
      ":induct" => Some(splice(vs, ve, &val)),
      ":in-theory" => {
        let old = crate::syntax::read(tok((vs, ve)), "hint").ok()?;
        (old.first()?.head() == Some("disable")).then(|| splice(ve - 1, ve - 1, &format!(" {}", items[1..].join(" "))))
      }
      _ => {
        // (a single item, `:use thm` or `:expand (f x)`, becomes a list of items)
        let old = crate::syntax::read(tok((vs, ve)), "hint").ok()?;
        let old = old.first()?;
        let listed = match h.key {
          ":use" => old.as_list().is_some() && old.head() != Some(":instance"),
          ":expand" => old.as_list().is_some_and(|l| l.first().is_some_and(|x| x.as_list().is_some())),
          _ => true,
        };
        if listed {
          Some(splice(ve - 1, ve - 1, &format!(" {}", items.join(" "))))
        } else {
          Some(splice(vs, ve, &format!("({} {})", tok((vs, ve)), items.join(" "))))
        }
      }
    };
  }
  Some(splice(gclose, gclose, &format!(" {entry}")))
}

/// How many candidates the advisor may prove (each is a run of the
/// committed check on a scratch copy): its bound in time.
pub const BUDGET: usize = 12;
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
fn find_form(text: &str, name: &str) -> Option<(usize, usize)> { find_forms(text, name).map(|(f, _)| f) }

/// The theorem's form, and the top-level form it is in (itself, or its
/// `(mutual ..)` group: lemmas go before the group, and the group is checked
/// as one).
fn find_forms(text: &str, name: &str) -> Option<((usize, usize), (usize, usize))> {
  let b = text.as_bytes();
  let (mut depth, mut i, mut start) = (0usize, 0usize, None);
  let (mut top, mut in_mutual) = (0usize, false);
  let mut found: Option<(usize, usize)> = None;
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
        let mut w = text[i + 1..].split(|c: char| c.is_whitespace() || c == '(' || c == ')').filter(|x| !x.is_empty());
        let head = w.next();
        if depth == 0 {
          top = i;
          in_mutual = head == Some("mutual");
        }
        if (depth == 0 || (depth == 1 && in_mutual)) && head == Some("defthm") && w.next() == Some(name) {
          start = Some((i, depth));
        }
        depth += 1;
      }
      b')' => {
        depth = depth.saturating_sub(1);
        if let Some((s, d)) = start {
          if depth == d && found.is_none() {
            found = Some((s, i + 1));
          }
        }
        if depth == 0 {
          if let Some(f) = found {
            return Some((f, (top, i + 1)));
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

/// `provable advise FILE NAME`: what it prints, and whether it found an edit
/// (or the theorem proves already).
pub fn advise(file: &str, name: &str, opts: &AdviseOptions, print: &mut dyn FnMut(&Sexp)) -> Result<bool> {
  use crate::suggest::{Budget, Mode, Verifier};
  let path = Path::new(file);
  let text = std::fs::read_to_string(path).map_err(|e| Error::new(file, "E002", format!("no file {file}: {e}")))?;
  // (the trials edit the text as sexpr: a pythonic file is advised on as its conversion)
  let text = if crate::doc::syntax_of(&text) == crate::doc::Syntax::Pythonic { crate::doc::convert(&text, file, crate::doc::Syntax::Sexpr)? } else { text };
  let (prog0, _) = load(path, &text)?;
  // (a theorem of a mutual group: the lemmas before the group, checked to its end)
  let (Some((_, (at, end))), true) = (find_forms(&text, name), prog0.thms.contains_key(name)) else {
    return Err(Error::new(name, "E002", format!("{name} is not a defthm of {file}")));
  };
  let head = |rest: Vec<Sexp>| {
    let mut v = vec![Sexp::sym(if opts.candidates { "candidates" } else { "advise" }), Sexp::sym(name)];
    v.extend(rest);
    Sexp::list(v)
  };
  let mut budget = Budget::advise();
  budget.lemmas = opts.budget;
  budget.more_lemmas = budget.more_lemmas.min(opts.budget);
  // (breadth one: a lemma that proves and clears its checkpoint but leaves
  // the theorem open is kept, and the next round's checkpoints give the next)
  let mut stack: Vec<Sexp> = vec![];
  let mut tried = 0usize;
  let mut found: Option<(Vec<Sexp>, Sexp)> = None;
  let mut hint: Option<(HintEdit, Sexp)> = None;
  for round in 0..MAX_LEMMAS {
    let cur = with_lemmas(&text, at, &stack);
    let (prog, id) = load(path, &cur)?;
    // the shared pipeline: the check up to the theorem, its checkpoints with
    // the full mode's candidates, then the trials on the checker as it is
    let mut st = crate::gate::Stepper::new(&prog, id, None, false, false);
    st.set_suggest_mode(Mode::Full);
    let Some(k) = st.unit_named(&prog, name) else { return Err(Error::new(name, "E002", format!("{name} is not a defthm of {file}"))) };
    let mut out = crate::gate::StepOutput::default();
    let mut lines: Vec<Sexp> = vec![];
    for _ in 0..=k {
      let Some(o) = st.step(&prog, &mut |_| {}) else { break };
      lines.extend(o.status.iter().cloned());
      out = o;
    }
    let mut gate = vec![Sexp::sym("gate")];
    gate.extend(lines);
    let gate = [Sexp::list(gate)];
    // (the lemmas kept must prove)
    if stack.iter().any(|l| !matches!(status(&gate, &l.as_list().unwrap()[1].to_string()), Some(("proven", _)))) {
      break;
    }
    match status(&gate, name) {
      Some(("proven", _)) if round == 0 => {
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
    if opts.candidates {
      let mut v = vec![];
      for cp in out.printed.iter().filter(|x| x.head() == Some("checkpoint")) {
        let l = cp.as_list().unwrap();
        let get = |k: &str| l.iter().position(|y| y.is_sym(k)).and_then(|i| l.get(i + 1));
        for s in get(":suggest").and_then(Sexp::as_list).unwrap_or(&[]) {
          let Some(sl) = s.as_list().filter(|_| s.head() == Some("lemma")) else { continue };
          let by = sl.iter().position(|y| y.is_sym(":by")).and_then(|i| sl.get(i + 1)).cloned().unwrap_or_else(|| Sexp::sym("goal"));
          v.push(Sexp::list(vec![Sexp::sym("lemma"), sl[1].clone(), Sexp::sym(":from"), get(":goal-name").cloned().unwrap_or_else(|| Sexp::str("")), Sexp::sym(":by"), by]));
        }
      }
      print(&head(v));
      return Ok(false);
    }
    let mut v = Verifier::new(&prog, name, &out.printed, budget.clone());
    while v.step(&mut st, &prog).is_some() {}
    tried += v.tried;
    if debug() {
      for it in &v.items {
        eprintln!("[advise] {name} round {}: {}", round + 1, crate::syntax::show(&it.checked()));
      }
    }
    let (_, bh) = v.best();
    if round == 0 {
      hint = bh.and_then(|i| Some((i.hint.clone()?, i.checked())));
    }
    let ranked = v.ranked();
    if let Some(l) = ranked.iter().find(|i| i.out.as_ref().is_some_and(|o| o.thm_proves && o.lemma_proves == Some(true))) {
      let mut ls = stack.clone();
      ls.push(l.defthm().unwrap().clone());
      // the edited file up to the theorem, with mm0-c's verdict
      let scratch = with_lemmas(&text, at, &ls);
      if verdict_ok(path, &scratch[..end + scratch.len() - text.len()]) {
        found = Some((ls, l.out.as_ref().map(|_| l.checked()).unwrap()));
      }
      break;
    }
    match ranked.iter().find(|i| i.out.as_ref().is_some_and(|o| o.clears && o.lemma_proves == Some(true))) {
      Some(l) if round + 1 < MAX_LEMMAS => stack.push(l.defthm().unwrap().clone()),
      _ => break,
    }
  }
  // (a hint: on the theorem's own :hints, checked by mm0-c too)
  let hint = hint.filter(|(h, _)| {
    let Some(scratch) = with_hint(&text, name, h) else { return false };
    let Some((_, (_, e2))) = find_forms(&scratch, name) else { return false };
    verdict_ok(path, &scratch[..e2])
  });
  if found.is_none() && hint.is_none() {
    print(&head(vec![Sexp::sym(":tried"), Sexp::num(tried as u64)]));
    return Ok(false);
  }
  // (lemmas before hints; each with what was checked)
  let checked = |x: &Sexp| x.as_list().and_then(|l| l.iter().position(|y| y.is_sym(":checked")).and_then(|i| l.get(i + 1))).cloned();
  let mut lines: Vec<Sexp> = vec![];
  if let Some((ls, item)) = found {
    let mut v = vec![Sexp::sym(if ls.len() == 1 { "lemma" } else { "lemmas" })];
    v.extend(ls);
    if let Some(c) = checked(&item) {
      v.extend([Sexp::sym(":checked"), c]);
    }
    lines.push(Sexp::list(v));
  }
  if let Some((h, item)) = hint {
    let mut v = h.to_sexp().as_list().unwrap().to_vec();
    if let Some(c) = checked(&item) {
      v.extend([Sexp::sym(":checked"), c]);
    }
    lines.push(Sexp::list(v));
  }
  print(&head(lines));
  Ok(true)
}

/// `PROVABLE_ADVISE_DEBUG=1`: each candidate proved, on stderr.
fn debug() -> bool { std::env::var_os("PROVABLE_ADVISE_DEBUG").is_some() }

/// `provable check --verdict` on a text for the file: mm0-c accepts what it proves.
fn verdict_ok(path: &Path, text: &str) -> bool {
  let Some(out) = check(path, text, None, true) else { return false };
  let v = out.iter().find(|x| x.head() == Some("verdict"));
  let ok = v.is_some_and(|x| !x.as_list().unwrap().iter().any(|y| y.head() == Some("rejected")));
  if !ok {
    eprintln!("provable advise: mm0-c did not accept the edited file: {}", v.map(crate::syntax::pretty).unwrap_or_default());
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
    let g = "(mutual\n  (defthm a ((x Nat)) (= x x))\n  (defthm b ((y Nat)) (= y y)))\n";
    let ((a2, b2), (c2, d2)) = find_forms(g, "b").unwrap();
    assert_eq!(&g[a2..b2], "(defthm b ((y Nat)) (= y y))");
    assert_eq!((c2, d2), (0, g.len() - 1));
    let s = with_lemmas(text, a, &[r("(defthm l ((n Nat)) (= n n))")]);
    assert!(s.contains("(defthm l ((n Nat)) (= n n))\n(defthm t1 "), "{s}");
  }

  #[test]
  fn adds_a_hint_keeping_the_text() {
    let h = |goal: &str, key: &'static str, val: &str| HintEdit { goal: goal.into(), key, val: r(val) };
    let t = "; c\n(defthm t1 ((n Nat))\n  (= n n)) ; after\n(defthm t2 ((n Nat)) (= n n))\n";
    // no :hints yet
    assert_eq!(with_hint(t, "t1", &h("Goal", ":induct", "n")).unwrap(), "; c\n(defthm t1 ((n Nat))\n  (= n n)\n  :hints ((\"Goal\" :induct n))) ; after\n(defthm t2 ((n Nat)) (= n n))\n");
    let t = "(defthm t1 ((n Nat)) (= n n)\n  :hints ((\"goal\" :do-not '(generalize) :use (a)) (\"Subgoal *1/2\" :in-theory (disable r)))\n  :otf-flg t)";
    let w = |g: &str, k: &'static str, v: &str| with_hint(t, "t1", &h(g, k, v)).unwrap();
    // a new key on a goal (its name in any case), a value merged, a new goal
    assert!(w("Goal", ":induct", "(f n)").contains("(\"goal\" :do-not '(generalize) :use (a) :induct (f n))"), "{}", w("Goal", ":induct", "(f n)"));
    assert!(w("Goal", ":use", "((:instance b (x n)))").contains(":use (a (:instance b (x n))))"));
    assert!(w("Subgoal *1/2", ":in-theory", "(disable s)").contains(":in-theory (disable r s))"));
    assert!(w("Subgoal *1/1", ":use", "(b)").contains("(disable r)) (\"Subgoal *1/1\" :use (b)))\n  :otf-flg t)"));
    // :induct replaces the one there
    let t2 = w("Goal", ":induct", "(f n)");
    let t3 = with_hint(&t2, "t1", &h("Goal", ":induct", "(g n)")).unwrap();
    assert!(t3.contains(":induct (g n))") && !t3.contains("(f n)"), "{t3}");
  }

  #[test]
  fn uses_a_theorem_that_is_no_rule() {
    let src = "(defun all-lt ((xs (List Nat)) (b Nat)) Bool (match xs (nil true) ((cons h t) (and (< h b) (all-lt t b)))))
      (defthm all-lt-mono ((xs (List Nat)) (a Nat) (b Nat)) (implies (and (all-lt xs b) (<= b a)) (all-lt xs a)))
      (defthm all-lt-succ ((xs (List Nat)) (k Nat)) (implies (all-lt xs k) (all-lt xs (+ k 1))))";
    // (the text is the overlay's: nothing is read from disk)
    let (prog, _) = load(Path::new("/provable-advise-test/main.provable"), src).unwrap();
    let cp = Checkpoint {
      goal_name: "Goal'".into(),
      hyps: vec![r("(all-lt xs k)")],
      goal: r("(all-lt xs (+ 1 k))"),

      wheres: vec![],
      near_rules: vec![],
      looped: vec![],
      opened: vec![],
    };
    let hs: Vec<String> = hint_candidates(&prog, "all-lt-succ", &[cp]).iter().map(|h| h.to_sexp().to_string()).collect();
    assert!(hs.contains(&"(hint (\"Goal\" :use ((:instance all-lt-mono (a (+ 1 k)) (b k)))))".to_string()), "{hs:?}");
  }
}
