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

/// `canon check FILE --only NAMES` on a text for FILE: everything it prints.
fn check_only(path: &Path, text: &str, names: &[String]) -> Result<Vec<Sexp>> {
  let (prog, id) = load(path, text)?;
  let mut out = vec![];
  let opts = GateOptions { only: Some(names.to_vec()), ..GateOptions::default() };
  gate_with(&prog, id, &opts, &mut |x| out.push(x.clone()));
  Ok(out)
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

/// The statement `(implies (and hyps) goal)`, its equation oriented with the
/// larger side on the left (the side a rule rewrites).
fn statement(hyps: &[Sexp], goal: &Sexp) -> Sexp {
  let goal = match goal.as_list() {
    Some([h, a, b]) if h.is_sym("=") && size(b) > size(a) => app("=", vec![b.clone(), a.clone()]),
    _ => goal.clone(),
  };
  match hyps {
    [] => goal,
    [h] => app("implies", vec![h.clone(), goal]),
    _ => app("implies", vec![app("and", hyps.to_vec()), goal]),
  }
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
    x.as_sym().is_some_and(|s| !matches!(s, "true" | "false" | "nil") && !self.prog.ctors.contains_key(s) && !self.prog.defs.contains_key(s))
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

/// The hypotheses that share a variable with the goal.
fn relevant(g: &Gen<'_>, hyps: &[Sexp], goal: &Sexp) -> Vec<Sexp> {
  let mut gv = BTreeSet::new();
  atoms(goal, &mut gv);
  gv.retain(|a| g.is_var(&Sexp::sym(a)));
  hyps
    .iter()
    .filter(|h| {
      let mut hv = BTreeSet::new();
      atoms(h, &mut hv);
      hv.iter().any(|a| gv.contains(a))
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
      tiers[0].push(statement(&[], &g));
      tiers[1].push(statement(&relevant(&gn, &hs, &g), &g));
    }
    // a fertilized clause is a new clause even ungeneralized
    if k > 0 {
      tiers[2].push(statement(&[], goal));
      tiers[2].push(statement(&relevant(&gn, hyps, goal), goal));
    }
  }
  let mut out: Vec<Candidate> = tiers.into_iter().flatten().map(|body| Candidate { body, from: cp.goal_name.clone(), by: "generalize" }).collect();
  for c in &cp.near {
    if !c.is_sym("true") {
      out.push(Candidate { body: statement(&relevant(&gn, &cp.hyps, c), c), from: cp.goal_name.clone(), by: "near-miss" });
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

pub struct AdviseOptions {
  /// Print the candidates, unverified (M6.1).
  pub candidates: bool,
}

/// `canon advise FILE NAME`: what it prints, and whether it found an edit
/// (or the theorem proves already).
pub fn advise(file: &str, name: &str, opts: &AdviseOptions, print: &mut dyn FnMut(&Sexp)) -> Result<bool> {
  let path = Path::new(file);
  let text = std::fs::read_to_string(path).map_err(|e| CanonError::new(file, "E002", format!("no file {file}: {e}")))?;
  let (mut prog, _) = load(path, &text)?;
  if !prog.thms.contains_key(name) {
    return Err(CanonError::new(name, "E002", format!("{name} is not a defthm of {file}")));
  }
  let out = check_only(path, &text, &[name.to_string()])?;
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
  let mut cands: Vec<Candidate> = vec![];
  for cp in checkpoints(&out, name) {
    for c in candidates_of(&prog, &thm_vars, &cp) {
      if !trivial(&c.body) && !cands.iter().any(|d| d.body == c.body) {
        cands.push(c);
      }
    }
  }
  let lname = lemma_name(&prog, name, 1);
  let mut lines = vec![];
  for c in &cands {
    if let Some((d, _, _)) = defthm(&mut prog, name, &lname, &c.body) {
      lines.push(Sexp::list(vec![Sexp::sym("lemma"), d, Sexp::sym(":from"), Sexp::str(&c.from), Sexp::sym(":by"), Sexp::sym(c.by)]));
    }
  }
  print(&head(lines));
  Ok(false)
}
