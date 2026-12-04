//! The suggestions of a failed theorem (docs/language.md, Feedback,
//! `:suggest`), by ACL2's Method: the key checkpoint is the next lemma to
//! prove. One pipeline, shared by `provable check`, the editor and `provable advise`.
//!
//! The fast steps, in every check ([`lemma_candidates`], for each checkpoint):
//! 1. **The checkpoint's goal is a lemma**: alone, else under the fewest of
//!    the checkpoint's hypotheses it needs.
//! 2. **Generalized**: the goal cross-fertilized with an equality hypothesis
//!    (the induction hypothesis, one side for the other), and each subterm
//!    that occurs twice or more, or the stuck call, replaced by a variable;
//!    then the facts that near-misses and stuck calls suggest. Every
//!    candidate must pass 2,000 tests.
//!    Then (step 2b) **about terms the checkpoint does not show**, after
//!    all of those, with tests of their own ([`freed`], [`shapes`], [`side_conditioned`]):
//!    the theorem with a constant argument freed (an accumulator, a stack),
//!    the usual shapes of a lemma about two of the case's defs, and the goal
//!    generalized under a side condition against a measure. The full steps
//!    try them with steps of their own ([`Budget::more`]).
//! 3. **Oriented as a rewrite rule**: the left side a call (the call the
//!    simplifier could not open first), the right side without an instance of
//!    it and with no variable the left side and hypotheses lack. A candidate
//!    no orientation makes a rule is dropped. Its variables are renamed
//!    after the theorem's ([`clean_names`]).
//!
//! The full steps, when asked (`provable check --suggest full`, the editor on
//! demand, `provable advise`; [`Verifier`]), each a trial on the checker as it
//! is just after the failed theorem, which puts everything back after it
//! ([`crate::gate::Stepper::trial`]):
//! 4. **Does it help?** The theorem is proved again with the lemma as a rule
//!    (assumed, when it does not prove): it proves, or the checkpoint the
//!    lemma came from is gone, or neither.
//! 5. **Does the lemma prove?** It is proved first, within a small budget.
//! 6. **Hints last**: a hint is printed only when its trial proves the theorem.
//!
//! The ranking: makes the theorem prove, then clears its checkpoint, then
//! tested only; at each, a lemma that proves as it is first.

use crate::elab::Program;
use crate::gate::Stepper;
use crate::proof::Status;
use crate::report::{self as rp, Blocked, Subject};
use crate::syntax::{Sexp, Sym};
use std::collections::{BTreeSet, HashMap, HashSet};

/// How much of the pipeline a failed theorem's checkpoints run.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Mode {
  /// The fast steps: tested lemmas, no hints.
  #[default]
  Fast,
  /// Those, with the hints and lemma sources the full check verifies
  /// (`:unchecked-hints`, `:by`), which [`Verifier::finish`] takes out.
  Full,
  /// None: a trial, which reads only where the proof is stuck.
  Quiet,
}

/// The lemmas a checkpoint prints in a normal check, and how many a full check verifies.
pub const SHOWN: usize = 3;
pub const FULL_SHOWN: usize = 6;
/// And how many of step 2b's a full check verifies past those.
pub const MORE_SHOWN: usize = 3;
/// How many candidates a checkpoint tests (2,000 cases each), at most.
const MAX_TESTS: usize = 24;

/// The bound on a full check of one theorem's suggestions, in simplifier
/// steps (deterministic: the same file gets the same result).
#[derive(Clone, Debug)]
pub struct Budget {
  /// A candidate lemma's own proof (step 5).
  pub lemma_steps: usize,
  /// The theorem's proof with the candidate (step 4).
  pub thm_steps: usize,
  /// All the trials of one theorem together.
  pub total: usize,
  /// The trials of step 2b's lemmas together, apart from `total`.
  pub more: usize,
  /// How many lemmas and how many hints are tried (and of step 2b's lemmas, apart).
  pub lemmas: usize,
  pub more_lemmas: usize,
  pub hints: usize,
}

impl Budget {
  /// `provable check --suggest full` and the editor: a few seconds a theorem.
  pub fn check() -> Budget { Budget { lemma_steps: 20_000, thm_steps: 50_000, total: 150_000, more: 75_000, lemmas: FULL_SHOWN, more_lemmas: MORE_SHOWN, hints: 4 } }
  /// `provable advise`: the same pipeline, with more of everything.
  pub fn advise() -> Budget { Budget { lemma_steps: crate::waterfall::BUDGET, thm_steps: crate::waterfall::BUDGET, total: 3_000_000, more: 1_000_000, lemmas: 12, more_lemmas: 6, hints: 12 } }
}

/// A candidate lemma's statement, and where it came from (`provable advise --candidates` prints it).
pub struct Cand {
  pub stmt: Sexp,
  pub by: &'static str,
}

fn sym(s: &str) -> Sexp { Sexp::sym(s) }
fn app(h: &str, xs: Vec<Sexp>) -> Sexp {
  let mut v = vec![sym(h)];
  v.extend(xs);
  Sexp::list(v)
}

/// `(implies (and hs) g)`, or `g` without hypotheses.
fn statement(hs: &[Sexp], g: &Sexp) -> Sexp { if hs.is_empty() { g.clone() } else { app("implies", vec![rp::conj(hs), g.clone()]) } }

/// The hypotheses and conclusion of a statement.
fn split(x: &Sexp) -> (Vec<Sexp>, Sexp) {
  match x.as_list() {
    Some([h, hy, c]) if h.is_sym("implies") => {
      let mut hs = match hy.as_list() {
        Some(l) if hy.head() == Some("and") => l[1..].to_vec(),
        _ => vec![hy.clone()],
      };
      let (more, c) = split(c);
      hs.extend(more);
      (hs, c)
    }
    _ => (vec![], x.clone()),
  }
}

fn size(x: &Sexp) -> usize { x.as_list().map_or(1, |l| l.iter().map(size).sum()) }

/// The defs a term calls, without repeats.
fn defs_of(prog: &Program, x: &Sexp, out: &mut BTreeSet<Sym>) {
  if let Some(l) = x.as_list() {
    if let Some(h) = l.first().and_then(Sexp::as_sym).filter(|h| prog.defs.contains_key(*h)) {
      out.insert(h.into());
    }
    l.iter().for_each(|y| defs_of(prog, y, out));
  }
}

/// A call of a def or an interface method: what a rule's left side must be.
fn is_call(prog: &Program, x: &Sexp) -> bool { x.head().is_some_and(|h| prog.defs.contains_key(h) || (h.contains('.') && !h.starts_with('.'))) }

/// The statement up to its variables' names: each renamed by its first occurrence.
fn canonical(prog: &Program, x: &Sexp) -> Sexp {
  let vs = prog.free_names(x);
  let m: HashMap<Sym, Sexp> = vs.iter().enumerate().map(|(i, v)| (v.clone(), sym(&format!("?{i}")))).collect();
  rename(x, &m)
}

/// The same statement, up to names and the order of an equation's sides.
fn same(prog: &Program, a: &Sexp, b: &Sexp) -> bool {
  let turn = |x: &Sexp| {
    let (hs, c) = split(x);
    match c.as_list() {
      Some([e, l, r]) if e.is_sym("=") => statement(&hs, &app("=", vec![r.clone(), l.clone()])),
      _ => x.clone(),
    }
  };
  let ca = canonical(prog, a);
  ca == canonical(prog, b) || ca == canonical(prog, &turn(b))
}

fn rename(x: &Sexp, m: &HashMap<Sym, Sexp>) -> Sexp {
  match x {
    Sexp::Sym(s) => m.get(s).cloned().unwrap_or_else(|| x.clone()),
    Sexp::List(l) => Sexp::list(l.iter().map(|y| rename(y, m)).collect()),
    _ => x.clone(),
  }
}

/// Does `x` match the pattern `p` (its variables `vars`), consistently?
fn pmatch(p: &Sexp, x: &Sexp, vars: &[Sym], b: &mut HashMap<Sym, Sexp>) -> bool {
  if let Some(v) = p.as_sym().filter(|v| vars.iter().any(|w| &**w == *v)) {
    return match b.get(v) {
      Some(y) => y == x,
      None => {
        b.insert(v.into(), x.clone());
        true
      }
    };
  }
  match (p.as_list(), x.as_list()) {
    (Some(a), Some(c)) => a.len() == c.len() && a.iter().zip(c).all(|(q, y)| pmatch(q, y, vars, b)),
    _ => p == x,
  }
}

/// Does a subterm of `x` match the pattern `l`?
fn has_instance(prog: &Program, x: &Sexp, l: &Sexp) -> bool {
  let vars = prog.free_names(l);
  fn go(x: &Sexp, l: &Sexp, vars: &[Sym]) -> bool {
    if pmatch(l, x, vars, &mut HashMap::new()) {
      return true;
    }
    x.as_list().is_some_and(|xs| xs.iter().any(|y| go(y, l, vars)))
  }
  go(x, l, &vars)
}

/// Step 3: the statement as a rewrite rule, or None when it is none. An
/// equation's left side is a call (of the two sides, the stuck call first,
/// then the larger), its right side holds no instance of it unless the rule
/// only permutes (a loop-stopper applies), and every variable of the right
/// side is the left side's or a hypothesis's. Another conclusion must be a
/// call or a comparison: it rewrites to true.
pub fn orient_rule(prog: &Program, stmt: &Sexp, stuck: &[Sexp]) -> Option<Sexp> {
  let (hs, c) = split(stmt);
  let hv: Vec<Sym> = hs.iter().flat_map(|h| prog.free_names(h)).collect();
  match c.as_list() {
    Some([e, a, b]) if e.is_sym("=") => {
      let ok = |l: &Sexp, r: &Sexp| {
        if !is_call(prog, l) {
          return false;
        }
        let lv = prog.free_names(l);
        if !prog.free_names(r).iter().all(|v| lv.contains(v) || hv.contains(v)) {
          return false;
        }
        canonical(prog, l) == canonical(prog, r) || !has_instance(prog, r, l)
      };
      let score = |l: &Sexp, r: &Sexp| (stuck.contains(l), size(l) >= size(r), size(l));
      let mut best: Option<(Sexp, Sexp)> = None;
      for (l, r) in [(a, b), (b, a)] {
        if ok(l, r) && best.as_ref().is_none_or(|(bl, br)| score(l, r) > score(bl, br)) {
          best = Some((l.clone(), r.clone()));
        }
      }
      let (l, r) = best?;
      Some(statement(&hs, &app("=", vec![l, r])))
    }
    _ => {
      let p = match c.as_list() {
        Some([n, p]) if n.is_sym("not") => p,
        _ => &c,
      };
      let cmp = p.head().is_some_and(|h| ["<", "<=", ">", ">="].contains(&h));
      (is_call(prog, p) || cmp).then(|| stmt.clone())
    }
  }
}

/// A candidate that 2,000 tests pass and that says something.
fn passes(prog: &mut Program, s: &Subject<'_>, stmt: &Sexp, tests: &mut usize) -> bool {
  let (_, c) = split(stmt);
  if c.is_sym("true") || matches!(c.as_list(), Some([e, a, b]) if e.is_sym("=") && a == b) {
    return false;
  }
  if *tests >= MAX_TESTS {
    return false;
  }
  *tests += 1;
  let r = rp::test_term(prog, s, stmt);
  if std::env::var_os("PROVABLE_SUGGEST_DEBUG").is_some() {
    eprintln!("[suggest] test {}: {:?}", crate::syntax::show(stmt), r.as_ref().map(|r| (r.ok, r.untestable.is_some())));
  }
  r.is_some_and(|r| r.ok && r.untestable.is_none())
}

/// The compound subterms of a clause that occur twice or more, under the
/// logical connectives, with a variable (in order of first occurrence).
fn repeated(prog: &Program, xs: &[Sexp]) -> Vec<Sexp> {
  fn go(prog: &Program, x: &Sexp, acc: &mut Vec<(Sexp, usize)>) {
    let Some(l) = x.as_list() else { return };
    let connective = l.first().is_some_and(|h| ["and", "or", "not", "implies", "if", "=", "<", "<=", ">", ">=", "+", "-"].iter().any(|c| h.is_sym(c)));
    if !connective && !prog.free_names(x).is_empty() {
      match acc.iter_mut().find(|(y, _)| y == x) {
        Some((_, n)) => *n += 1,
        None => acc.push((x.clone(), 1)),
      }
    }
    l[1..].iter().for_each(|y| go(prog, y, acc));
  }
  let mut acc = vec![];
  xs.iter().for_each(|x| go(prog, x, &mut acc));
  acc.into_iter().filter(|(_, n)| *n >= 2).map(|(t, _)| t).collect()
}

/// A fresh variable for a term, named after its type.
fn fresh(prog: &Program, t: &Sexp, taken: &mut BTreeSet<String>) -> Sexp {
  let ret = t.head().and_then(|h| prog.defs.get(h).map(|d| d.ret.clone()));
  let names: &[&str] = match ret.as_ref().and_then(crate::types::Ty::con_name) {
    Some("List") => &["ys", "zs", "ws", "vs", "us"],
    Some("Nat") | Some("Int") => &["k", "j", "m", "i"],
    Some("Bool") => &["b", "c"],
    _ => &["y", "z", "w"],
  };
  fresh_in(prog, names, taken)
}

/// A fresh variable named from `names`, then numbered.
fn fresh_in(prog: &Program, names: &[&str], taken: &mut BTreeSet<String>) -> Sexp {
  let mut i = 0;
  loop {
    let n = if i < names.len() { names[i].to_string() } else { format!("{}{}", names[0], i - names.len() + 1) };
    if !taken.contains(&n) && !prog.name_taken(&n) {
      taken.insert(n.clone());
      return sym(&n);
    }
    i += 1;
  }
}

/// The hypotheses about the goal's variables only.
fn relevant(prog: &Program, hs: &[Sexp], g: &Sexp) -> Vec<Sexp> {
  let gv = prog.free_names(g);
  hs.iter().filter(|h| prog.free_names(h).iter().all(|v| gv.contains(v))).cloned().collect()
}

/// Steps 1-3 for one checkpoint: the candidate lemmas, tested and oriented, best first.
#[allow(clippy::too_many_arguments)]
pub fn lemma_candidates(prog: &mut Program, s: &Subject<'_>, goal: Option<&Sexp>, hyps: &[Sexp], blocked: &[Blocked], near: &[Sexp], where_: &[(Sym, Sexp)], inducting: bool) -> Vec<Cand> {
  let stuck: Vec<Sexp> = blocked.iter().map(|b| b.term.clone()).collect();
  // (Nat subtraction as Provable Lisp writes it, so that the candidates elaborate)
  // (and an equation of two values of one constructor, which differ in one
  // field, as that field's equation: constructors are injective)
  let goal_n = goal.map(nat_sub).map(|g| injective(prog, &g));
  let goal = goal_n.as_ref();
  let hyps_n: Vec<Sexp> = hyps.iter().map(nat_sub).collect();
  let hyps = &hyps_n[..];
  let mut raw: Vec<Cand> = vec![];
  let mut tests = 0usize;
  let push = |raw: &mut Vec<Cand>, stmt: Sexp, by: &'static str| raw.push(Cand { stmt, by });
  if let Some(goal) = goal {
    // 1. the goal, alone, else under the fewest hypotheses it needs
    let mut base: Option<Vec<Sexp>> = None;
    if passes(prog, s, goal, &mut tests) {
      base = Some(vec![]);
    } else {
      'k: for k in 1..=hyps.len().min(3) {
        for sub in subsets(hyps.len(), k).into_iter().take(8) {
          let hs: Vec<Sexp> = sub.iter().map(|&i| hyps[i].clone()).collect();
          if passes(prog, s, &statement(&hs, goal), &mut tests) {
            base = Some(hs);
            break 'k;
          }
        }
      }
    }
    // (at the top-level goal, not a case of the induction, that is the
    // theorem itself, simplified: no lemma, and nor is it cross-fertilized)
    if let Some(hs) = base.as_ref().filter(|_| inducting) {
      push(&mut raw, statement(hs, goal), "goal");
    }
    // (a case whose goal needs no lemma when its hypotheses contradict: a
    // comparison among them that the others refute, with a call in it, as
    // the condition of an induction hypothesis that failed: its negation
    // under the fewest of the others it needs)
    if inducting {
      let cmp = |h: &Sexp| h.head().is_some_and(|x| ["<", "<=", ">", ">="].contains(&x)) && h.as_list().unwrap()[1..].iter().any(|y| is_call(prog, y) || y.as_list().is_some_and(|l| l.iter().any(|z| is_call(prog, z))));
      let others: Vec<Sexp> = hyps.iter().filter(|h| h.head() == Some("not") && h.as_list().unwrap().get(1).is_some_and(|x| x.head().is_some_and(|y| ["<", "<="].contains(&y)))).cloned().collect();
      let cands: Vec<Sexp> = hyps.iter().filter(|h| cmp(h)).cloned().collect();
      for h in &cands {
        let neg = app("not", vec![h.clone()]);
        for k in 1..=others.len().min(2) {
          let mut hit = false;
          for sub in subsets(others.len(), k).into_iter().take(4) {
            let hs: Vec<Sexp> = sub.iter().map(|&i| others[i].clone()).collect();
            let st = statement(&hs, &neg);
            if passes(prog, s, &st, &mut tests) {
              push(&mut raw, st, "contradiction");
              hit = true;
              break;
            }
          }
          if hit {
            break;
          }
        }
      }
    }
    // 2. generalized: the goal cross-fertilized with each equality
    // hypothesis, and each clause's repeated subterms as variables
    let bh = base.clone().unwrap_or_else(|| hyps.to_vec());
    let mut clauses: Vec<(Vec<Sexp>, Sexp, bool)> = vec![(bh.clone(), goal.clone(), false)];
    for h in hyps {
      let Some([e, a, b]) = h.as_list() else { continue };
      if !e.is_sym("=") {
        continue;
      }
      for (from, to) in [(b, a), (a, b)] {
        if from.as_list().is_none() && to.as_list().is_none() {
          continue;
        }
        let g2 = rp::replace(goal, from, to);
        if g2 != *goal {
          let rest: Vec<Sexp> = bh.iter().filter(|x| *x != h).cloned().collect();
          clauses.push((rest, g2, true));
        }
      }
    }
    let mut taken: BTreeSet<String> = BTreeSet::new();
    for x in hyps.iter().chain(std::iter::once(goal)) {
      prog.free_names(x).iter().for_each(|v| {
        taken.insert(v.to_string());
      });
    }
    taken.extend(s.params.iter().map(|q| q.name.to_string()));
    for (hs, g, fert) in clauses {
      if fert && inducting {
        let st = statement(&relevant(prog, &hs, &g), &g);
        if passes(prog, s, &st, &mut tests) {
          push(&mut raw, st, "fertilize");
        }
      }
      let mut xs = hs.clone();
      xs.push(g.clone());
      let rep = repeated(prog, &xs);
      let maximal: Vec<Sexp> = rep.iter().filter(|t| !rep.iter().any(|u| u != *t && rp::contains_term(u, t))).cloned().collect();
      let mut sets: Vec<Vec<Sexp>> = vec![];
      if !maximal.is_empty() {
        sets.push(maximal);
      }
      for t in &rep {
        if !sets.contains(&vec![t.clone()]) {
          sets.push(vec![t.clone()]);
        }
      }
      for set in sets.iter().take(3) {
        let mut tk = taken.clone();
        let (mut hs2, mut g2) = (hs.clone(), g.clone());
        for t in set {
          let v = fresh(prog, t, &mut tk);
          hs2 = hs2.iter().map(|h| rp::replace(h, t, &v)).collect();
          g2 = rp::replace(&g2, t, &v);
        }
        let st = statement(&relevant(prog, &hs2, &g2), &g2);
        if passes(prog, s, &st, &mut tests) {
          push(&mut raw, st, "generalize");
        }
      }
    }
    // the case folded back: a side over the parts of a value the case took
    // apart, which a call on the whole value equals, replaced by that call,
    // and the value then generalized (`(+ (tm-big-step a) (tm-big-step b))`
    // is `(tm-big-step (plus a b))`, so the case's goal is the lemma
    // `(= (tm-big-step (tm-small-step s)) (tm-big-step s))`)
    if inducting {
      let bh2 = base.clone().unwrap_or_default();
      for st in folded(prog, s, goal, &bh2, where_, &mut tests) {
        push(&mut raw, st, "fold");
      }
    }
    // the induction hypothesis's call generalized, and the stuck call
    if inducting {
      if let Some(c) = rp::ih_lemma(prog, s, goal) {
        push(&mut raw, c, "generalize");
      }
    }
    if let Some(c) = rp::blocked_lemma(prog, s, goal, hyps, blocked) {
      push(&mut raw, c, "generalize");
    }
  }
  // the facts the near-misses and stuck calls suggest
  for cond in near {
    if cond.is_sym("true") {
      continue;
    }
    let fact = match rp::tested(prog, s, cond.clone()) {
      Some(l) => Some(l),
      None => {
        let vs = prog.free_names(cond);
        let rel: Vec<Sexp> = hyps.iter().filter(|h| prog.free_names(h).iter().any(|n| vs.contains(n))).cloned().collect();
        if rel.is_empty() { None } else { rp::tested(prog, s, app("implies", vec![rp::conj(&rel), cond.clone()])) }
      }
    };
    if let Some(l) = fact {
      push(&mut raw, l, "near-miss");
    }
  }
  for b in blocked {
    for l in rp::unfold_lemmas(prog, s, &b.waits_on) {
      push(&mut raw, l, "unfold");
    }
  }
  for cond in near {
    for l in rp::bridge_lemmas(prog, s, cond, hyps) {
      push(&mut raw, l, "near-miss");
    }
  }
  // 2b. lemmas about terms the checkpoint does not show (after the rest,
  // with their own tests): at the first checkpoint, the theorem with a
  // constant freed; at the cases of the induction, the usual shapes of a
  // lemma about two of the case's defs that need no condition, the goal
  // generalized under a side condition, then the shapes under one
  let first = raw.len();
  let mut more_tests = 0usize;
  if !inducting {
    for st in freed(prog, s, &mut more_tests) {
      push(&mut raw, st, "free-constant");
    }
  }
  if let (Some(goal), true) = (goal, inducting) {
    let side = side_conditioned(prog, s, goal, hyps, &mut more_tests);
    let mut terms: Vec<Sexp> = std::iter::once(goal.clone()).chain(hyps.iter().cloned()).chain(near.iter().cloned()).collect();
    terms.extend(s.body.iter().cloned());
    let (plain, cond): (Vec<Sexp>, Vec<Sexp>) = shapes(prog, s, &terms, hyps, &mut more_tests).into_iter().partition(|st| split(st).0.is_empty());
    for st in plain {
      push(&mut raw, st, "shape");
    }
    for st in side {
      push(&mut raw, st, "side-condition");
    }
    for st in cond {
      push(&mut raw, st, "shape");
    }
  }
  // 3. each as a rule, once, and not the theorem itself nor one the file has
  let mut out: Vec<(bool, usize, usize, usize, Cand)> = vec![];
  for (i, c) in raw.into_iter().enumerate() {
    // (a theorem generalized keeps its left side)
    let own = match split(&c.stmt).1.as_list() {
      Some([_, l, _]) if c.by == "free-constant" || c.by == "shape" => vec![l.clone()],
      _ => vec![],
    };
    let Some(st) = orient_rule(prog, &c.stmt, if own.is_empty() { &stuck } else { &own }) else { continue };
    if s.body.as_ref().is_some_and(|b| same(prog, b, &st)) || out.iter().any(|(_, _, _, _, d)| same(prog, &d.stmt, &st)) {
      continue;
    }
    if i >= first && known_theorem(prog, &st) {
      continue;
    }
    // (fewer defs first, then smaller: the likelier to prove on its own)
    let mut ds = BTreeSet::new();
    defs_of(prog, &st, &mut ds);
    // (step 2b's in the order made: the side condition, then the shapes
    // whose call the checkpoint shows)
    let (d, n) = if i >= first { (0, 0) } else { (ds.len(), size(&st)) };
    out.push((i >= first, d, n, i, Cand { stmt: st, by: c.by }));
  }
  out.sort_by_key(|(t, d, n, i, _)| (*t, *d, *n, *i));
  if std::env::var_os("PROVABLE_SUGGEST_DEBUG").is_some() {
    for (_, _, _, _, c) in &out {
      eprintln!("[suggest] candidate {} by {}", crate::syntax::show(&c.stmt), c.by);
    }
  }
  out.into_iter().map(|(_, _, _, _, c)| c).collect()
}

/// How many candidates step 2b tests, at most (apart from [`MAX_TESTS`]).
const MAX_MORE_TESTS: usize = 48;

/// [`passes`], within step 2b's own count.
fn passes_more(prog: &mut Program, s: &Subject<'_>, stmt: &Sexp, tests: &mut usize) -> bool {
  if *tests >= MAX_MORE_TESTS {
    return false;
  }
  // (a candidate of the wrong types is no test)
  let known: Vec<(Sym, crate::types::Ty)> = s.params.iter().map(|q| (q.name.clone(), q.ty.clone())).collect();
  if prog.term_typed(stmt, &known, &s.name).is_err() {
    return false;
  }
  let mut t = 0;
  let ok = passes(prog, s, stmt, &mut t);
  *tests += t;
  ok
}

/// Is the statement one of the file's theorems already, up to names?
fn known_theorem(prog: &Program, st: &Sexp) -> bool {
  let (hs, c) = split(st);
  let norm = |x: &Sexp| cmp_norm(x);
  let (hs, c) = (hs.iter().map(norm).collect::<Vec<_>>(), norm(&c));
  prog.props.values().any(|p| {
    let Some(b) = p.src.as_list().and_then(|l| l.get(3)) else { return false };
    let (ph, pc) = split(b);
    let (ph, pc) = (ph.iter().map(norm).collect::<Vec<_>>(), norm(&pc));
    ph.len() == hs.len() && same(prog, &statement(&ph, &pc), &statement(&hs, &c))
  })
}

/// A comparison as `<` or `<=`: `(>= a b)` and `(not (< a b))` are `(<= b a)`.
fn cmp_norm(x: &Sexp) -> Sexp {
  match x.as_list() {
    Some([o, a, b]) if o.is_sym(">=") => app("<=", vec![b.clone(), a.clone()]),
    Some([o, a, b]) if o.is_sym(">") => app("<", vec![b.clone(), a.clone()]),
    Some([n, y]) if n.is_sym("not") => match y.as_list() {
      Some([o, a, b]) if o.is_sym("<") => app("<=", vec![b.clone(), a.clone()]),
      Some([o, a, b]) if o.is_sym("<=") => app("<", vec![b.clone(), a.clone()]),
      _ => x.clone(),
    },
    _ => x.clone(),
  }
}

/// The defs a term calls, in order of first occurrence.
fn defs_in_order(prog: &Program, x: &Sexp, out: &mut Vec<Sym>) {
  if let Some(l) = x.as_list() {
    if let Some(h) = l.first().and_then(Sexp::as_sym).filter(|h| prog.defs.contains_key(*h)) {
      if !out.iter().any(|d| &**d == h) {
        out.push(h.into());
      }
    }
    l.iter().for_each(|y| defs_in_order(prog, y, out));
  }
}

/// The defs among `ds` that measure a value: one parameter, not a Nat, and a Nat result (`len`).
fn measures(prog: &Program, ds: &[Sym]) -> Vec<Sym> {
  ds.iter().filter(|d| {
    let def = &prog.defs[*d];
    def.params.len() == 1 && def.ret.is_con("Nat") && def.params[0].ty.con_name().is_some_and(|n| n != "Nat")
  }).cloned().collect()
}

/// The arguments of the def calls of `x` at a Nat parameter that are
/// compound terms with a variable, outermost first.
fn nat_args(prog: &Program, x: &Sexp, out: &mut Vec<Sexp>) {
  let Some(l) = x.as_list() else { return };
  let def = l.first().and_then(Sexp::as_sym).and_then(|h| prog.defs.get(h));
  for (k, a) in l.iter().enumerate().skip(1) {
    let at_nat = def.and_then(|d| d.params.get(k - 1)).is_some_and(|p| p.ty.is_con("Nat"));
    if at_nat && a.as_list().is_some() && !prog.free_names(a).is_empty() {
      if !out.contains(a) {
        out.push(a.clone());
      }
    } else {
      nat_args(prog, a, out);
    }
  }
}

/// The goal generalized, as in step 2, with the Nat arguments of its calls
/// also variables, under a side condition that compares such a variable
/// with a measure of a list (`(<= (len ys) k)`), which holds of the terms
/// it replaced under the checkpoint's hypotheses (tested). From
/// `(= (rev xs) (take (len xs) (rev xs)))`, `(implies (<= (len ys) k) (= ys (take k ys)))`.
fn side_conditioned(prog: &mut Program, s: &Subject<'_>, goal: &Sexp, hyps: &[Sexp], tests: &mut usize) -> Vec<Sexp> {
  let mut out = vec![];
  let mut ds = vec![];
  defs_in_order(prog, goal, &mut ds);
  hyps.iter().for_each(|h| defs_in_order(prog, h, &mut ds));
  let ms = measures(prog, &ds);
  if ms.is_empty() {
    return out;
  }
  let mut nats = vec![];
  nat_args(prog, goal, &mut nats);
  if nats.is_empty() {
    return out;
  }
  let mut taken: BTreeSet<String> = BTreeSet::new();
  for x in hyps.iter().chain(std::iter::once(goal)) {
    prog.free_names(x).iter().for_each(|v| {
      taken.insert(v.to_string());
    });
  }
  taken.extend(s.params.iter().map(|q| q.name.to_string()));
  // (the Nat arguments, then the repeated terms that are left)
  let mut subst: Vec<(Sexp, Sexp)> = vec![];
  let mut g = goal.clone();
  let mut nat_vars = vec![];
  for t in &nats {
    if !rp::contains_term(&g, t) {
      continue;
    }
    let v = fresh_in(prog, &["k", "j", "m", "i"], &mut taken);
    g = rp::replace(&g, t, &v);
    nat_vars.push(v.clone());
    subst.push((v, t.clone()));
  }
  let rep = repeated(prog, std::slice::from_ref(&g));
  for t in rep.iter().filter(|t| !rep.iter().any(|u| u != *t && rp::contains_term(u, t))) {
    let mut tk = taken.clone();
    let v = fresh(prog, t, &mut tk);
    taken.insert(v.to_string());
    g = rp::replace(&g, t, &v);
    subst.push((v, t.clone()));
  }
  // (first with the calls left in the arguments of the goal's calls
  // variables too: `(drop k (rev xs))` as `(drop k ys)`; else without)
  let mut calls = vec![];
  call_args(prog, &g, &mut calls);
  if !calls.is_empty() {
    let (mut g2, mut subst2, mut tk) = (g.clone(), subst.clone(), taken.clone());
    for t in &calls {
      let mut tk2 = tk.clone();
      let v = fresh(prog, t, &mut tk2);
      tk.insert(v.to_string());
      g2 = rp::replace(&g2, t, &v);
      subst2.push((v, t.clone()));
    }
    if let Some(st) = under_condition(prog, s, &g2, &subst2, &nat_vars, &ms, hyps, tests) {
      out.push(st);
      return out;
    }
  }
  out.extend(under_condition(prog, s, &g, &subst, &nat_vars, &ms, hyps, tests));
  out
}

/// The maximal arguments of `x`'s def calls that are def calls themselves.
fn call_args(prog: &Program, x: &Sexp, out: &mut Vec<Sexp>) {
  let Some(l) = x.as_list() else { return };
  let is_def = l.first().and_then(Sexp::as_sym).is_some_and(|h| prog.defs.contains_key(h));
  for a in &l[1..] {
    if is_def && a.head().is_some_and(|h| prog.defs.contains_key(h)) {
      if !out.contains(a) {
        out.push(a.clone());
      }
    } else {
      call_args(prog, a, out);
    }
  }
}

/// The generalized goal `g` (`subst` gives the terms its variables stand
/// for) under the first side condition, a Nat variable against a measure
/// of another, that holds of those terms under the hypotheses and makes it pass.
#[allow(clippy::too_many_arguments)]
fn under_condition(prog: &mut Program, s: &Subject<'_>, g: &Sexp, subst: &[(Sexp, Sexp)], nat_vars: &[Sexp], ms: &[Sym], hyps: &[Sexp], tests: &mut usize) -> Option<Sexp> {
  if passes_more(prog, s, g, tests) {
    return None;
  }
  let back = |x: &Sexp| subst.iter().rev().fold(x.clone(), |y, (v, t)| rp::replace(&y, v, t));
  let others: Vec<Sexp> = prog.free_names(g).into_iter().map(Sexp::Sym).filter(|v| !nat_vars.contains(v)).collect();
  for n in nat_vars {
    for v in &others {
      for m in ms {
        let mv = app(m, vec![v.clone()]);
        for cond in [app("<=", vec![mv.clone(), n.clone()]), app("<=", vec![n.clone(), mv.clone()])] {
          let inst = back(&cond);
          let holds = if hyps.is_empty() { inst } else { app("implies", vec![rp::conj(hyps), inst]) };
          if !passes_more(prog, s, &holds, tests) {
            continue;
          }
          let st = statement(&[cond], g);
          if passes_more(prog, s, &st, tests) {
            return Some(st);
          }
        }
      }
    }
  }
  None
}

/// A constant: a number, or a constructor without fields (`nil`, `zero`).
fn is_constant(prog: &Program, x: &Sexp) -> bool {
  matches!(x, Sexp::Num(_)) || x.as_sym().is_some_and(|c| c == "nil" || prog.ctors.get(c).is_some_and(|k| k.fields.is_empty()))
}

/// `(list a b)` as `(cons a (cons b nil))`.
fn unlist(x: &Sexp) -> Sexp {
  match x.as_list() {
    Some(l) if x.head() == Some("list") => l[1..].iter().rev().fold(sym("nil"), |acc, y| app("cons", vec![unlist(y), acc])),
    Some(l) => Sexp::list(l.iter().map(unlist).collect()),
    None => x.clone(),
  }
}

/// The results of a term: the branches of its `if`s and `match`es (the
/// path to each, as indices), else itself.
fn leaves(x: &Sexp, path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
  match x.as_list() {
    Some(l) if x.head() == Some("if") && l.len() == 4 => {
      for i in [2, 3] {
        path.push(i);
        leaves(&l[i], path, out);
        path.pop();
      }
    }
    Some(l) if x.head() == Some("match") && l.len() > 2 => {
      for i in 2..l.len() {
        if let Some([_, b]) = l[i].as_list() {
          path.extend([i, 1]);
          leaves(b, path, out);
          path.truncate(path.len() - 2);
        }
      }
    }
    _ => out.push(path.clone()),
  }
}

fn at_path(x: &Sexp, path: &[usize], f: &dyn Fn(&Sexp) -> Sexp) -> Sexp {
  match path.split_first() {
    None => f(x),
    Some((&i, rest)) => {
      let mut l = x.as_list().unwrap().to_vec();
      l[i] = at_path(&l[i], rest, f);
      Sexp::list(l)
    }
  }
}

/// The theorem generalized: a constant argument of a call on its left side
/// freed, as an accumulator or a stack is (docs/language.md, Suggestions).
/// `(= (f .. c .. x) r)`, with `c` a constant, becomes
/// - `(= (f .. a .. (append x k)) r')`, when `f` also takes the list `x`
///   (the code still to run): each result `v` of `r` becomes
///   `(f .. v[a/c] .. k)`, or stays, as testing agrees: `compile-correct`'s
///   `(eval-stack-inst st nil (compile e))` gives `compile-append`;
/// - else `(= (f .. a ..) r')`, each result `v` of `r` becomes `(append v a)`
///   (or `(+ v a)` for a number), or stays: `(= (rev-acc x nil) (rev x))`
///   gives `(= (rev-acc x a) (append (rev x) a))`.
fn freed(prog: &mut Program, s: &Subject<'_>, tests: &mut usize) -> Vec<Sexp> {
  let mut out = vec![];
  let Some(body) = s.body.clone() else { return out };
  let (hs, c) = split(&body);
  let Some([e, lhs, rhs]) = c.as_list() else { return out };
  if !e.is_sym("=") {
    return out;
  }
  let Some(ll) = lhs.as_list() else { return out };
  let Some(fd) = ll.first().and_then(Sexp::as_sym).and_then(|h| prog.defs.get(h)).cloned() else { return out };
  if fd.params.len() + 1 != ll.len() {
    return out;
  }
  let rhs = unlist(rhs);
  let mut ls = vec![];
  leaves(&rhs, &mut vec![], &mut ls);
  if ls.len() > 3 {
    return out;
  }
  let mut taken: BTreeSet<String> = s.params.iter().map(|q| q.name.to_string()).collect();
  prog.free_names(&body).iter().for_each(|v| {
    taken.insert(v.to_string());
  });
  for p in 1..ll.len() {
    if !is_constant(prog, &ll[p]) || fd.params[p - 1].ty.is_template() {
      continue;
    }
    let cst = ll[p].clone();
    let pty = fd.params[p - 1].ty.con_name().unwrap_or("").to_string();
    let a = fresh_in(prog, if pty == "List" { &["acc", "s"] } else { &["acc", "a"] }, &mut taken.clone());
    // (the list the call runs on, when there is one besides)
    let code = (1..ll.len()).find(|&r| r != p && fd.params[r - 1].ty.con_name() == Some("List") && !is_constant(prog, &ll[r]) && ll[r].as_list().is_some());
    let mut tries: Vec<(Sexp, Box<dyn Fn(&Sexp) -> Sexp>)> = vec![];
    if let Some(r) = code {
      let k = fresh_in(prog, &["k", "rest"], &mut { let mut t = taken.clone(); t.insert(a.to_string()); t });
      let mut l2 = ll.to_vec();
      l2[p] = a.clone();
      l2[r] = app("append", vec![ll[r].clone(), k.clone()]);
      let (ll2, a2, c2) = (ll.to_vec(), a.clone(), cst.clone());
      tries.push((Sexp::list(l2), Box::new(move |v: &Sexp| {
        let mut l3 = ll2.clone();
        l3[p] = rp::replace(v, &c2, &a2);
        l3[r] = k.clone();
        Sexp::list(l3)
      })));
    }
    let mut l2 = ll.to_vec();
    l2[p] = a.clone();
    let a2 = a.clone();
    let join = if pty == "Nat" { "+" } else { "append" };
    if pty == "Nat" || pty == "List" {
      tries.push((Sexp::list(l2), Box::new(move |v: &Sexp| app(join, vec![v.clone(), a2.clone()]))));
    }
    for (l2, wrap) in &tries {
      // (each result wrapped or not, all wrapped first)
      let n = ls.len();
      let mut found = false;
      for mask in (1..(1u32 << n)).rev() {
        let mut r2 = rhs.clone();
        for (i, path) in ls.iter().enumerate() {
          if mask & (1 << i) != 0 {
            r2 = at_path(&r2, path, &|v| wrap(v));
          }
        }
        let st = statement(&hs, &app("=", vec![l2.clone(), r2]));
        if passes_more(prog, s, &st, tests) {
          out.push(st);
          found = true;
          break;
        }
      }
      if found {
        break;
      }
    }
  }
  out
}

/// The bindings of the pattern `l`'s variables at its instances among the subterms of `terms`.
fn instances(prog: &Program, terms: &[Sexp], l: &Sexp) -> Vec<HashMap<Sym, Sexp>> {
  let vars = prog.free_names(l);
  fn go(x: &Sexp, l: &Sexp, vars: &[Sym], out: &mut Vec<HashMap<Sym, Sexp>>) {
    let mut b = HashMap::new();
    if pmatch(l, x, vars, &mut b) && !out.contains(&b) {
      out.push(b);
    }
    if let Some(xs) = x.as_list() {
      xs.iter().for_each(|y| go(y, l, vars, out));
    }
  }
  let mut out = vec![];
  terms.iter().for_each(|t| go(t, l, &vars, &mut out));
  out
}

/// The usual shapes of a lemma about a def `f` applied to a call of a def
/// `g`, both called in the checkpoint (or the theorem), with variables for
/// their arguments, each tested: `f` the same on `g`'s argument
/// (`(= (len (rev xs)) (len xs))`), a sum or difference of measures
/// (`(= (len (append xs ys)) (+ (len xs) (len ys)))`,
/// `(= (len (drop n xs)) (- (len xs) n))`), `f` pushed into `g`'s arguments
/// (`(= (filter p (append xs ys)) (append (filter p xs) (filter p ys)))`,
/// `(= (drop n (append xs ys)) (append (drop n xs) ys))`); each also under
/// a side condition on a Nat argument and a measure, or on two measures
/// (`(implies (<= n (len xs)) (= (take n (append xs ys)) (take n xs)))`).
/// Those whose call occurs in the checkpoint come first.
fn shapes(prog: &mut Program, s: &Subject<'_>, terms: &[Sexp], hyps: &[Sexp], tests: &mut usize) -> Vec<Sexp> {
  let mut ds: Vec<Sym> = vec![];
  terms.iter().for_each(|t| defs_in_order(prog, t, &mut ds));
  let ms = measures(prog, &ds);
  let mut taken: BTreeSet<String> = s.params.iter().map(|q| q.name.to_string()).collect();
  terms.iter().for_each(|t| {
    prog.free_names(t).iter().for_each(|v| {
      taken.insert(v.to_string());
    })
  });
  let mut k = 0usize;
  let mut var = |taken: &BTreeSet<String>| loop {
    k += 1;
    let n = format!("sg{k}");
    if !taken.contains(&n) && !prog.name_taken(&n) {
      return sym(&n);
    }
  };
  // (each candidate left side: f's arguments and g's)
  struct Lhs {
    f: Sym,
    fargs: Vec<Sexp>,
    at: Vec<usize>,
    g: Sym,
    gargs: Vec<Vec<Sexp>>,
    shown: bool,
  }
  let mut lhss: Vec<Lhs> = vec![];
  let con = |t: &crate::types::Ty| t.con_name().map(str::to_string);
  for f in &ds {
    let fd = prog.defs[f].clone();
    for g in &ds {
      let gd = prog.defs[g].clone();
      let Some(gt) = con(&gd.ret) else { continue };
      if gd.params.iter().any(|p| p.ty.is_template()) && fd.params.iter().any(|p| p.ty.is_template()) {
        continue;
      }
      let pos: Vec<usize> = (0..fd.params.len()).filter(|&i| con(&fd.params[i].ty).as_deref() == Some(&gt)).collect();
      if pos.is_empty() || gt == "Nat" || gt == "Bool" {
        continue;
      }
      // (g at one argument of f; and at two, when f takes two such)
      let mut ats: Vec<Vec<usize>> = pos.iter().map(|&i| vec![i]).collect();
      if pos.len() == 2 && f != g {
        ats.push(pos.clone());
      }
      for at in ats {
        let mut fargs: Vec<Sexp> = fd.params.iter().map(|_| var(&taken)).collect();
        let mut gargs = vec![];
        for &i in &at {
          let ga: Vec<Sexp> = gd.params.iter().map(|_| var(&taken)).collect();
          fargs[i] = Sexp::list(std::iter::once(Sexp::Sym(g.clone())).chain(ga.iter().cloned()).collect());
          gargs.push(ga);
        }
        let lhs = Sexp::list(std::iter::once(Sexp::Sym(f.clone())).chain(fargs.iter().cloned()).collect());
        let shown = !instances(prog, terms, &lhs).is_empty();
        lhss.push(Lhs { f: f.clone(), fargs, at, g: g.clone(), gargs, shown });
      }
    }
  }
  // (shown first; then a Nat-valued f, a measure: `len` of anything)
  lhss.sort_by_key(|l| (!l.shown, !prog.defs[&l.f].ret.is_con("Nat")));
  let mut out = vec![];
  for l in &lhss {
    if *tests >= MAX_MORE_TESTS {
      break;
    }
    let fd = prog.defs[&l.f].clone();
    let gd = prog.defs[&l.g].clone();
    let gt = con(&gd.ret);
    let lhs = Sexp::list(std::iter::once(Sexp::Sym(l.f.clone())).chain(l.fargs.iter().cloned()).collect());
    // f with its argument `at[0]` given
    let f_at = |args: &[Sexp]| {
      let mut a = l.fargs.clone();
      for (&i, x) in l.at.iter().zip(args) {
        a[i] = x.clone();
      }
      Sexp::list(std::iter::once(Sexp::Sym(l.f.clone())).chain(a).collect())
    };
    // g's arguments of its own result type, and its Nat ones
    let same_ty: Vec<usize> = (0..gd.params.len()).filter(|&j| con(&gd.params[j].ty) == gt).collect();
    let nat_ty: Vec<usize> = (0..gd.params.len()).filter(|&j| gd.params[j].ty.is_con("Nat")).collect();
    let mut rhss: Vec<Sexp> = vec![];
    if l.at.len() == 1 {
      let ga = &l.gargs[0];
      for &j in &same_ty {
        rhss.push(f_at(&[ga[j].clone()]));
      }
      if fd.ret.is_con("Nat") {
        for &j in &same_ty {
          for &k in &nat_ty {
            rhss.push(app("-", vec![f_at(&[ga[j].clone()]), ga[k].clone()]));
            rhss.push(app("+", vec![f_at(&[ga[j].clone()]), ga[k].clone()]));
          }
          rhss.push(app("+", vec![sym("1"), f_at(&[ga[j].clone()])]));
        }
        if let [a, b] = same_ty[..] {
          rhss.push(app("+", vec![f_at(&[ga[a].clone()]), f_at(&[ga[b].clone()])]));
        }
      } else if con(&fd.ret) == gt {
        // (f pushed into g's arguments of that type: each, the first, and
        // both with them swapped)
        let into = |js: &[usize], swap: bool| {
          let mut a = ga.clone();
          for &j in js {
            a[j] = f_at(&[ga[j].clone()]);
          }
          if swap {
            if let [x, y] = same_ty[..] {
              a.swap(x, y);
            }
          }
          Sexp::list(std::iter::once(Sexp::Sym(l.g.clone())).chain(a).collect())
        };
        if l.f == l.g {
          // (f of f: associative, the nested call first)
          if let [a, b] = same_ty[..] {
            if l.at == [a] {
              let mut outer = ga.clone();
              outer[b] = f_at(&[ga[b].clone()]);
              rhss.push(Sexp::list(std::iter::once(Sexp::Sym(l.f.clone())).chain(outer).collect()));
            }
          }
        } else {
          rhss.push(into(&same_ty, false));
          if same_ty.len() == 2 {
            rhss.push(into(&same_ty[..1], false));
            rhss.push(into(&same_ty, true));
          }
        }
      }
    } else if l.at.len() == 2 && con(&fd.ret) == gt {
      // (f of g's at two arguments: g of f's, pointwise)
      let (a, b) = (&l.gargs[0], &l.gargs[1]);
      if let [x, y] = same_ty[..] {
        let mut gargs = a.clone();
        gargs[x] = f_at(&[a[x].clone(), b[x].clone()]);
        gargs[y] = f_at(&[a[y].clone(), b[y].clone()]);
        rhss.push(Sexp::list(std::iter::once(Sexp::Sym(l.g.clone())).chain(gargs).collect()));
      }
    }
    // (the side conditions: a Nat argument of f against a measure of a
    // g argument, or two measures equal)
    let mut conds: Vec<Sexp> = vec![];
    for m in &ms {
      for (i, p) in fd.params.iter().enumerate() {
        if p.ty.is_con("Nat") && !l.at.contains(&i) {
          for &j in &same_ty {
            let mv = app(m, vec![l.gargs[0][j].clone()]);
            conds.push(app("<=", vec![l.fargs[i].clone(), mv.clone()]));
            conds.push(app("<=", vec![mv, l.fargs[i].clone()]));
          }
        }
      }
      if l.at.len() == 2 {
        for &j in same_ty.iter().take(1) {
          conds.push(app("=", vec![app(m, vec![l.gargs[0][j].clone()]), app(m, vec![l.gargs[1][j].clone()])]));
        }
      }
    }
    let mut hit = false;
    for r in &rhss {
      let eq = app("=", vec![lhs.clone(), r.clone()]);
      if passes_more(prog, s, &eq, tests) {
        out.push(eq);
        hit = true;
        break;
      }
    }
    if hit {
      continue;
    }
    // (a condition must hold of a call the checkpoint shows, under its hypotheses)
    let insts = instances(prog, terms, &lhs);
    'c: for c in &conds {
      let holds = insts.iter().take(2).any(|b| {
        let ci = rename(c, b);
        let t = if hyps.is_empty() { ci } else { app("implies", vec![rp::conj(hyps), ci]) };
        passes_more(prog, s, &t, tests)
      });
      if !holds {
        continue;
      }
      for r in &rhss {
        let st = statement(std::slice::from_ref(c), &app("=", vec![lhs.clone(), r.clone()]));
        if passes_more(prog, s, &st, tests) {
          out.push(st);
          break 'c;
        }
      }
    }
  }
  out
}

/// The goal of a case of the induction with its value refolded (see
/// [`lemma_candidates`]): for each value `v` the case takes apart, as the
/// pattern `p`, each side of the goal's equation that does not contain `p`
/// but names its parts is tried against each one-argument def of `v`'s type
/// at `p`; when testing agrees, the side becomes that call, and `p` becomes
/// `v` throughout, if that leaves none of its parts.
fn folded(prog: &mut Program, s: &Subject<'_>, goal: &Sexp, hs: &[Sexp], where_: &[(Sym, Sexp)], tests: &mut usize) -> Vec<Sexp> {
  let mut out = vec![];
  let Some([e, l, r]) = goal.as_list() else { return out };
  if !e.is_sym("=") {
    return out;
  }
  for (v, p) in where_ {
    let Some(vt) = s.params.iter().find(|q| &q.name == v).map(|q| q.ty.clone()) else { continue };
    let parts = rp::pattern_names(p);
    let defs: Vec<Sym> = prog.def_order.iter().filter(|d| {
      let def = &prog.defs[*d];
      let vals: Vec<_> = def.params.iter().filter(|q| !q.ty.is_template()).collect();
      def.params.len() == 1 && vals.len() == 1 && vals[0].ty == vt
    }).cloned().collect();
    for (side, other) in [(l, r), (r, l)] {
      if rp::contains_term(side, p) || !rp::mentions_any(side, &parts) || !rp::contains_term(other, p) {
        continue;
      }
      for d in &defs {
        let call = app(d, vec![p.clone()]);
        if !passes(prog, s, &app("=", vec![side.clone(), call.clone()]), tests) {
          continue;
        }
        let v = Sexp::Sym(v.clone());
        let g = statement(&hs.iter().map(|h| rp::replace(h, p, &v)).collect::<Vec<_>>(), &rp::replace(&rp::replace(goal, side, &call), p, &v));
        if !rp::mentions_any(&g, &parts) && passes(prog, s, &g, tests) {
          out.push(g);
        }
        break;
      }
    }
  }
  out
}

/// `(= (c x1 .. xi ..) (c x1 .. yi ..))` as `(= xi yi)`, repeatedly.
fn injective(prog: &Program, g: &Sexp) -> Sexp {
  if let Some([e, a, b]) = g.as_list() {
    if let (true, Some(l), Some(r)) = (e.is_sym("="), a.as_list(), b.as_list()) {
      if l.len() == r.len() && l.len() > 1 && l[0] == r[0] && l[0].as_sym().is_some_and(|c| prog.ctors.contains_key(c)) {
        let d: Vec<usize> = (1..l.len()).filter(|&i| l[i] != r[i]).collect();
        if let [i] = d[..] {
          return injective(prog, &app("=", vec![l[i].clone(), r[i].clone()]));
        }
      }
    }
  }
  g.clone()
}

/// A checkpoint's term with Nat subtraction written as Provable Lisp writes it:
/// `(if (< a k) 0 (+ -k a))` and `(+ -k a)` are `(- a k)` (the second is
/// the same where the checkpoint knows `a >= k`, as a case of `(- a 1)`).
fn nat_sub(x: &Sexp) -> Sexp {
  let Some(l) = x.as_list() else { return x.clone() };
  let l: Vec<Sexp> = l.iter().map(nat_sub).collect();
  let neg = |y: &Sexp| match y {
    Sexp::Num(n) if n.sign() == num_bigint::Sign::Minus => Some(Sexp::Num(-n)),
    _ => None,
  };
  match &l[..] {
    [i, c, z, e] if i.is_sym("if") && matches!(z, Sexp::Num(n) if n.sign() == num_bigint::Sign::NoSign) && c.head() == Some("<") => {
      let cl = c.as_list().unwrap();
      if let (Some(a), Some(k), Some([p, a2, b])) = (cl.get(1), cl.get(2), e.as_list()) {
        if p.is_sym("+") && neg(a2).as_ref() == Some(k) && b == a {
          return app("-", vec![a.clone(), k.clone()]);
        }
      }
      Sexp::list(l)
    }
    [p, a, b] if p.is_sym("+") => match (neg(a), neg(b)) {
      (Some(k), _) => app("-", vec![b.clone(), k]),
      (_, Some(k)) => app("-", vec![a.clone(), k]),
      // (`(+ 1 (- a i))`, a difference that may be -1, as `(- (+ 1 a) i)`:
      // the checkpoint's arithmetic is the integers')
      _ => match (a, b.as_list()) {
        (Sexp::Num(n), Some([m, x, y])) if n.sign() == num_bigint::Sign::Plus && m.is_sym("-") => app("-", vec![app("+", vec![a.clone(), x.clone()]), y.clone()]),
        _ => Sexp::list(l),
      },
    },
    _ => Sexp::list(l),
  }
}

/// The subsets of `0..n` of size `k`, in lexicographic order.
fn subsets(n: usize, k: usize) -> Vec<Vec<usize>> {
  fn go(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if cur.len() == k {
      out.push(cur.clone());
      return;
    }
    for i in start..n {
      cur.push(i);
      go(i + 1, n, k, cur, out);
      cur.pop();
    }
  }
  let mut out = vec![];
  go(0, n, k, &mut vec![], &mut out);
  out
}

/// A suggested `defthm` with its variables renamed cleanly: in order of
/// first occurrence, each takes the name of a parameter of the theorem of
/// the same type, else a usual name for its type (`xs` for a list, `n` for a
/// number, `x` for anything else). Function and interface parameters keep theirs.
pub fn clean_names(prog: &Program, s: &Subject<'_>, d: Sexp) -> Sexp {
  let Some(l) = d.as_list().filter(|l| l.len() >= 4) else { return d };
  let Some(ps) = l[2].as_list() else { return d };
  let ps: Vec<(Sym, Sexp)> = ps.iter().filter_map(|p| p.as_list().filter(|v| v.len() == 2).and_then(|v| Some((Sym::from(v[0].as_sym()?), v[1].clone())))).collect();
  let template = |t: &Sexp| t.head() == Some("->") || t.as_sym().or(t.head()).is_some_and(|n| prog.ifaces.contains_key(n));
  let mut order: Vec<Sym> = prog.free_names(&l[3]).into_iter().filter(|v| ps.iter().any(|(p, _)| p == v)).collect();
  for (p, _) in &ps {
    if !order.contains(p) {
      order.push(p.clone());
    }
  }
  // (function and interface parameters first, as a theorem states them)
  order.sort_by_key(|v| !template(&ps.iter().find(|(p, _)| p == v).unwrap().1));
  let mut tvs = HashMap::new();
  let mut tused = BTreeSet::new();
  let thm: Vec<(Sym, Sexp)> = s.params.iter().map(|q| (q.name.clone(), rp::ty_sexp(prog, &q.ty, &mut tvs, &mut tused))).collect();
  let reserved = |n: &str| ["nil", "true", "false", "t"].contains(&n) || prog.defs.contains_key(n) || prog.ctors.contains_key(n) || prog.types.contains_key(n) || prog.ifaces.contains_key(n) || prog.impls.contains_key(n);
  let mut used: HashSet<Sym> = ps.iter().filter(|(_, t)| template(t)).map(|(p, _)| p.clone()).collect();
  let mut m: HashMap<Sym, Sexp> = HashMap::new();
  for v in &order {
    let ty = &ps.iter().find(|(p, _)| p == v).unwrap().1;
    if template(ty) {
      continue;
    }
    let generic: &[&str] = match ty.as_sym().or(ty.head()) {
      Some("List") => &["xs", "ys", "zs", "ws", "vs", "us"],
      Some("Nat") | Some("Int") => &["n", "m", "k", "j", "i"],
      Some("Bool") => &["p", "q", "r"],
      _ => &["x", "y", "z", "w", "u", "v"],
    };
    let pool = thm.iter().filter(|(_, t)| t == ty).map(|(n, _)| n.to_string()).chain(generic.iter().map(|g| g.to_string())).chain((2..).flat_map(|k| generic.iter().map(move |g| format!("{g}{k}"))));
    let n = pool.into_iter().find(|n| !used.contains(n.as_str()) && !reserved(n)).unwrap();
    used.insert(n.as_str().into());
    m.insert(v.clone(), sym(&n));
  }
  let params = Sexp::list(order.iter().map(|v| Sexp::list(vec![m.get(v).cloned().unwrap_or_else(|| Sexp::Sym(v.clone())), ps.iter().find(|(p, _)| p == v).unwrap().1.clone()])).collect());
  let mut out = vec![l[0].clone(), l[1].clone(), params, rename(&l[3], &m)];
  out.extend(l[4..].iter().cloned());
  Sexp::list(out)
}

// ---------------------------------------------------------------------------
// The full steps (4-6): trials

/// What a trial found.
#[derive(Clone, Debug, Default)]
pub struct Outcome {
  /// The lemma proved on its own (None for a hint).
  pub lemma_proves: Option<bool>,
  /// The theorem proved with it.
  pub thm_proves: bool,
  /// The checkpoint it came from is gone.
  pub clears: bool,
}

impl Outcome {
  /// The ranking: makes the theorem prove, clears the checkpoint, then the
  /// rest; at each, a lemma that proves first. Smaller is better.
  fn rank(&self) -> u8 {
    let effect = if self.thm_proves { 0 } else if self.clears { 1 } else { 2 };
    effect * 2 + u8::from(self.lemma_proves == Some(false))
  }

  /// `:checked (proves makes-theorem-prove)` and the like.
  fn words(&self) -> Sexp {
    let mut v = vec![];
    match self.lemma_proves {
      Some(true) => v.push(sym("proves")),
      Some(false) => v.push(sym("needs-proof")),
      None => {}
    }
    v.push(sym(if self.thm_proves {
      "makes-theorem-prove"
    } else if self.clears {
      "clears-checkpoint"
    } else {
      "does-not-help"
    }));
    Sexp::list(v)
  }
}

/// A suggestion to try: a lemma or a hint, and the checkpoint it is for.
#[derive(Clone, Debug)]
pub struct Item {
  /// `(lemma (defthm ..) :tested 2000)` or `(hint (GOAL key value))`, without `:by`.
  pub sug: Sexp,
  /// `:by` of a lemma (`goal`, `generalize` ..).
  pub by: Option<Sym>,
  /// The checkpoint's goal name and goal.
  pub from: String,
  pub goal: Option<Sexp>,
  pub hint: Option<crate::advise::HintEdit>,
  pub out: Option<Outcome>,
}

impl Item {
  pub fn is_lemma(&self) -> bool { self.hint.is_none() }
  pub fn defthm(&self) -> Option<&Sexp> { self.sug.as_list().and_then(|l| l.get(1)).filter(|_| self.is_lemma()) }
  /// The suggestion with what was checked: `:checked (..)` after its form.
  pub fn checked(&self) -> Sexp {
    let mut v = self.sug.as_list().map(<[Sexp]>::to_vec).unwrap_or_default();
    if let Some(o) = &self.out {
      v.extend([sym(":checked"), o.words()]);
    }
    Sexp::list(v)
  }
}

/// Steps 4-6 for one failed theorem, one trial at a time ([`Verifier::step`],
/// so that the editor can show progress and stop at an edit).
pub struct Verifier {
  pub name: Sym,
  pub items: Vec<Item>,
  next: usize,
  spent: usize,
  spent_more: usize,
  budget: Budget,
  /// The trials run.
  pub tried: usize,
}

/// Is this `:by` one of step 2b's?
pub(crate) fn is_more(by: &str) -> bool { ["shape", "side-condition", "free-constant"].contains(&by) }

/// The value after key `k` in a report.
fn get<'a>(l: &'a [Sexp], k: &str) -> Option<&'a Sexp> { l.iter().position(|y| y.is_sym(k)).and_then(|i| l.get(i + 1)) }

/// A report without the field `k` (and its value).
fn without(l: &[Sexp], k: &str) -> Vec<Sexp> {
  match l.iter().position(|y| y.is_sym(k)) {
    Some(i) if i + 1 < l.len() => l[..i].iter().chain(&l[i + 2..]).cloned().collect(),
    _ => l.to_vec(),
  }
}

/// Is this a checkpoint report of theorem `name`?
fn is_cp(x: &Sexp, name: &str) -> bool { x.as_list().is_some_and(|l| l.len() > 2 && l[0].is_sym("checkpoint") && l[1].is_sym(name)) }

impl Verifier {
  /// The suggestions of `name`'s checkpoints in `reports` (printed in full
  /// mode): their lemmas, then their hints and the advisor's (other
  /// inductions, disabling a rule, `:use` of a theorem), within `budget`.
  pub fn new(prog: &Program, name: &str, reports: &[Sexp], budget: Budget) -> Verifier {
    let mut items: Vec<Item> = vec![];
    let mut hints: Vec<Item> = vec![];
    // (a theorem of a mutual group is tried with its group: `run`)
    for x in reports.iter().filter(|x| is_cp(x, name)) {
      let l = x.as_list().unwrap();
      let from = match get(l, ":goal-name") {
        Some(Sexp::Str(s)) => s.to_string(),
        _ => String::new(),
      };
      let goal = get(l, ":goal").cloned();
      for s in get(l, ":suggest").and_then(Sexp::as_list).unwrap_or(&[]) {
        let Some(sl) = s.as_list() else { continue };
        let by = get(sl, ":by").and_then(Sexp::as_sym).map(Sym::from);
        let sug = Sexp::list(without(sl, ":by"));
        if s.head() == Some("lemma") && !items.iter().any(|i| i.defthm() == sug.as_list().and_then(|v| v.get(1))) {
          items.push(Item { sug, by, from: from.clone(), goal: goal.clone(), hint: None, out: None });
        }
      }
      for h in get(l, ":unchecked-hints").and_then(Sexp::as_list).unwrap_or(&[]) {
        if let Some(e) = hint_edit(h) {
          if !hints.iter().any(|i| i.hint.as_ref() == Some(&e)) {
            hints.push(Item { sug: e.to_sexp(), by: None, from: from.clone(), goal: goal.clone(), hint: Some(e), out: None });
          }
        }
      }
    }
    // (step 2b's lemmas after the others of every checkpoint)
    let (mut items, more): (Vec<Item>, Vec<Item>) = items.into_iter().partition(|i| !i.by.as_deref().is_some_and(is_more));
    items.truncate(budget.lemmas);
    items.extend(more.into_iter().take(budget.more_lemmas));
    if reports.iter().any(|x| is_cp(x, name)) {
      let cps = crate::advise::checkpoints(reports, name);
      for e in crate::advise::hint_candidates(prog, name, &cps) {
        if !hints.iter().any(|i| i.hint.as_ref() == Some(&e)) {
          let from = cps.iter().find(|c| rp::hint_goal(&c.goal_name).as_deref() == Some(e.goal.as_str())).map_or_else(String::new, |c| c.goal_name.clone());
          hints.push(Item { sug: e.to_sexp(), by: None, from, goal: None, hint: Some(e), out: None });
        }
      }
    }
    items.extend(hints.into_iter().take(budget.hints));
    Verifier { name: name.into(), items, next: 0, spent: 0, spent_more: 0, budget, tried: 0 }
  }

  /// The suggestions to try, and those tried.
  pub fn len(&self) -> usize { self.items.len() }
  pub fn is_empty(&self) -> bool { self.items.is_empty() }
  pub fn done(&self) -> usize { self.next }

  /// Run the next trial on the checker `st` (just after the theorem's unit):
  /// the item tried, or None when all are, or the budget is spent.
  pub fn step(&mut self, st: &mut Stepper, prog: &Program) -> Option<&Item> {
    while self.next < self.items.len() {
      let i = self.next;
      self.next += 1;
      // (step 2b's lemmas have their own steps)
      let more = self.items[i].is_lemma() && self.items[i].by.as_deref().is_some_and(is_more);
      let left = if more { self.budget.more.saturating_sub(self.spent_more) } else { self.budget.total.saturating_sub(self.spent) };
      // (nor are they tried once a lemma that proves made the theorem prove)
      let won = self.items.iter().any(|x| x.out.as_ref().is_some_and(|o| o.thm_proves && o.lemma_proves == Some(true)));
      if more && won {
        continue;
      }
      if left < 1000 {
        continue;
      }
      let Some(p2) = self.trial_program(prog, &self.items[i]) else { continue };
      let (out, steps) = self.run(st, &p2, &self.items[i], left);
      if more {
        self.spent_more += steps;
      } else {
        self.spent += steps;
      }
      self.tried += 1;
      if std::env::var_os("PROVABLE_SUGGEST_DEBUG").is_some() {
        eprintln!("[suggest] {} {} steps {steps} (spent {}): {:?}", self.name, crate::syntax::show(&self.items[i].sug), self.spent, out);
      }
      self.items[i].out = Some(out);
      return Some(&self.items[i]);
    }
    None
  }

  /// The program of a trial: the checked one with the lemma before the
  /// theorem (as its last item, with the theorem's theory), or with the
  /// hint added to the theorem's `:hints`.
  fn trial_program(&self, prog: &Program, it: &Item) -> Option<Program> {
    let name = &self.name;
    let item = prog.items.iter().find(|x| &x.name == name)?;
    let spec = prog.thms.get(name)?;
    let mut p2 = prog.clone();
    match &it.hint {
      None => {
        let d = it.defthm()?;
        let lname: Sym = d.as_list()?.get(1)?.as_sym()?.into();
        p2.add_form(d, item.file).ok()?;
        let own = p2.thms.get_mut(&lname)?;
        own.disabled = spec.disabled.clone();
      }
      Some(h) => {
        let form = prog.file(item.file).forms.get(item.form)?;
        let text = crate::syntax::show(form);
        let edited = crate::advise::with_hint(&text, name, h)?;
        let f = crate::syntax::read(&edited, "hint").ok()?.into_iter().next()?;
        // (a theorem of a mutual group: its form in the group's)
        let f = match f.head() {
          Some("mutual") => f.as_list()?.iter().find(|m| m.as_list().and_then(|l| l.get(1)).is_some_and(|n| n.is_sym(name)))?.clone(),
          _ => f,
        };
        let fl = f.as_list()?;
        let mut new = crate::hints::parse(name, &fl[4.min(fl.len())..]).ok()?;
        new.disabled = spec.disabled.clone();
        p2.thms.insert(name.clone(), new);
        p2.thm_errors.remove(name);
      }
    }
    Some(p2)
  }

  /// One trial: the lemma proved (step 5), else assumed, then the theorem
  /// proved with it (step 4); for a hint, the theorem proved with it.
  fn run(&self, st: &mut Stepper, p2: &Program, it: &Item, left: usize) -> (Outcome, usize) {
    let name = self.name.clone();
    let lname: Option<Sym> = it.defthm().and_then(|d| d.as_list()?.get(1)?.as_sym().map(Sym::from));
    let b = self.budget.clone();
    let from_goal = it.goal.clone();
    let group = p2.thm_group.get(&name).cloned();
    st.trial(p2, move |sess| {
      sess.st.suggest = Mode::Quiet;
      let mut steps = 0usize;
      let mut lemma_proves = None;
      if let Some(l) = &lname {
        sess.pr.st.wf.limit = Some(b.lemma_steps.min(left));
        let ok = matches!(sess.prove_prop(l), Ok(Status::Proven { .. }));
        steps += sess.pr.st.wf.steps;
        let _ = sess.take_reports();
        if !ok {
          sess.forget(l);
          sess.st.assume.insert(l.clone());
          let _ = sess.prove_prop(l);
          let _ = sess.take_reports();
        }
        lemma_proves = Some(ok);
      }
      sess.forget(&name);
      // (a theorem of a mutual group is proved with its group)
      for g in group.iter().flatten() {
        sess.forget(g);
      }
      sess.pr.st.wf.limit = Some(b.thm_steps.min(left.saturating_sub(steps)).max(1000));
      let thm_proves = matches!(sess.prove_prop(&name), Ok(Status::Proven { .. }));
      steps += sess.pr.st.wf.steps;
      let reps = sess.take_reports();
      let clears = thm_proves || from_goal.as_ref().is_some_and(|g| !reps.iter().any(|x| is_cp(x, &name) && x.as_list().and_then(|l| get(l, ":goal")) == Some(g)));
      (Outcome { lemma_proves, thm_proves, clears }, steps)
    })
  }

  /// The best lemma and the best hint, ranked, that made the theorem prove.
  pub fn best(&self) -> (Option<&Item>, Option<&Item>) {
    let mut lemmas: Vec<&Item> = self.items.iter().filter(|i| i.is_lemma() && i.out.as_ref().is_some_and(|o| o.thm_proves)).collect();
    lemmas.sort_by_key(|i| i.out.as_ref().unwrap().rank());
    let hint = self.items.iter().find(|i| !i.is_lemma() && i.out.as_ref().is_some_and(|o| o.thm_proves));
    (lemmas.first().copied(), hint)
  }

  /// The tried lemmas, best first (the ranking, then the order given).
  pub fn ranked(&self) -> Vec<&Item> {
    let mut v: Vec<(usize, &Item)> = self.items.iter().enumerate().filter(|(_, i)| i.is_lemma()).collect();
    v.sort_by_key(|(k, i)| (i.out.as_ref().map_or(9, Outcome::rank), *k));
    v.into_iter().map(|(_, i)| i).collect()
  }

  /// The checkpoints with what was checked: each one's lemmas ranked, with
  /// `:checked`, at most [`SHOWN`] (and every one that makes the theorem
  /// prove), then the hints that made the theorem prove, on the checkpoint
  /// of their goal. The fields of the full mode go.
  pub fn finish(&self, printed: &mut [Sexp]) {
    let name = &self.name;
    let first = printed.iter().position(|x| is_cp(x, name));
    for (k, x) in printed.iter_mut().enumerate() {
      if !is_cp(x, name) {
        continue;
      }
      let l = x.as_list().unwrap().to_vec();
      let from = match get(&l, ":goal-name") {
        Some(Sexp::Str(s)) => s.to_string(),
        _ => String::new(),
      };
      let mine: Vec<Sexp> = get(&l, ":suggest").and_then(Sexp::as_list).unwrap_or(&[]).iter().map(|s| Sexp::list(without(s.as_list().unwrap_or(&[]), ":by"))).collect();
      let mut sug: Vec<Sexp> = vec![];
      for it in self.ranked() {
        if !mine.contains(&it.sug) {
          continue;
        }
        if sug.len() < SHOWN || it.out.as_ref().is_some_and(|o| o.thm_proves) {
          sug.push(it.checked());
        }
      }
      // (a lemma no trial reached, after the budget ran out)
      for s in &mine {
        if !self.items.iter().any(|i| &i.sug == s) && sug.len() < SHOWN {
          sug.push(s.clone());
        }
      }
      for it in self.items.iter().filter(|i| !i.is_lemma() && i.out.as_ref().is_some_and(|o| o.thm_proves)) {
        let here = if it.from.is_empty() { Some(k) == first } else { it.from == from };
        if here {
          sug.push(it.checked());
        }
      }
      let mut v = without(&without(&l, ":unchecked-hints"), ":suggest");
      // (`:suggest` where it was: before `:see`)
      let at = v.iter().position(|y| y.is_sym(":see")).unwrap_or(v.len());
      v.splice(at..at, [sym(":suggest"), Sexp::list(sug)]);
      *x = Sexp::list(v);
    }
  }
}

/// A hint suggestion `(hint (GOAL key value))` as an edit.
fn hint_edit(h: &Sexp) -> Option<crate::advise::HintEdit> {
  let e = h.as_list()?.get(1)?.as_list()?;
  let [Sexp::Str(g), k, v] = e else { return None };
  let key: &'static str = match k.as_sym()? {
    ":cases" => ":cases",
    ":use" => ":use",
    ":induct" => ":induct",
    ":in-theory" => ":in-theory",
    ":expand" => ":expand",
    _ => return None,
  };
  Some(crate::advise::HintEdit { goal: g.to_string(), key, val: v.clone() })
}

/// The full check of theorem `name`'s suggestions (`--suggest full`): its
/// checkpoints in `printed` get what was checked ([`Verifier::finish`]).
pub fn verify(st: &mut Stepper, prog: &Program, name: &str, printed: &mut [Sexp], budget: &Budget) {
  let mut v = Verifier::new(prog, name, printed, budget.clone());
  while v.step(st, prog).is_some() {}
  v.finish(printed);
}

#[cfg(test)]
mod tests {
  use crate::elab::{Program, Source};
  use crate::gate::Stepper;
  use crate::syntax::{read, Sexp};
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  /// add-comm fails (it needs add-succ-right); the theorems after it do not depend on it.
  const SRC: &str = "
    (deftype MyNat zero (succ (n MyNat)))
    (defun add ((a MyNat) (b MyNat)) MyNat
      (match a (zero b) ((succ a-prev) (succ (add a-prev b)))))
    (defthm add-comm ((a MyNat) (b MyNat)) (= (add a b) (add b a)))
    (defthm add-zero-right ((a MyNat)) (= (add a zero) a))
    (defthm add-assoc ((a MyNat) (b MyNat) (c MyNat)) (= (add (add a b) c) (add a (add b c))))
    (defun dbl ((a MyNat)) MyNat (match a (zero zero) ((succ p) (succ (succ (dbl p))))))
    (defthm dbl-add ((a MyNat)) (= (dbl a) (add a a)))";

  fn load() -> (Program, usize) {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    let id = prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(SRC.into())).unwrap();
    (prog, id)
  }

  /// Everything a check gives after the failed theorem: what each later
  /// unit printed, the gate's line, and the proof mm0-c would check.
  fn rest(st: &mut Stepper, prog: &Program) -> (Vec<Vec<Sexp>>, Sexp, Vec<u8>) {
    let mut outs = vec![];
    while let Some(o) = st.step(prog, &mut |_| {}) {
      outs.push(o.printed.into_iter().chain(o.status).collect());
    }
    (outs, st.gate_line(prog).0, st.env().mmb_bytes())
  }

  /// A full check's trials leave the checker as they found it: the check of
  /// the forms after them prints what a fresh check prints, and builds the
  /// same proof, byte for byte.
  #[test]
  fn trials_leave_the_checker_as_it_was() {
    let (prog, id) = load();
    let mut fresh = Stepper::new(&prog, id, None, false, false);
    let mut tried = Stepper::new(&prog, id, None, false, false);
    tried.set_suggest_mode(super::Mode::Full);
    let k = fresh.unit_named(&prog, "add-comm").unwrap();
    let mut printed = vec![];
    for _ in 0..=k {
      fresh.step(&prog, &mut |_| {});
      printed = tried.step(&prog, &mut |_| {}).unwrap().printed;
    }
    tried.set_suggest_mode(super::Mode::Fast);
    let mut v = super::Verifier::new(&prog, "add-comm", &printed, super::Budget::check());
    assert!(!v.is_empty());
    while v.step(&mut tried, &prog).is_some() {}
    assert!(v.items.iter().any(|i| i.out.as_ref().is_some_and(|o| o.thm_proves)), "a trial proved add-comm");
    assert_eq!(rest(&mut tried, &prog), rest(&mut fresh, &prog));
  }

  fn stmt(s: &str) -> Sexp { read(s, "t").unwrap()[0].clone() }

  /// Step 3: the stuck call is the left side; a rule that would loop, or
  /// whose right side has a variable its left side lacks, is none.
  #[test]
  fn orients_as_a_rule() {
    let (prog, _) = load();
    let stuck = [stmt("(add a (succ b))")];
    let o = |s: &str| super::orient_rule(&prog, &stmt(s), &stuck).map(|x| x.to_string());
    assert_eq!(o("(= (succ (add a b)) (add a (succ b)))").as_deref(), Some("(= (add a (succ b)) (succ (add a b)))"));
    assert_eq!(o("(= (add a b) (succ (add a b)))"), None);
    assert_eq!(o("(= (add a b) (add (add a b) zero))").as_deref(), Some("(= (add (add a b) zero) (add a b))"));
    assert_eq!(o("(= (add a zero) (add c zero))"), None);
    // (a permutation is a rule: the loop-stopper applies)
    assert_eq!(o("(= (add a b) (add b a))").as_deref(), Some("(= (add a b) (add b a))"));
    assert_eq!(o("(= (succ a) (succ b))"), None);
  }
}
