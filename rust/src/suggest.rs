//! The suggestions of a failed theorem (cannon-lisp-core.md, Feedback,
//! `:suggest`), by ACL2's Method: the key checkpoint is the next lemma to
//! prove. One pipeline, shared by `canon check`, the editor and `canon advise`.
//!
//! The fast steps, in every check ([`lemma_candidates`], for each checkpoint):
//! 1. **The checkpoint's goal is a lemma**: alone, else under the fewest of
//!    the checkpoint's hypotheses it needs.
//! 2. **Generalized**: the goal cross-fertilized with an equality hypothesis
//!    (the induction hypothesis, one side for the other), and each subterm
//!    that occurs twice or more, or the stuck call, replaced by a variable;
//!    then the facts that near-misses and stuck calls suggest. Every
//!    candidate must pass 2,000 tests.
//! 3. **Oriented as a rewrite rule**: the left side a call (the call the
//!    simplifier could not open first), the right side without an instance of
//!    it and with no variable the left side and hypotheses lack. A candidate
//!    no orientation makes a rule is dropped. Its variables are renamed
//!    after the theorem's ([`clean_names`]).
//!
//! The full steps, when asked (`canon check --suggest full`, the editor on
//! demand, `canon advise`; [`Verifier`]), each a trial on the checker as it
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
  /// How many lemmas and how many hints are tried.
  pub lemmas: usize,
  pub hints: usize,
}

impl Budget {
  /// `canon check --suggest full` and the editor: a few seconds a theorem.
  pub fn check() -> Budget { Budget { lemma_steps: 20_000, thm_steps: 50_000, total: 150_000, lemmas: FULL_SHOWN, hints: 4 } }
  /// `canon advise`: the same pipeline, with more of everything.
  pub fn advise() -> Budget { Budget { lemma_steps: crate::waterfall::BUDGET, thm_steps: crate::waterfall::BUDGET, total: 3_000_000, lemmas: 12, hints: 12 } }
}

/// A candidate lemma's statement, and where it came from (`canon advise --candidates` prints it).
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
  if std::env::var_os("CANON_SUGGEST_DEBUG").is_some() {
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
  // (Nat subtraction as Canon writes it, so that the candidates elaborate)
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
  // 3. each as a rule, once, and not the theorem itself
  let mut out: Vec<(usize, usize, usize, Cand)> = vec![];
  for (i, c) in raw.into_iter().enumerate() {
    let Some(st) = orient_rule(prog, &c.stmt, &stuck) else { continue };
    if s.body.as_ref().is_some_and(|b| same(prog, b, &st)) || out.iter().any(|(_, _, _, d)| same(prog, &d.stmt, &st)) {
      continue;
    }
    // (fewer defs first, then smaller: the likelier to prove on its own)
    let mut ds = BTreeSet::new();
    defs_of(prog, &st, &mut ds);
    out.push((ds.len(), size(&st), i, Cand { stmt: st, by: c.by }));
  }
  out.sort_by_key(|(d, n, i, _)| (*d, *n, *i));
  out.into_iter().map(|(_, _, _, c)| c).collect()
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

/// A checkpoint's term with Nat subtraction written as Canon writes it:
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
      _ => Sexp::list(l),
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
  budget: Budget,
  /// The trials run.
  pub tried: usize,
}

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
        if s.head() == Some("lemma") && !items.iter().any(|i| i.defthm() == sug.as_list().and_then(|v| v.get(1))) && items.len() < budget.lemmas {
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
    Verifier { name: name.into(), items, next: 0, spent: 0, budget, tried: 0 }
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
      let left = self.budget.total.saturating_sub(self.spent);
      if left < 1000 {
        self.next = self.items.len();
        return None;
      }
      let Some(p2) = self.trial_program(prog, &self.items[i]) else { continue };
      let (out, steps) = self.run(st, &p2, &self.items[i], left);
      self.spent += steps;
      self.tried += 1;
      if std::env::var_os("CANON_SUGGEST_DEBUG").is_some() {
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
    let id = prog.load_file(&PathBuf::from("/t/main.canon"), &Mem(SRC.into())).unwrap();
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
