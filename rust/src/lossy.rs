//! The lossy processes of the waterfall (plan `docs/plans/0003-waterfall-plan.md`
//! M5) and the tester gate they pass through (ADR 0003 decision 5, plan 3.5).
//!
//! A lossy process (generalize, fertilize, eliminate irrelevance) replaces a
//! clause by a child that implies it, and may lose provability: the child can
//! be false where the parent is true. Before the process commits, it hands the
//! child to [`Prover::gate`], which decodes it to Canon syntax (the decoding of
//! the stuck reports, `report.rs`) and runs the tester on it, with a seed
//! derived from the clause's text, so the outcome is the same on every run:
//!
//! - [`GateResult::Passed`]: no counterexample; the process may take the step.
//! - [`GateResult::Falsified`]: the step is a miss.
//! - [`GateResult::Untested`]: the clause has no faithful Canon form, or the
//!   tester cannot run it; the step is a miss too (the conservative answer of
//!   plan 3.5, decided in L0: no lossy step is taken untested).
//!
//! Every miss is recorded in [`Gate::rejected`] (the process, the clause in
//! Canon syntax, the counterexample or why it was not tested) for the
//! checkpoint reports (M4).
//!
//! Destructor elimination (M5.1) is not lossy (the child is equivalent to the
//! parent under the constructor test it eliminates on) and is not gated.

use crate::elab::Program;
use crate::kernel::{Ctx, Env, Node, E};
use crate::proofs::Context;
use crate::prover::Prover;
use crate::report::{self as rp, Names};
use crate::syntax::{Sexp, Sym};
use crate::testing::{Options, Tester};
use crate::types::Ty;
use std::collections::{HashMap, HashSet};

/// What the gate says about a child clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateResult {
  /// The tester ran this many cases and found no counterexample.
  Passed { tested: usize },
  /// A counterexample: `(name value)` for each variable of the clause (Canon names).
  Falsified(Vec<(Sym, Sexp)>),
  /// The clause was not tested, and why.
  Untested(String),
}

impl GateResult {
  /// Whether the process may take the step.
  pub fn passed(&self) -> bool { matches!(self, GateResult::Passed { .. }) }
}

/// A child clause as a lossy process hands it to the gate: hypotheses and a
/// conclusion (terms of `cx`, each meaning `holds t`), and the Canon types of
/// the variables the process knows (a fresh variable of a generalization gets
/// the type of the term it replaces). A variable without a given type takes
/// it from a type literal of the clause (`(p_List_Nat x)`, `(INTEGERP x)` and
/// `(NOT (LT x 0))`, `(BOOLEANP x)`, `(STRINGP x)`); with neither the clause
/// is not tested.
pub struct Child<'c> {
  pub cx: &'c Ctx,
  pub hyps: Vec<E>,
  pub goal: E,
  pub types: Vec<(E, Ty)>,
}

impl<'c> Child<'c> {
  /// The lemma form `(IMPLIES h1 (IMPLIES h2 .. g))` that `Prover::push` builds
  /// over fresh variables.
  pub fn of_lemma(env: &Env, cx: &'c Ctx, stmt: E) -> Child<'c> {
    let imp = env.term_id("IMPLIES");
    let (mut hyps, mut g) = (vec![], stmt);
    while let Node::App(t, xs) = cx.node(g) {
      if *t != imp {
        break;
      }
      hyps.push(xs[0]);
      g = xs[1];
    }
    Child { cx, hyps, goal: g, types: vec![] }
  }

  /// A clause in the driver's form (plan 3.2): the facts of a context (`holds
  /// a` and `~ holds a`; the others, induction hypotheses and laws, are left
  /// out, which makes the tested clause weaker: a counterexample to it may
  /// not refute the clause, and the step is then missed needlessly, never
  /// taken wrongly) and the goal.
  pub fn of_clause(env: &Env, cx: &'c mut Ctx, c: &Context, goal: E) -> crate::kernel::KResult<Child<'c>> {
    let (holds, not) = (env.term_id("holds"), env.term_id("not"));
    let mut hyps = vec![];
    for &(f, _) in &c.facts {
      let h = match cx.node(f).clone() {
        Node::App(t, xs) if t == holds => xs[0],
        Node::App(t, xs) if t == not => match cx.node(xs[0]).clone() {
          Node::App(t2, ys) if t2 == holds => cx.app_n(env, "NOT", &[ys[0]])?,
          _ => continue,
        },
        _ => continue,
      };
      if !hyps.contains(&h) {
        hyps.push(h);
      }
    }
    Ok(Child { cx, hyps, goal, types: vec![] })
  }
}

/// A step the gate turned down, for the reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rejected {
  /// The process that proposed it (`generalize`, `fertilize`, `irrelevance`).
  pub process: String,
  /// The child clause in Canon syntax (`(implies (and h1 ..) g)` or `g`).
  pub clause: Sexp,
  /// `Falsified` or `Untested`.
  pub why: GateResult,
}

impl Rejected {
  /// `(miss generalize :clause C :counterexample ((x v) ..))`, or `:untested "why"`.
  pub fn sexp(&self) -> Sexp {
    let mut r = vec![Sexp::sym("miss"), Sexp::sym(&self.process), Sexp::sym(":clause"), self.clause.clone()];
    match &self.why {
      GateResult::Falsified(cex) => r.extend([Sexp::sym(":counterexample"), Sexp::list(cex.iter().map(|(n, v)| Sexp::list(vec![Sexp::Sym(n.clone()), v.clone()])).collect())]),
      GateResult::Untested(m) => r.extend([Sexp::sym(":untested"), Sexp::str(m)]),
      GateResult::Passed { .. } => {}
    }
    Sexp::list(r)
  }
}

/// The gate's state in the driver (`waterfall::Pool::gate`).
#[derive(Default)]
pub struct Gate {
  /// A copy of the program for elaborating decoded clauses (made on first use).
  scratch: Option<Program>,
  /// The steps turned down, in order. The driver takes them for its report.
  pub rejected: Vec<Rejected>,
}

/// FNV-1a of a clause's text: the tester's seed.
pub fn seed_of(text: &str) -> u32 {
  let mut h: u32 = 0x811c_9dc5;
  for b in text.bytes() {
    h ^= u32::from(b);
    h = h.wrapping_mul(0x0100_0193);
  }
  h
}

/// The kernel heads whose decoding (`Names::decode`) is exact; any other head
/// would decode to a name Canon does not have, or to one meaning something else.
const EXACT: &[&str] = &["EQUAL", "NOT", "IMPLIES", "IF", "AND", "OR", "CONS", "BINARY_PLUS", "BINARY_STAR", "UNARY_MINUS", "LT", "NFIX", "IFIX", "FIX", "INTEGERP", "BOOLEANP", "STRINGP", "natp", "ACL2_NUMBERP", "c_nat_div", "c_nat_mod"];

fn rename(x: &Sexp, m: &HashMap<Sym, Sym>) -> Sexp {
  match x {
    Sexp::Sym(s) => m.get(s).map_or_else(|| x.clone(), |t| Sexp::Sym(t.clone())),
    Sexp::List(l) => Sexp::list(l.iter().map(|y| rename(y, m)).collect()),
    _ => x.clone(),
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// The tester gate: test `child`, proposed by `process`; on a miss, record it.
  pub fn gate(&mut self, process: &str, child: &Child<'_>) -> GateResult {
    let (r, clause) = self.gate_test(child);
    if !r.passed() {
      self.wf.gate.rejected.push(Rejected { process: process.into(), clause, why: r.clone() });
    }
    r
  }

  /// The test of the gate, recording nothing: the result and the clause in Canon syntax.
  pub fn gate_test(&mut self, child: &Child<'_>) -> (GateResult, Sexp) {
    let env = &self.lg.env;
    let prog0: &Program = self.lg.prog;
    let cx = child.cx;
    let untested = |m: String, c: Sexp| (GateResult::Untested(m), c);
    // the logic trees, and the clause's variables in order of occurrence
    let none = HashMap::new();
    let terms: Vec<E> = child.hyps.iter().copied().chain([child.goal]).collect();
    let trees: Vec<Sexp> = terms.iter().map(|&e| rp::tree(env, cx, e, &none)).collect();
    // (the clause in the logic's syntax, for a report of a clause that is not decoded)
    let raw = trees.iter().rev().skip(1).fold(trees[trees.len() - 1].clone(), |g, h| Sexp::list(vec![Sexp::sym("IMPLIES"), h.clone(), g]));
    let mut vars: Vec<E> = vec![];
    let mut bad: Option<String> = None;
    fn walk(env: &Env, cx: &Ctx, e: E, vars: &mut Vec<E>, bad: &mut Option<String>, defs: &HashSet<u32>) {
      match cx.node(e) {
        Node::Var(_) => {
          if !vars.contains(&e) {
            vars.push(e);
          }
        }
        Node::Dummy(..) => *bad = Some("a bound variable".into()),
        Node::App(t, xs) => {
          let n = env.terms[*t as usize].name.as_str();
          let known = EXACT.contains(&n) || n.starts_with("p_") || defs.contains(t) || (xs.is_empty() && ["T", "NIL", "ZERO", "ONE"].contains(&n)) || (xs.is_empty() && n.starts_with("Q_")) || n == "CONSP";
          if !known && bad.is_none() {
            *bad = Some(format!("no Canon form for {n}"));
          }
          for &a in xs.iter() {
            walk(env, cx, a, vars, bad, defs);
          }
        }
      }
    }
    // (a nullary def is written as a bare name, which decodes to no Canon term)
    let defs: HashSet<u32> = self.lg.defs.values().map(|d| d.term).filter(|&t| !env.terms[t as usize].args.is_empty()).collect();
    for &e in &terms {
      walk(env, cx, e, &mut vars, &mut bad, &defs);
    }
    if let Some(m) = bad {
      return untested(m, raw);
    }
    // the variables' types: given, else from a type literal
    let obj = self.lg.obj();
    let mut tys: HashMap<E, Ty> = child.types.iter().cloned().collect();
    let lit = |h: E| -> Option<(E, Ty)> {
      let Node::App(t, xs) = cx.node(h) else { return None };
      let n = env.terms[*t as usize].name.as_str();
      let x = *xs.first()?;
      if !matches!(cx.node(x), Node::Var(_)) || xs.len() != 1 {
        return None;
      }
      let ty = match n {
        "INTEGERP" => crate::types::int(),
        "BOOLEANP" => crate::types::bool_(),
        "STRINGP" => crate::types::string(),
        _ => self.lg.pred_types.iter().find(|(_, p)| p == t)?.0.clone(),
      };
      Some((x, ty))
    };
    // (NOT (LT x 0)) beside (INTEGERP x): x is a Nat
    let nonneg = |h: E| -> Option<E> {
      let s = rp::tree(env, cx, h, &none);
      let [n, lt] = s.as_list()? else { return None };
      let [l, _, z] = lt.as_list()? else { return None };
      if !(n.is_sym("NOT") && l.is_sym("LT") && matches!(z, Sexp::Num(k) if k == &0.into())) {
        return None;
      }
      let Node::App(_, xs) = cx.node(h) else { return None };
      let Node::App(_, ys) = cx.node(xs[0]) else { return None };
      matches!(cx.node(ys[0]), Node::Var(_)).then_some(ys[0])
    };
    // (literals may be conjunctions: (AND a b), (IF a b NIL))
    let (and_t, if_t) = (env.term_id("AND"), env.term_id("IF"));
    let mut lits = vec![];
    let mut stack: Vec<E> = child.hyps.clone();
    while let Some(h) = stack.pop() {
      match cx.node(h) {
        Node::App(t, xs) if *t == and_t => stack.extend(xs.iter().copied()),
        Node::App(t, xs) if *t == if_t && rp::tree(env, cx, xs[2], &none).is_sym("NIL") => stack.extend([xs[0], xs[1]]),
        _ => lits.push(h),
      }
    }
    let nonnegs: HashSet<E> = lits.iter().filter_map(|&h| nonneg(h)).collect();
    for &h in &lits {
      if let Some((x, mut ty)) = lit(h) {
        if ty.is_con("Int") && nonnegs.contains(&x) {
          ty = crate::types::nat();
        }
        tys.entry(x).or_insert(ty);
      }
    }
    // Canon names: the kernel's (`v_xs` is `xs`, `s0` stays), unless taken
    let mut taken: HashSet<String> = ["true", "false", "nil", "_"].iter().map(|s| s.to_string()).collect();
    taken.extend(prog0.defs.keys().chain(prog0.ctors.keys()).chain(prog0.impls.keys()).map(|s| s.to_string()));
    let mut names = Names::new(prog0, self.lg);
    let mut known: Vec<(Sym, Ty)> = vec![];
    let mut canon: HashMap<Sym, Sym> = HashMap::new();
    for (k, &v) in vars.iter().enumerate() {
      let Node::Var(i) = cx.node(v) else { unreachable!() };
      let kn = cx.vars[*i as usize].name.clone();
      if cx.sort(v) != obj {
        return untested(format!("{kn} is a function variable"), raw);
      }
      let Some(ty) = tys.get(&v) else { return untested(format!("no type for {kn}"), raw) };
      let mut n = kn.strip_prefix("v_").unwrap_or(&kn).to_lowercase();
      if taken.contains(&n) || !n.chars().all(|c| c.is_ascii_alphanumeric() || c == '-') || !n.starts_with(|c: char| c.is_ascii_alphabetic()) {
        n = format!("x{k}");
      }
      while taken.contains(&n) {
        n.push('_');
      }
      taken.insert(n.clone());
      let n: Sym = n.into();
      names.var(&kn, n.clone(), ty.clone());
      known.push((n.clone(), ty.clone()));
      canon.insert(n.clone(), format!("v{k}").into());
    }
    // CONSP decodes only for a variable of a nil/cons type
    let consp_ok = |s: &Sexp| -> bool {
      let mut ok = true;
      fn go(s: &Sexp, f: &mut dyn FnMut(&Sexp)) {
        f(s);
        if let Some(l) = s.as_list() {
          l.iter().for_each(|y| go(y, f));
        }
      }
      go(s, &mut |y| {
        if let Some([_, a]) = y.as_list().filter(|l| l[0].is_sym("CONSP")) {
          let ty = a.as_sym().and_then(|n| names.vars.get(n)).map(|(_, t)| t);
          ok &= matches!(ty, Some(Ty::Con(n, _)) if &**n == "List" || prog0.types.get(n).is_some_and(|d| !d.opaque && rp::shape(prog0, n) == crate::logic::Shape::NilCons));
        }
      });
      ok
    };
    if !trees.iter().all(consp_ok) {
      return untested("CONSP of a term that is not a variable of a list type".into(), raw);
    }
    let nats: HashSet<Sym> = known.iter().filter(|(_, t)| t.is_con("Nat")).map(|(n, _)| n.clone()).collect();
    let dec: Vec<Sexp> = trees.iter().map(|t| rp::tidy(&names.decode(t, &HashMap::new()), &nats)).collect();
    let (hs, g) = dec.split_at(dec.len() - 1);
    let hs: Vec<Sexp> = hs.iter().filter(|h| !h.is_sym("true")).cloned().collect();
    let clause = match hs.len() {
      0 => g[0].clone(),
      1 => Sexp::list(vec![Sexp::sym("implies"), hs[0].clone(), g[0].clone()]),
      _ => Sexp::list(vec![Sexp::sym("implies"), Sexp::list(std::iter::once(Sexp::sym("and")).chain(hs).collect()), g[0].clone()]),
    };
    // the seed: the clause's text with its variables named by position
    let seed = seed_of(&rename(&clause, &canon).to_string());
    let prog = self.wf.gate.scratch.get_or_insert_with(|| prog0.clone());
    let (params, body) = match prog.term_typed(&clause, &known, "the gate") {
      Ok(x) => x,
      Err(e) => return untested(format!("does not elaborate: {}", e.message), clause),
    };
    if let Some(p) = params.iter().find(|p| !known.iter().any(|(n, _)| *n == p.name)) {
      return untested(format!("{} is no variable of the clause", p.name), clause);
    }
    let prog: &Program = prog;
    let r = match Tester::new(prog).test(&params, &body, Options { seed, ..Options::default() }) {
      Ok(r) => r,
      Err(e) => return untested(format!("the tester failed: {}", e.message), clause),
    };
    if let Some(m) = r.untestable {
      return untested(m.into(), clause);
    }
    if r.ok {
      (GateResult::Passed { tested: r.tested }, clause)
    } else {
      (GateResult::Falsified(r.counterexample), clause)
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::{Program, Source};
  use crate::kernel::VarInfo;
  use crate::logic::{mangle, Logic};
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  const DEFS: &str = "
    (defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
    (defun rev ((xs (List Nat))) (List Nat) (match xs (nil nil) ((cons h t) (app (rev t) (cons h nil)))))
    (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
    ;; rev-rev generalized wrongly: (rev xs) in (rev (rev xs)) = xs replaced by ys
    (defprop rev-rev-gen ((ys (List Nat)) (xs (List Nat))) (= (rev ys) xs))
    (defprop rev-rev-gen2 ((us (List Nat)) (vs (List Nat))) (= (rev us) vs))
    ;; true clauses: the gate passes them
    (defprop ln-gen ((zs (List Nat))) (= (ln (rev zs)) (ln zs)))
    (defprop nat-gen ((n Nat) (xs (List Nat))) (implies (= (ln xs) 0) (< 0 (+ n 1))))";

  /// Each property's statement as the lemma form `(IMPLIES (type hyps) body)`,
  /// gated as `generalize`, with the variables' types given (`typed`) or left
  /// to the type literals: the results, the records shown, the clauses shown.
  fn gate(names: &[&str], typed: bool) -> (Vec<GateResult>, Vec<String>, Vec<String>) {
    let mut shown = vec![];
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.canon"), &Mem(DEFS.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    for d in ["app", "rev", "ln"] {
      lg.admit(d).unwrap();
    }
    let mut out = vec![];
    let mut lemmas = vec![];
    for name in names {
      let p = prog.props[*name].clone();
      let obj = lg.obj();
      let vars: Vec<VarInfo> = p.params.iter().map(|q| VarInfo { name: mangle(&q.name), sort: obj, bound: false }).collect();
      let mut cx = Ctx::new(&lg.env, vars);
      let sc: Vec<_> = p.params.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(i))).collect();
      let mut hyps = vec![];
      for (i, q) in p.params.iter().enumerate() {
        let v = cx.var(i);
        if let Some(h) = lg.type_hyp(&mut cx, &q.ty, v).unwrap() {
          hyps.push(h);
        }
      }
      let mut goal = lg.term(&mut cx, &p.body, &sc, &[]).unwrap();
      for &h in hyps.iter().rev() {
        goal = cx.app_n(&lg.env, "IMPLIES", &[h, goal]).unwrap();
      }
      let types: Vec<(E, Ty)> = if typed { p.params.iter().enumerate().map(|(i, q)| (cx.var(i), q.ty.clone())).collect() } else { vec![] };
      lemmas.push((cx, goal, types));
    }
    let mut pr = Prover::new(&mut lg);
    for (cx, goal, types) in &lemmas {
      let mut c = Child::of_lemma(&pr.lg.env, cx, *goal);
      c.types = types.clone();
      shown.push(pr.gate_test(&c).1.to_string());
      out.push(pr.gate("generalize", &c));
    }
    let recs = pr.wf.gate.rejected.iter().map(|r| r.sexp().to_string()).collect();
    (out, recs, shown)
  }

  #[test]
  fn false_generalization_is_rejected_with_its_counterexample() {
    let (rs, recs, shown) = gate(&["rev-rev-gen", "ln-gen", "nat-gen"], false);
    assert!(matches!(&rs[0], GateResult::Falsified(_)), "{:?}", rs[0]);
    assert_eq!(rs[1], GateResult::Passed { tested: 2000 });
    assert_eq!(rs[2], GateResult::Passed { tested: 2000 });
    // only the miss is recorded: the process, the clause in Canon syntax, the counterexample
    assert_eq!(recs, ["(miss generalize :clause (= (rev ys) xs) :counterexample ((ys (list 0)) (xs nil)))"]);
    // n's type is Nat, from its literals (INTEGERP n) and (NOT (LT n 0)): the latter is implied, and dropped
    assert_eq!(shown[2], "(implies (= (ln xs) 0) (< 0 (+ 1 n)))");
    // the types given by the process agree with the literals'
    assert_eq!(gate(&["rev-rev-gen", "ln-gen", "nat-gen"], true).0, rs);
  }

  #[test]
  fn the_seed_is_derived_from_the_clause() {
    // the same clause, alone or after another, gives the same output
    let a = gate(&["rev-rev-gen"], false);
    let b = gate(&["ln-gen", "rev-rev-gen"], false);
    assert_eq!(a.1, b.1);
    assert_eq!(a.0[0], b.0[1]);
    // (the seed does not depend on the variables' names)
    let c = gate(&["rev-rev-gen2"], false);
    assert_eq!(c.1, ["(miss generalize :clause (= (rev us) vs) :counterexample ((us (list 0)) (vs nil)))"]);
    // (FNV-1a, fixed here so that a change of the seed shows)
    assert_eq!(seed_of("(= (rev v0) v1)"), 4_156_573_562);
  }

  /// A clause with no faithful Canon form is not tested, and the miss is recorded.
  #[test]
  fn untestable_clause_is_a_miss() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.canon"), &Mem(DEFS.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    let obj = lg.obj();
    let mut cx = Ctx::new(&lg.env, vec![VarInfo { name: "s0".into(), sort: obj, bound: false }]);
    let x = cx.var(0);
    let ty = crate::types::list_of(crate::types::nat());
    let h = lg.type_hyp(&mut cx, &ty, x).unwrap().unwrap();
    let car = cx.app_n(&lg.env, "CAR", &[x]).unwrap();
    let z = cx.app_n(&lg.env, "ZERO", &[]).unwrap();
    let g = cx.app_n(&lg.env, "EQUAL", &[car, z]).unwrap();
    let stmt = cx.app_n(&lg.env, "IMPLIES", &[h, g]).unwrap();
    let mut pr = Prover::new(&mut lg);
    let c = Child::of_lemma(&pr.lg.env, &cx, stmt);
    assert_eq!(pr.gate("fertilize", &c), GateResult::Untested("no Canon form for CAR".into()));
    assert_eq!(pr.wf.gate.rejected[0].sexp().to_string(), "(miss fertilize :clause (IMPLIES (p_List_Nat s0) (EQUAL (CAR s0) 0)) :untested \"no Canon form for CAR\")");
  }
}
