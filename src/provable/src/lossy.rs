//! The lossy processes of the waterfall (plan `docs/plans/0003-waterfall-plan.md`
//! M5) and the tester gate they pass through (ADR 0003 decision 5, plan 3.5).
//!
//! A lossy process (generalize, fertilize, eliminate irrelevance) replaces a
//! clause by a child that implies it, and may lose provability: the child can
//! be false where the parent is true. Before the process commits, it hands the
//! child to [`Prover::gate`], which decodes it to Provable Lisp syntax (the decoding of
//! the stuck reports, `report.rs`) and runs the tester on it, with a seed
//! derived from the clause's text, so the outcome is the same on every run:
//!
//! - [`GateResult::Passed`]: no counterexample; the process may take the step.
//! - [`GateResult::Falsified`]: the step is a miss.
//! - [`GateResult::Untested`]: the clause has no faithful Provable Lisp form, or the
//!   tester cannot run it; the step is a miss too (the conservative answer of
//!   plan 3.5, decided in L0: no lossy step is taken untested).
//!
//! Every miss is recorded in [`Gate::rejected`] (the process, the clause in
//! Provable Lisp syntax, the counterexample or why it was not tested) for the
//! checkpoint reports (M4).
//!
//! Destructor elimination (M5.1) is not lossy (the child is equivalent to the
//! parent under the constructor test it eliminates on) and is not gated.

use crate::elab::Program;
use crate::kernel::{Ctx, Env, KResult, Node, VarInfo, E, P};
use crate::proofs::{self as pf, Context};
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
  /// A counterexample: `(name value)` for each variable of the clause (Provable Lisp names).
  Falsified(Vec<(Sym, Sexp)>),
  /// The clause was not tested, and why.
  Untested(String),
}

impl GateResult {
  /// Whether the process may take the step.
  pub fn passed(&self) -> bool { matches!(self, GateResult::Passed { .. }) }
}

/// A child clause as a lossy process hands it to the gate: hypotheses and a
/// conclusion (terms of `cx`, each meaning `holds t`), and the Provable Lisp types of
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
  /// The child clause in Provable Lisp syntax (`(implies (and h1 ..) g)` or `g`).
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

/// A clone (the incremental checker's marks) leaves the scratch program out:
/// it is a copy of the input, made again on first use, and the checker may
/// resume on an edited program.
impl Clone for Gate {
  fn clone(&self) -> Gate { Gate { scratch: None, rejected: self.rejected.clone() } }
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
/// would decode to a name Provable Lisp does not have, or to one meaning something else.
const EXACT: &[&str] = &["EQUAL", "NOT", "IMPLIES", "IF", "AND", "OR", "CONS", "BINARY_PLUS", "BINARY_STAR", "UNARY_MINUS", "LT", "NFIX", "IFIX", "FIX", "INTEGERP", "BOOLEANP", "STRINGP", "natp", "ACL2_NUMBERP", "c_nat_div", "c_nat_mod"];

fn rename(x: &Sexp, m: &HashMap<Sym, Sym>) -> Sexp {
  match x {
    Sexp::Sym(s) => m.get(s).map_or_else(|| x.clone(), |t| Sexp::Sym(t.clone())),
    Sexp::List(l) => Sexp::list(l.iter().map(|y| rename(y, m)).collect()),
    _ => x.clone(),
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// The types of the clause's variables that its type literals give
  /// (`(p_List_Nat x)`; `(INTEGERP x)`, as Nat beside `(NOT (LT x 0))`;
  /// `(BOOLEANP x)`; `(STRINGP x)`), from the first literal of a variable.
  pub(crate) fn lit_types(&self, cx: &Ctx, hyps: &[E]) -> Vec<(E, Ty)> {
    let env = &self.lg.env;
    let none = HashMap::new();
    let mut tys: Vec<(E, Ty)> = vec![];
    let cons_t = env.term_id("CONS");
    // (p x), and (p_List_T (CONS a d)): a is a T, d a (List T)
    let lit = |h: E, out: &mut Vec<(E, Ty)>| {
      let Node::App(t, xs) = cx.node(h) else { return };
      let n = env.terms[*t as usize].name.as_str();
      let Some(&x) = xs.first() else { return };
      if xs.len() != 1 {
        return;
      }
      let ty = match n {
        "INTEGERP" => crate::types::int(),
        "BOOLEANP" => crate::types::bool_(),
        "STRINGP" => crate::types::string(),
        _ => match self.lg.st.pred_types.iter().find(|(_, p)| p == t) {
          Some((ty, _)) => ty.clone(),
          None => return,
        },
      };
      let (mut x, ty) = (x, ty);
      loop {
        match cx.node(x) {
          Node::Var(_) => return out.push((x, ty)),
          Node::App(c, ys) if *c == cons_t => {
            let Ty::Con(l, a) = &ty else { return };
            if &**l != "List" || a.len() != 1 {
              return;
            }
            if matches!(cx.node(ys[0]), Node::Var(_)) {
              out.push((ys[0], a[0].clone()));
            }
            x = ys[1];
          }
          _ => return,
        }
      }
    };
    // (NOT (LT x 0)) or (IF (LT x 0) NIL T) beside (INTEGERP x): x is a Nat
    let lt0 = |e: E| -> Option<E> {
      let s = rp::tree(env, cx, e, &none);
      let [l, _, z] = s.as_list()? else { return None };
      if !(l.is_sym("LT") && matches!(z, Sexp::Num(k) if k == &0.into())) {
        return None;
      }
      let Node::App(_, ys) = cx.node(e) else { return None };
      matches!(cx.node(ys[0]), Node::Var(_)).then_some(ys[0])
    };
    let nonneg = |h: E| -> Option<E> {
      let Node::App(t, xs) = cx.node(h) else { return None };
      match env.terms[*t as usize].name.as_str() {
        "NOT" => lt0(xs[0]),
        "IF" if rp::tree(env, cx, xs[1], &none).is_sym("NIL") && rp::tree(env, cx, xs[2], &none).is_sym("T") => lt0(xs[0]),
        _ => None,
      }
    };
    // (literals may be conjunctions: (AND a b), (IF a b NIL))
    let (and_t, if_t) = (env.term_id("AND"), env.term_id("IF"));
    let mut lits = vec![];
    let mut stack: Vec<E> = hyps.to_vec();
    while let Some(h) = stack.pop() {
      match cx.node(h) {
        Node::App(t, xs) if *t == and_t => stack.extend(xs.iter().copied()),
        Node::App(t, xs) if *t == if_t && rp::tree(env, cx, xs[2], &none).is_sym("NIL") => stack.extend([xs[0], xs[1]]),
        _ => lits.push(h),
      }
    }
    let nonnegs: HashSet<E> = lits.iter().filter_map(|&h| nonneg(h)).collect();
    let mut found = vec![];
    for &h in &lits {
      lit(h, &mut found);
    }
    for (x, mut ty) in found {
      if ty.is_con("Int") && nonnegs.contains(&x) {
        ty = crate::types::nat();
      }
      if !tys.iter().any(|(y, _)| *y == x) {
        tys.push((x, ty));
      }
    }
    tys
  }

  /// Is `h` `(NOT (EQUAL (CONS ..) NIL))` (or `(IF (EQUAL (CONS ..) NIL) NIL T)`, or a CONS)?
  fn cons_not_nil(&self, cx: &Ctx, h: E) -> bool {
    let env = &self.lg.env;
    let (cons_t, not_t, if_t, eq_t, nil_t) = (env.term_id("CONS"), env.term_id("NOT"), env.term_id("IF"), env.term_id("EQUAL"), env.term_id("NIL"));
    let is = |e: E, t: u32| matches!(cx.node(e), Node::App(u, _) if *u == t);
    let cons_nil = |e: E| matches!(cx.node(e), Node::App(t, xs) if *t == eq_t && is(xs[0], cons_t) && is(xs[1], nil_t));
    match cx.node(h) {
      Node::App(t, _) if *t == cons_t => true,
      Node::App(t, xs) if *t == not_t => cons_nil(xs[0]),
      Node::App(t, xs) if *t == if_t => cons_nil(xs[0]) && is(xs[1], nil_t) && is(xs[2], env.term_id("T")),
      _ => false,
    }
  }

  /// The tester gate: test `child`, proposed by `process`; on a miss, record it.
  pub fn gate(&mut self, process: &str, child: &Child<'_>) -> GateResult {
    let (r, clause) = self.gate_test(child);
    if !r.passed() {
      let rej = Rejected { process: process.into(), clause, why: r.clone() };
      // (shown under PROVABLE_WF_DEBUG, its clause cut short)
      self.st.wf.log.push(rej.sexp().to_string().chars().take(600).collect());
      self.st.wf.gate.rejected.push(rej);
    }
    r
  }

  /// The test of the gate, recording nothing: the result and the clause in Provable Lisp syntax.
  pub fn gate_test(&mut self, child: &Child<'_>) -> (GateResult, Sexp) {
    let env = &self.lg.env;
    let prog0: &Program = self.lg.prog;
    let cx = child.cx;
    let untested = |m: String, c: Sexp| (GateResult::Untested(m), c);
    // the logic trees, and the clause's variables in order of occurrence
    let none = HashMap::new();
    // (a hypothesis that a CONS is not NIL is true: a tree's `(not (= t tip))`
    // once the tree is eliminated to its parts; it is left out, as it need
    // not decode: the parts of a tree are no list)
    let hyps: Vec<E> = child.hyps.iter().copied().filter(|&h| !self.cons_not_nil(cx, h)).collect();
    let terms: Vec<E> = hyps.iter().copied().chain([child.goal]).collect();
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
          let known = EXACT.contains(&n) || n.starts_with("p_") || defs.contains(t) || (xs.is_empty() && ["T", "NIL", "ZERO", "ONE"].contains(&n)) || (xs.is_empty() && (n.starts_with("Q_") || crate::logic::is_lit_name(n))) || n == "CONSP";
          if !known && bad.is_none() {
            *bad = Some(format!("no Provable Lisp form for {n}"));
          }
          for &a in xs.iter() {
            walk(env, cx, a, vars, bad, defs);
          }
        }
      }
    }
    // (a nullary def is written as a bare name, which decodes to no Provable Lisp term)
    let defs: HashSet<u32> = self.lg.st.defs.values().map(|d| d.term).filter(|&t| !env.terms[t as usize].args.is_empty()).collect();
    for &e in &terms {
      walk(env, cx, e, &mut vars, &mut bad, &defs);
    }
    if let Some(m) = bad {
      return untested(m, raw);
    }
    // the variables' types: given, else from a type literal
    let obj = self.lg.obj();
    let mut tys: HashMap<E, Ty> = child.types.iter().cloned().collect();
    for (x, ty) in self.lit_types(cx, &hyps) {
      tys.entry(x).or_insert(ty);
    }
    // Provable Lisp names: the kernel's (`v_xs` is `xs`, `s0` stays), unless taken
    let mut taken: HashSet<String> = ["true", "false", "nil", "_"].iter().map(|s| s.to_string()).collect();
    taken.extend(prog0.defs.keys().chain(prog0.ctors.keys()).chain(prog0.impls.keys()).map(|s| s.to_string()));
    let mut names = Names::new(prog0, self.lg);
    let mut known: Vec<(Sym, Ty)> = vec![];
    let mut renaming: HashMap<Sym, Sym> = HashMap::new();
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
      renaming.insert(n.clone(), format!("v{k}").into());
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
    let seed = seed_of(&rename(&clause, &renaming).to_string());
    let prog = self.st.wf.gate.scratch.get_or_insert_with(|| prog0.clone());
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

/// Destructor elimination (plan M5.1): the terms of a clause that are written
/// as the cons of their parts. A term `v` is eliminated when `(CONSP v)` is a
/// fact of the clause, `(CAR v)` or `(CDR v)` occurs in it, and `v` is a free
/// variable or a part of an eliminated term (so `v` and its parts never stand
/// apart in the child: it is equivalent to the parent). In the child clause `v`
/// is `(CONS a d)` throughout, with `a` and `d` the parts (fresh variables, or
/// eliminated in their turn); the type literal of `v` there gives the parts
/// their types (`(p_List_Nat (CONS a d))` opens to the types of `a` and `d`).
/// ACL2's `car-cdr-elim`; it is not lossy, and not gated (plan 3.5).
#[derive(Default)]
pub struct Elim {
  /// The eliminated terms of the parent's context, ancestors first, each with
  /// its parts `(CAR v)`, `(CDR v)` and the proof `G -> (CONS (CAR v) (CDR v)) = v`.
  pub elim: Vec<(E, E, E, P)>,
}

impl Elim {
  /// The parts of `e`, when it is eliminated.
  pub fn parts(&self, e: E) -> Option<(E, E)> { self.elim.iter().find(|x| x.0 == e).map(|x| (x.1, x.2)) }
  /// A part of an eliminated term that is not eliminated itself: a fresh variable of the child.
  pub fn is_part(&self, e: E) -> bool { self.parts(e).is_none() && self.elim.iter().any(|x| x.1 == e || x.2 == e) }
  /// A `(CONSP v)` literal (under any even number of `NOT`s) about an
  /// eliminated `v`: true in the child (`v` is a CONS there).
  pub fn is_test(&self, cx: &Ctx, not_t: u32, consp: u32, mut e: E, mut neg: bool) -> bool {
    while let Node::App(t, xs) = cx.node(e) {
      if *t != not_t || xs.len() != 1 {
        break;
      }
      (e, neg) = (xs[0], !neg);
    }
    !neg && matches!(cx.node(e), Node::App(t, xs) if *t == consp && xs.len() == 1 && self.parts(xs[0]).is_some())
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// The destructor terms of the clause (the literals `lits`, each `(term,
  /// negated, proof under c)`, and the conclusion `g`) that can be eliminated
  /// (see [`Elim`]). A variable that occurs in `keep` (the interface laws,
  /// which the child takes as they are) is not eliminated.
  pub(crate) fn elim_destructors(&mut self, cx: &mut Ctx, c: &Context, lits: &[(E, bool, P)], g: E, keep: &[E]) -> KResult<Elim> {
    let (car, cdr, obj, not_t) = (self.tid("CAR"), self.tid("CDR"), self.lg.obj(), self.tid("NOT"));
    let mut terms: Vec<E> = lits.iter().map(|l| l.0).collect();
    terms.push(g);
    // the literals with their NOTs taken off: (CONSP v) as `G -> holds (CONSP v)`
    let mut pos: Vec<(E, P)> = vec![];
    for &(mut a, mut neg, mut p) in lits {
      while let Node::App(t, xs) = cx.node(a).clone() {
        if t != not_t || xs.len() != 1 {
          break;
        }
        p = self.lg.env.use_thm(cx, if neg { "NOT_nhd" } else { "NOT_hd" }, &[p], &[], None)?;
        (a, neg) = (xs[0], !neg);
      }
      if !neg {
        pos.push((a, p));
      }
    }
    // the destructor terms of the clause, (CAR e) and (CDR e), outermost first
    fn chains(cx: &Ctx, e: E, car: u32, cdr: u32, out: &mut Vec<E>, seen: &mut HashSet<E>) {
      if !seen.insert(e) {
        return;
      }
      if let Node::App(t, xs) = cx.node(e) {
        if (*t == car || *t == cdr) && xs.len() == 1 {
          out.push(e);
        }
        for &a in xs.iter() {
          chains(cx, a, car, cdr, out, seen);
        }
      }
    }
    let (mut ds, mut seen) = (vec![], HashSet::new());
    for &t in &terms {
      chains(cx, t, car, cdr, &mut ds, &mut seen);
    }
    let mut kept = HashSet::new();
    for &t in keep {
      chains(cx, t, car, cdr, &mut vec![], &mut kept);
    }
    let arg = |cx: &Ctx, d: E| match cx.node(d) {
      Node::App(_, xs) => xs[0],
      _ => d,
    };
    let mut el = Elim::default();
    loop {
      let mut found = None;
      for &d in &ds {
        let v = arg(cx, d);
        if el.parts(v).is_some() {
          continue;
        }
        // (a free variable of the clause: a variable not bound by a law's binder, or a dummy)
        let free = match cx.node(v) {
          Node::Var(_) => !cx.is_bound(v),
          Node::Dummy(..) => true,
          Node::App(..) => false,
        };
        let root = free && cx.sort(v) == obj && !kept.contains(&v);
        if !root && !el.is_part(v) {
          continue;
        }
        let consp = cx.app_n(&self.lg.env, "CONSP", &[v])?;
        let hl = match pos.iter().find(|x| x.0 == consp) {
          Some(&(_, p)) => Some(p),
          None => c.holds_fact(&self.lg.env, cx, consp)?,
        };
        if let Some(hl) = hl {
          found = Some((v, hl));
          break;
        }
      }
      let Some((v, hl)) = found else { break };
      let env = &self.lg.env;
      let b0 = env.use_thm(cx, "CONSP_bool", &[], &[("a", v)], None)?;
      let bp = env.use_thm(cx, "hd_bool", &[b0, hl], &[], None)?;
      let ci = env.use_thm(cx, "CONS_CAR_CDRi", &[], &[("a", v)], None)?;
      let q = env.use_thm(cx, "syl", &[ci, bp], &[], None)?;
      let (a, d) = (cx.app_n(env, "CAR", &[v])?, cx.app_n(env, "CDR", &[v])?);
      el.elim.push((v, a, d, q));
    }
    Ok(el)
  }

  /// The parent from the child's instance: `G -> holds s'` from `p : G -> holds
  /// s`, where `s` has each eliminated `v` written `(CONS (CAR v) (CDR v))`
  /// (its parts likewise), rewritten back to `v` by `CONS_CAR_CDR`.
  pub(crate) fn elim_restore(&self, cx: &mut Ctx, g: E, el: &Elim, s: E, p: P) -> KResult<(E, P)> {
    let env = &self.lg.env;
    let mut rw: HashMap<E, (E, P)> = HashMap::new();
    let mut ex: HashMap<E, E> = HashMap::new();
    // innermost first: E(v) = (CONS E(CAR v) E(CDR v))
    for &(v, a, d, q) in el.elim.iter().rev() {
      let (ea, ed) = (ex.get(&a).copied().unwrap_or(a), ex.get(&d).copied().unwrap_or(d));
      let ev = cx.app_n(env, "CONS", &[ea, ed])?;
      // G -> E(v) = (CONS (CAR v) (CDR v)) = v
      let q = match pf::congr(env, cx, g, ev, &rw)? {
        Some((_, r)) => pf::eqtrd(env, cx, Some(r), Some(q))?.unwrap(),
        None => q,
      };
      ex.insert(v, ev);
      rw.insert(ev, (v, q));
    }
    let Some((s2, q)) = pf::congr(env, cx, g, s, &rw)? else { return Ok((s, p)) };
    let iff = env.use_thm(cx, "holdseqd", &[q], &[], None)?;
    Ok((s2, env.use_thm(cx, "mpbid", &[iff, p], &[], None)?))
  }
}

/// The child of a pushed clause after the lossy processes (plan M5.2 to
/// M5.4), in the order ACL2's waterfall runs them after simplification and
/// destructor elimination: (equal variables substituted,) fertilize,
/// generalize, eliminate irrelevance. Each
/// step is gated (`Prover::gate`); the child implies the parent, and is proved
/// as a lemma of its own (`Prover::push` inducts on it). The parent is then the
/// lemma's instance ([`Prover::lossy_restore`]): the generalized variables at
/// the terms they replace, the child's hypotheses discharged from the parent's,
/// the fertilized conclusion rewritten back by the hypothesis it used.
pub struct Lossy {
  /// The child lemma `(IMPLIES h1 (.. g))`, in a context of its own: the
  /// parent's variables, then one per generalized term.
  pub cx: Ctx,
  pub goal: E,
  /// The steps taken, for the log (`fertilize (EQUAL a b): x by a`, ..).
  pub steps: Vec<String>,
  /// The steps as events, for the proof record (when it is on), and the
  /// generalized variables: their names here, the terms, their types.
  pub rec: Vec<crate::steps::Ev>,
  pub rec_gens: Vec<(String, Sexp, Ty)>,
  /// The parent's hypotheses assumed one by one: `ctxs[i]` has the first `i`.
  ctxs: Vec<Context>,
  hyps: Vec<E>,
  concl: E,
  /// The child's hypotheses in the parent's terms, each proved under all of the parent's.
  kept: Vec<(E, P)>,
  /// `G -> c = concl`, `c` the child's conclusion in the parent's terms (by the
  /// substituted and the fertilizing hypotheses); None when they are one.
  back: Option<P>,
  /// The generalized terms: the child's variables from `nvars` on.
  gens: Vec<E>,
  nvars: usize,
}

fn closed(cx: &Ctx, e: E) -> bool {
  match cx.node(e) {
    Node::App(_, xs) => xs.iter().all(|&a| closed(cx, a)),
    _ => false,
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// The lossy processes on a pushed clause `goal` (the lemma `(IMPLIES h1 (..
  /// g))` that `push` builds, which simplification did not prove). None when
  /// no step is taken.
  pub(crate) fn lossy(&mut self, cx: &mut Ctx, goal: E) -> KResult<Option<Lossy>> {
    let imp = self.tid("IMPLIES");
    let (mut hyps, mut g) = (vec![], goal);
    while let Node::App(t, xs) = cx.node(g).clone() {
      if t != imp {
        break;
      }
      hyps.push(xs[0]);
      g = xs[1];
    }
    if cx.vars.iter().any(|v| v.bound) || cx.vars.iter().any(|v| v.sort != self.lg.obj()) {
      return Ok(None);
    }
    let env = &self.lg.env;
    let tru = cx.app_n(env, "tru", &[])?;
    let mut ctxs = vec![Context::of(env, cx, tru)?];
    for &h in &hyps {
      let hh = pf::holds(env, cx, h)?;
      let c = ctxs.last().unwrap().extend(env, cx, hh)?;
      ctxs.push(c);
    }
    let cn = ctxs.last().unwrap().clone();
    let mut kept: Vec<(E, P)> = vec![];
    for &h in &hyps {
      let hh = pf::holds(env, cx, h)?;
      kept.push((h, cn.find(hh).unwrap()));
    }
    let types = self.lit_types(cx, &hyps);
    let mut steps = vec![];
    use crate::steps::Ev;
    let on = self.rec_on();
    let mut rec: Vec<Ev> = vec![];
    let mut rec_gens: Vec<(String, Sexp, Ty)> = vec![];
    // (`:do-not` on "Goal" rules a process out)
    let off = |p: &str| self.st.wf.do_not.iter().any(|x| x == p);
    let (no_fert, no_gen, no_irr) = (off("fertilize"), off("generalize"), off("eliminate-irrelevance"));
    // the child's conclusion, and `G -> concl_f = g` (None while it is `g`)
    let (mut concl_f, mut back): (E, Option<P>) = (g, None);
    let eq_t = self.tid("EQUAL");
    let is_var = |cx: &Ctx, e: E| matches!(cx.node(e), Node::Var(_));
    // two variables equal (ACL2 substitutes in simplification; count-rev's
    // `(= n h)`): `v` becomes `t` throughout and the hypothesis `(EQUAL v t)`
    // goes. The clause is equivalent to the parent (its instance at `v := t`),
    // and is not gated. (A variable equal to a constant is left alone: it
    // costs zip-append-eq its induction.)
    loop {
      let mut found = None;
      for (i, &(h, hp)) in kept.iter().enumerate() {
        let Node::App(t, xs) = cx.node(h).clone() else { continue };
        if t != eq_t {
          continue;
        }
        if is_var(cx, xs[0]) && is_var(cx, xs[1]) && xs[0] != xs[1] {
          found = Some((i, xs[0], xs[1], hp, false));
        }
        if found.is_some() {
          break;
        }
      }
      let Some((i, v, t, hp, flip)) = found else { break };
      let env = &self.lg.env;
      let mut q = env.use_thm(cx, "holds_EQUAL", &[hp], &[], None)?;
      if flip {
        q = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
      }
      let rw: HashMap<E, (E, P)> = [(v, (t, q))].into();
      let mut next: Vec<(E, P)> = vec![];
      for (j, &(h, p)) in kept.iter().enumerate() {
        if j == i {
          continue;
        }
        let (h2, p2) = match pf::congr(env, cx, cn.g, h, &rw)? {
          Some((h2, e)) => {
            let iff = env.use_thm(cx, "holdseqd", &[e], &[], None)?;
            (h2, env.use_thm(cx, "mpbid", &[iff, p], &[], None)?)
          }
          None => (h, p),
        };
        if !next.iter().any(|x| x.0 == h2) {
          next.push((h2, p2));
        }
      }
      if let Some((g2, e)) = pf::congr(env, cx, cn.g, concl_f, &rw)? {
        let e = env.use_thm(cx, "eqcomd", &[e], &[], None)?;
        back = pf::eqtrd(env, cx, Some(e), back)?;
        concl_f = g2;
      }
      steps.push(format!("substitute: {} by {}", env.show(cx, v), env.show(cx, t)));
      if on {
        rec.push(Ev::Subst { v: crate::report::tree(&self.lg.env, cx, v, &HashMap::new()), t: crate::report::tree(&self.lg.env, cx, t, &HashMap::new()) });
      }
      kept = next;
    }
    // M5.2 fertilize: an equality hypothesis (EQUAL a b) whose side `x` occurs
    // in the conclusion and whose other side `y` does not: `x` is replaced by
    // `y` (in one side only, when the conclusion is an equality with `x`
    // on both sides: ACL2's cross-fertilization), and the hypothesis is
    // dropped, with every hypothesis that contains it
    let g1 = concl_f;
    'fert: for i in 0..if no_fert { 0 } else { kept.len() } {
      let (h, hp) = kept[i];
      let Node::App(t, xs) = cx.node(h).clone() else { continue };
      if t != eq_t {
        continue;
      }
      for (x, y) in [(xs[1], xs[0]), (xs[0], xs[1])] {
        if !pf::contains(cx, g1, x) || pf::contains(cx, g1, y) || closed(cx, x) {
          continue;
        }
        let env = &self.lg.env;
        let gf = match cx.node(g1).clone() {
          // (cross-fertilization: the hypothesis's right side is replaced in
          // the conclusion's right side, its left side in the left side, so
          // a theorem stated the other way round, hypothesis and conclusion
          // both turned, is fertilized the same way)
          Node::App(t, ys) if t == eq_t && pf::contains(cx, ys[0], x) && pf::contains(cx, ys[1], x) => {
            if x == xs[1] {
              let b = pf::replace(env, cx, ys[1], x, y, &mut HashMap::new())?;
              cx.app(env, t, &[ys[0], b])?
            } else {
              let a = pf::replace(env, cx, ys[0], x, y, &mut HashMap::new())?;
              cx.app(env, t, &[a, ys[1]])?
            }
          }
          _ => pf::replace(env, cx, g1, x, y, &mut HashMap::new())?,
        };
        // (the rewrite back must give the conclusion)
        if pf::replace(env, cx, gf, y, x, &mut HashMap::new())? != g1 {
          continue;
        }
        let keep: Vec<(E, P)> = kept.iter().copied().filter(|&(k, _)| !pf::contains(cx, k, h)).collect();
        // Provable Lisp's simplifier rewrites with the hypothesis, as ACL2's
        // fertilization does in the other direction: `x` in the conclusion
        // may be the result of that (rev-append: `(append (rev ys) (rev t))`),
        // and putting `y` back undoes it. The step is taken when `y` shares
        // a call with the other side then (a generalization: rev-rev's
        // `(rev d)`); otherwise the hypothesis is only dropped (ACL2's clause
        // after its fertilization), and the replacement is tried last.
        let keep_e: Vec<E> = keep.iter().map(|k| k.0).collect();
        let useful = self.gen_candidates(cx, &keep_e, gf).iter().any(|&t| pf::contains(cx, y, t));
        for replace in if useful { [true, false] } else { [false, true] } {
          let goal = if replace { gf } else { g1 };
          let child = Child { cx: &*cx, hyps: keep_e.clone(), goal, types: types.clone() };
          if !self.gate("fertilize", &child).passed() {
            continue;
          }
          let env = &self.lg.env;
          if !replace {
            steps.push(format!("fertilize: drop {} (used by simplification)", env.show(cx, h)));
            if on {
              rec.push(Ev::FertDrop { h: crate::report::tree(&self.lg.env, cx, h, &HashMap::new()) });
            }
            kept = keep;
            break 'fert;
          }
          let mut q = env.use_thm(cx, "holds_EQUAL", &[hp], &[], None)?;
          if x == xs[0] {
            q = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
          }
          // G -> gf = g1, by y = x
          let rw: HashMap<E, (E, P)> = [(y, (x, q))].into();
          let Some((g2, e)) = pf::congr(env, cx, cn.g, gf, &rw)? else { continue };
          if g2 != g1 {
            continue;
          }
          back = pf::eqtrd(env, cx, Some(e), back)?;
          steps.push(format!("fertilize: {} by {} (from {})", env.show(cx, x), env.show(cx, y), env.show(cx, h)));
          if on {
            rec.push(Ev::Fert { x: crate::report::tree(&self.lg.env, cx, x, &HashMap::new()), y: crate::report::tree(&self.lg.env, cx, y, &HashMap::new()), h: crate::report::tree(&self.lg.env, cx, h, &HashMap::new()) });
          }
          (concl_f, kept) = (gf, keep);
          break 'fert;
        }
      }
    }
    // M5.3 generalize: the maximal calls of defs common to the two sides of
    // the conclusion, or to a hypothesis and the conclusion, become fresh
    // variables, each with the type hypothesis of the call's type (proved
    // from the clause's own hypotheses by simplification with the type lemmas)
    let (mut gens, mut gen_tys): (Vec<E>, Vec<Ty>) = (vec![], vec![]);
    let cands = self.gen_candidates(cx, &kept.iter().map(|k| k.0).collect::<Vec<_>>(), concl_f);
    if !cands.is_empty() && !no_gen {
      let mut lits: Vec<(E, P)> = vec![];
      let mut tys: Vec<Ty> = vec![];
      let mut ok_gens = vec![];
      for t in cands {
        let Some(ty) = self.term_ty(cx, t, &types) else { continue };
        let Some(lit) = self.lg.type_hyp(cx, &ty, t)? else { continue };
        let on = std::mem::replace(&mut self.st.wf.on, false);
        let r = self.prove_leaf(cx, &cn, lit);
        self.st.wf.on = on;
        let Ok(p) = r? else { continue };
        ok_gens.push(t);
        lits.push((lit, p));
        tys.push(ty);
      }
      if !ok_gens.is_empty() {
        let mut hs: Vec<(E, P)> = kept.clone();
        hs.extend(lits.iter().copied());
        let hs_e: Vec<E> = hs.iter().map(|k| k.0).collect();
        if let Some(names) = self.gate_child("generalize", cx, &hs_e, concl_f, &ok_gens, &tys, &types)? {
          let env = &self.lg.env;
          for ((&t, n), ty) in ok_gens.iter().zip(names).zip(&tys) {
            steps.push(format!("generalize: {} to {n}", env.show(cx, t)));
            if on {
              rec.push(Ev::Gen { t: crate::report::tree(&self.lg.env, cx, t, &HashMap::new()), v: Sexp::sym(&n) });
              rec_gens.push((n, crate::report::tree(&self.lg.env, cx, t, &HashMap::new()), ty.clone()));
            }
          }
          (gens, kept, gen_tys) = (ok_gens, hs, tys);
        }
      }
    }
    // M5.4 eliminate irrelevance: the hypotheses that share no variable (a
    // generalized term counts as one) with the conclusion, nor with the
    // hypotheses that do, are dropped. Type hypotheses join no variables: one
    // is kept when it is about a variable that stays.
    if !no_irr {
      let hs_e: Vec<E> = kept.iter().map(|k| k.0).collect();
      let keep = self.relevant(cx, &hs_e, concl_f, &gens);
      if keep.iter().any(|k| !k) {
        let sub: Vec<E> = hs_e.iter().zip(&keep).filter(|x| *x.1).map(|x| *x.0).collect();
        if self.gate_child("irrelevance", cx, &sub, concl_f, &gens, &gen_tys, &types)?.is_some() {
          let env = &self.lg.env;
          let dropped: Vec<String> = hs_e.iter().zip(&keep).filter(|x| !*x.1).map(|x| env.show(cx, *x.0)).collect();
          steps.push(format!("irrelevance: drop {}", dropped.join(", ")));
          if on {
            rec.push(Ev::Irr { drop: hs_e.iter().zip(&keep).filter(|x| !*x.1).map(|x| crate::report::tree(&self.lg.env, cx, *x.0, &HashMap::new())).collect() });
          }
          kept = kept.into_iter().zip(keep).filter(|x| x.1).map(|x| x.0).collect();
        }
      }
    }
    if steps.is_empty() {
      return Ok(None);
    }
    let nvars = cx.vars.len();
    let (cx3, hs3, g3) = self.lossy_child(cx, &kept.iter().map(|k| k.0).collect::<Vec<_>>(), concl_f, &gens)?;
    let mut cx3 = cx3;
    let env = &self.lg.env;
    let mut goal3 = g3;
    for &h in hs3.iter().rev() {
      goal3 = cx3.app_n(env, "IMPLIES", &[h, goal3])?;
    }
    Ok(Some(Lossy { cx: cx3, goal: goal3, steps, rec, rec_gens, ctxs, hyps, concl: g, kept, back, gens, nvars }))
  }

  /// Gate the child with hypotheses `hyps` and conclusion `g` (terms of `cx`),
  /// `gens` generalized to variables of types `gen_tys`: the new variables'
  /// names when it passes.
  #[allow(clippy::too_many_arguments)]
  fn gate_child(&mut self, process: &str, cx: &Ctx, hyps: &[E], g: E, gens: &[E], gen_tys: &[Ty], types: &[(E, Ty)]) -> KResult<Option<Vec<String>>> {
    let (cx3, hs3, g3) = self.lossy_child(cx, hyps, g, gens)?;
    let n = cx.vars.len();
    let mut types3: Vec<(E, Ty)> = types.iter().filter_map(|(e, ty)| match cx.node(*e) {
      Node::Var(i) => Some((cx3.var(*i as usize), ty.clone())),
      _ => None,
    }).collect();
    types3.extend(gen_tys.iter().enumerate().map(|(j, ty)| (cx3.var(n + j), ty.clone())));
    let child = Child { cx: &cx3, hyps: hs3, goal: g3, types: types3 };
    Ok(self.gate(process, &child).passed().then(|| (0..gens.len()).map(|j| cx3.vars[n + j].name.clone()).collect()))
  }

  /// Which hypotheses are relevant (M5.4): those whose variables (each term
  /// of `gens` counting as one) meet the conclusion's, or those of a relevant
  /// hypothesis that is not a type hypothesis; a type hypothesis is relevant
  /// when one of its variables is.
  fn relevant(&self, cx: &Ctx, hyps: &[E], g: E, gens: &[E]) -> Vec<bool> {
    fn atoms(cx: &Ctx, e: E, gens: &[E], out: &mut Vec<E>) {
      if gens.contains(&e) || matches!(cx.node(e), Node::Var(_) | Node::Dummy(..)) {
        if !out.contains(&e) {
          out.push(e);
        }
        return;
      }
      if let Node::App(_, xs) = cx.node(e) {
        xs.iter().for_each(|&a| atoms(cx, a, gens, out));
      }
    }
    let none = HashMap::new();
    // (p x), (INTEGERP x) .., (NOT (LT x 0)), and conjunctions of them
    fn is_type(p: &Prover<'_, '_>, cx: &Ctx, e: E, none: &HashMap<E, E>) -> bool {
      let env = &p.lg.env;
      let Node::App(t, xs) = cx.node(e) else { return false };
      let n = env.terms[*t as usize].name.as_str();
      let lt0 = |a: E| matches!(rp::tree(env, cx, a, none).as_list(), Some([l, _, z]) if l.is_sym("LT") && matches!(z, Sexp::Num(k) if k == &0.into()));
      match n {
        "INTEGERP" | "BOOLEANP" | "STRINGP" | "ACL2_NUMBERP" | "natp" => true,
        "NOT" => lt0(xs[0]),
        "AND" => is_type(p, cx, xs[0], none) && is_type(p, cx, xs[1], none),
        "IF" if rp::tree(env, cx, xs[2], none).is_sym("NIL") => is_type(p, cx, xs[0], none) && is_type(p, cx, xs[1], none),
        "IF" if rp::tree(env, cx, xs[1], none).is_sym("NIL") && rp::tree(env, cx, xs[2], none).is_sym("T") => lt0(xs[0]),
        _ => xs.len() == 1 && p.lg.st.pred_types.iter().any(|(_, q)| q == t),
      }
    }
    let av: Vec<Vec<E>> = hyps.iter().map(|&h| {
      let mut o = vec![];
      atoms(cx, h, gens, &mut o);
      o
    }).collect();
    let ty: Vec<bool> = hyps.iter().map(|&h| is_type(self, cx, h, &none)).collect();
    let mut rel = vec![];
    atoms(cx, g, gens, &mut rel);
    loop {
      let mut grew = false;
      for (i, a) in av.iter().enumerate() {
        if !ty[i] && a.iter().any(|x| rel.contains(x)) {
          for &x in a {
            if !rel.contains(&x) {
              rel.push(x);
              grew = true;
            }
          }
        }
      }
      if !grew {
        break;
      }
    }
    av.iter().map(|a| a.iter().any(|x| rel.contains(x))).collect()
  }

  /// The terms generalization replaces (M5.3): the calls of defs, with a
  /// variable in them, that occur in both sides of the conclusion `(EQUAL a
  /// b)`, or in a hypothesis and the conclusion; the maximal ones.
  fn gen_candidates(&self, cx: &Ctx, hyps: &[E], g: E) -> Vec<E> {
    let defs: HashSet<u32> = self.lg.st.defs.values().map(|d| d.term).collect();
    fn calls(cx: &Ctx, e: E, defs: &HashSet<u32>, out: &mut Vec<E>) {
      if let Node::App(t, xs) = cx.node(e) {
        if defs.contains(t) && !closed(cx, e) && !out.contains(&e) {
          out.push(e);
        }
        for &a in xs.iter() {
          calls(cx, a, defs, out);
        }
      }
    }
    let mut cg = vec![];
    calls(cx, g, &defs, &mut cg);
    let mut common: Vec<E> = vec![];
    let add = |xs: &[E], ys: &[E], common: &mut Vec<E>| {
      for &x in xs {
        if ys.contains(&x) && !common.contains(&x) {
          common.push(x);
        }
      }
    };
    if let Node::App(t, xs) = cx.node(g) {
      if *t == self.tid("EQUAL") {
        let (mut ca, mut cb) = (vec![], vec![]);
        calls(cx, xs[0], &defs, &mut ca);
        calls(cx, xs[1], &defs, &mut cb);
        add(&ca, &cb, &mut common);
      }
    }
    for &h in hyps {
      let mut ch = vec![];
      calls(cx, h, &defs, &mut ch);
      add(&ch, &cg, &mut common);
    }
    let all = common.clone();
    common.retain(|&t| !all.iter().any(|&u| u != t && pf::contains(cx, u, t)));
    common
  }

  /// The Provable Lisp type of a term: a variable's from `types`, a def call's from
  /// the def's result type, its type variables bound by the arguments' types.
  fn term_ty(&self, cx: &Ctx, e: E, types: &[(E, Ty)]) -> Option<Ty> {
    fn bind(p: &Ty, a: &Ty, m: &mut HashMap<Sym, Ty>) {
      match (p, a) {
        (Ty::Tv(n), _) => {
          m.entry(n.clone()).or_insert_with(|| a.clone());
        }
        (Ty::Con(n, ps), Ty::Con(k, as_)) if n == k && ps.len() == as_.len() => ps.iter().zip(as_.iter()).for_each(|(p, a)| bind(p, a, m)),
        _ => {}
      }
    }
    match cx.node(e) {
      Node::Var(_) => types.iter().find(|x| x.0 == e).map(|x| x.1.clone()),
      Node::App(t, xs) => {
        let name = self.lg.st.defs.iter().find(|(_, d)| d.term == *t)?.0.clone();
        let d = self.lg.prog.defs.get(&name)?;
        if d.params.len() != xs.len() {
          return None;
        }
        let mut m = HashMap::new();
        for (p, &a) in d.params.iter().zip(xs.iter()) {
          if let Some(at) = self.term_ty(cx, a, types) {
            bind(&p.ty, &at, &mut m);
          }
        }
        Some(crate::types::subst(&d.ret, &m))
      }
      Node::Dummy(..) => None,
    }
  }

  /// The child's context (the variables of `cx`, then one per term of `gens`,
  /// named `s<n>` on) and the hypotheses and conclusion there.
  fn lossy_child(&self, cx: &Ctx, hyps: &[E], g: E, gens: &[E]) -> KResult<(Ctx, Vec<E>, E)> {
    let env = &self.lg.env;
    let n = cx.vars.len();
    let mut vars = cx.vars.clone();
    for j in 0..gens.len() {
      let mut name = format!("s{}", n + j);
      while vars.iter().any(|v| v.name == name) {
        name.push('_');
      }
      vars.push(VarInfo { name, sort: self.lg.obj(), bound: false });
    }
    let mut cx3 = Ctx::new(env, vars);
    fn tr(env: &Env, cx: &Ctx, cx3: &mut Ctx, e: E, gens: &[E], n: usize, memo: &mut HashMap<E, E>) -> KResult<E> {
      if let Some(j) = gens.iter().position(|&t| t == e) {
        return Ok(cx3.var(n + j));
      }
      if let Some(&r) = memo.get(&e) {
        return Ok(r);
      }
      let r = match cx.node(e).clone() {
        Node::Var(i) => cx3.var(i as usize),
        Node::App(t, xs) => {
          let mut ys = vec![];
          for &a in xs.iter() {
            ys.push(tr(env, cx, cx3, a, gens, n, memo)?);
          }
          cx3.app(env, t, &ys)?
        }
        Node::Dummy(..) => return Err(crate::kernel::KernelError("internal: a dummy in a pushed clause".into())),
      };
      memo.insert(e, r);
      Ok(r)
    }
    let mut memo = HashMap::new();
    let mut hs = vec![];
    for &h in hyps {
      hs.push(tr(env, cx, &mut cx3, h, gens, n, &mut memo)?);
    }
    let g3 = tr(env, cx, &mut cx3, g, gens, n, &mut memo)?;
    Ok((cx3, hs, g3))
  }

  /// The parent clause from the child's proof `p` (closed, of `holds goal` in
  /// `l.cx`): `holds goal` of the parent, closed, in `cx`.
  pub(crate) fn lossy_restore(&mut self, cx: &mut Ctx, mut l: Lossy, p: P) -> KResult<P> {
    let name = format!("t_lossy_{}", self.lg.env.thms.len());
    self.lg.env.add_thm(&name, &mut l.cx, p, false)?;
    let mut sub: Vec<(String, E)> = (0..l.nvars).map(|i| (cx.vars[i].name.clone(), cx.var(i))).collect();
    for (j, &t) in l.gens.iter().enumerate() {
      sub.push((l.cx.vars[l.nvars + j].name.clone(), t));
    }
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let env = &self.lg.env;
    let cn = l.ctxs.last().unwrap();
    let inst = env.use_thm(cx, &name, &[], &sub, None)?;
    let mut p = pf::a1i(env, cx, inst, cn.g)?;
    for &(_, hp) in &l.kept {
      p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
    }
    if let Some(e) = l.back {
      let iff = env.use_thm(cx, "holdseqd", &[e], &[], None)?;
      p = env.use_thm(cx, "mpbid", &[iff, p], &[], None)?;
    }
    let mut b = l.concl;
    for i in (0..l.hyps.len()).rev() {
      p = self.implies_intro(cx, &l.ctxs[i], l.hyps[i], b, p)?;
      b = cx.app_n(&self.lg.env, "IMPLIES", &[l.hyps[i], b])?;
    }
    self.lg.env.use_thm(cx, "trud", &[p], &[], None)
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
    (defthm rev-rev-gen ((ys (List Nat)) (xs (List Nat))) (= (rev ys) xs))
    (defthm rev-rev-gen2 ((us (List Nat)) (vs (List Nat))) (= (rev us) vs))
    ;; true clauses: the gate passes them
    (defthm ln-gen ((zs (List Nat))) (= (ln (rev zs)) (ln zs)))
    (defthm nat-gen ((n Nat) (xs (List Nat))) (implies (= (ln xs) 0) (< 0 (+ n 1))))";

  /// Each property's statement as the lemma form `(IMPLIES (type hyps) body)`,
  /// gated as `generalize`, with the variables' types given (`typed`) or left
  /// to the type literals: the results, the records shown, the clauses shown.
  fn gate(names: &[&str], typed: bool) -> (Vec<GateResult>, Vec<String>, Vec<String>) {
    let mut shown = vec![];
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(DEFS.into())).unwrap();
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
    let recs = pr.st.wf.gate.rejected.iter().map(|r| r.sexp().to_string()).collect();
    (out, recs, shown)
  }

  #[test]
  fn false_generalization_is_rejected_with_its_counterexample() {
    let (rs, recs, shown) = gate(&["rev-rev-gen", "ln-gen", "nat-gen"], false);
    assert!(matches!(&rs[0], GateResult::Falsified(_)), "{:?}", rs[0]);
    assert_eq!(rs[1], GateResult::Passed { tested: 2000 });
    assert_eq!(rs[2], GateResult::Passed { tested: 2000 });
    // only the miss is recorded: the process, the clause in Provable Lisp syntax, the counterexample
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

  /// A clause with no faithful Provable Lisp form is not tested, and the miss is recorded.
  #[test]
  fn untestable_clause_is_a_miss() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(DEFS.into())).unwrap();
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
    assert_eq!(pr.gate("fertilize", &c), GateResult::Untested("no Provable Lisp form for CAR".into()));
    assert_eq!(pr.st.wf.gate.rejected[0].sexp().to_string(), "(miss fertilize :clause (IMPLIES (p_List_Nat s0) (EQUAL (CAR s0) 0)) :untested \"no Provable Lisp form for CAR\")");
  }
}
