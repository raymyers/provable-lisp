//! The committed waterfall (ADR 0003, plan `docs/plans/0003-waterfall-plan.md`
//! section 3.2): the driver of `defthm` proofs.
//!
//! A **clause** is a `Context` (its facts are the literals, with their proofs)
//! and a goal `E`; proving it means `G -> holds goal`. A **process** takes a
//! clause and misses or proves it. The processes, in order:
//!
//! - *simplify*: the prover's `prove_leaf` (rewriting with every enabled rule,
//!   splitting on `IF` tests internally). At each goal it cannot close it calls
//!   back into the driver ([`Prover::wf_hook`]), which runs the remaining
//!   processes on that clause.
//! - *push*: the clause becomes a lemma over fresh variables, proved on its own
//!   (simplify, then induct), added as a theorem and instantiated.
//! - *induct*: the best-scored induction scheme of the clause.
//!
//! Nothing is undone: the first clause that fails fails the theorem
//! ([`Pool::dead`]). The top-level simplify pass runs with the hook off; if it
//! fails, the driver inducts on the original goal (abandon and induct).

use crate::hints::{Hint, ThmSpec};
use crate::induct::Cand;
use crate::kernel::{Ctx, Env, KResult, Node, VarInfo, E, P};
use crate::proof::{used_thms, Fail, Hints, Plan, Session, R};
use std::collections::HashSet;
use crate::proofs::{self as pf, Context};
use crate::logic::mangle;
use crate::lossy::Elim;
use crate::prover::{rule_of, Prover};
use crate::syntax::{show, CanonError, Sexp, Sym};
use crate::types::Ty;
use std::collections::HashMap;

fn kerr<T>(msg: impl Into<String>) -> KResult<T> { Err(crate::kernel::KernelError(msg.into())) }

/// A clause: the literals are the context's facts, the conclusion `goal`.
#[derive(Clone, Copy)]
pub struct Clause<'c> {
  pub ctx: &'c Context,
  pub goal: E,
}

/// What a process does with a clause.
pub enum Outcome {
  /// The process does not apply, or failed.
  Miss,
  /// `G -> holds goal`.
  Proved(P),
}

/// The waterfall's processes, in the order they are tried.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Process {
  Simplify,
  Push,
  Induct,
}

pub const ORDER: [Process; 3] = [Process::Simplify, Process::Push, Process::Induct];

/// How deep pushed clauses nest.
pub const MAX_PUSH_DEPTH: usize = 2;
/// Simplifier steps for one theorem (plan M3.3): one counter, set once per
/// `defthm` and shared by its attempts (simplify, then induct), both lazy
/// passes of each, and every clause pushed from them. Proofs the theorem
/// triggers of lemmas about defs (type lemmas, measures), which are cached and
/// shared by later theorems, have budgets of their own and do not count here.
pub const BUDGET: usize = 110_000;

/// The driver's state inside the prover: whether the hook is on, how deep the
/// pushes are, whether a pushed clause has failed (the theorem has, then), and
/// a log for `CANON_WF_DEBUG`.
#[derive(Default, Clone)]
pub struct Pool {
  pub on: bool,
  pub depth: usize,
  pub dead: bool,
  pub log: Vec<String>,
  /// Goal names (M3.2): the inductions in progress, innermost last.
  pub frames: Vec<Frame>,
  /// The label the next induction takes (`*1`, `*1.1` ..); None for an
  /// induction the driver did not start (a type lemma's), which is not named.
  pub next_label: Option<String>,
  /// The name of the clause being proved (`Goal`, `Subgoal *1/2` ..).
  pub case: String,
  /// Clauses pushed from the top-level simplification (`:otf-flg t`): `*1`, `*2` ..
  pub top_pushed: usize,
  /// The tester gate of the lossy processes, with the steps it turned down (`lossy.rs`).
  pub gate: crate::lossy::Gate,
  /// The lossy processes `:do-not` on "Goal" rules out for the theorem
  /// (`fertilize`, `generalize`, `eliminate-irrelevance`).
  pub do_not: Vec<String>,
  /// Hints on "Subgoal *1/k" (M3.5), applied while that case is proved.
  pub subs: Vec<SubHints>,
  /// The key checkpoints of the theorem (M4.1): the clause simplification
  /// left before the first induction (`Goal` or `Goal'`) ..
  pub top: Option<Checkpoint>,
  /// .. and the clauses that failed under induction, in the order they arose
  /// (a pushed clause before the clauses of its own induction).
  pub failed: Vec<Checkpoint>,
  /// The goal name where the step budget ran out (M4.3), innermost first.
  pub out_at: Option<String>,
  /// The steps the last theorem took, those of them its pushed clauses took,
  /// and the budget if not [`BUDGET`] (tests).
  pub steps: usize,
  pub pushed_steps: usize,
  pub limit: Option<usize>,
  /// In a group induction that failed: the theorem whose case failed.
  pub group_failed: Option<usize>,
  /// In a group induction: the theorem whose cases are being proved (its
  /// hints on "Subgoal *1/k" apply).
  pub member: Option<usize>,
  /// The induction on the original goal last attempted (for its checkpoints' suggestions).
  pub cand: Option<Cand>,
  /// The proof's steps, recorded for `--steps` (`steps.rs`).
  pub rec: crate::steps::Rec,
}

/// A theorem of a `(mutual (defthm ..) ..)` group: its "Goal" hints, in
/// force while its cases of the group's induction are proved.
#[derive(Default, Clone)]
pub struct MemberState {
  pub rules: Vec<crate::rules::Rule>,
  pub defs: std::collections::HashSet<u32>,
  pub insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  pub law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  pub splits: Vec<E>,
  pub expand: Vec<E>,
  /// Pushes on (no `:do-not-induct t`).
  pub on: bool,
}

/// The hints on one induction case, prepared at "Goal" (their terms are over
/// the theorem's variables; `Prover::here` takes them into the case).
#[derive(Default, Clone)]
pub struct SubHints {
  pub name: String,
  pub insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  pub law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  pub splits: Vec<E>,
  pub expand: Vec<E>,
  pub theory: Option<std::collections::BTreeSet<String>>,
  pub rules: Option<Vec<crate::rules::Rule>>,
  pub defs: Option<std::collections::HashSet<u32>>,
  pub do_not_induct: bool,
  /// In a group: the theorem whose hints these are (they apply to its cases).
  pub member: Option<usize>,
  /// The case was reached.
  pub used: bool,
  /// The hints as written, for the proof record.
  pub src: Vec<Sexp>,
}

/// What a case's hints replaced, put back when the case is done.
#[derive(Clone)]
pub struct Restore {
  insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  splits: Vec<E>,
  expand: Vec<E>,
  rules: Option<crate::rules::RuleSet>,
  defs: Option<std::collections::HashSet<u32>>,
  on: bool,
}

/// A key checkpoint (plan M4.1): a clause the waterfall could not prove, by
/// its goal name. The literals and the conclusion are logic trees
/// ([`crate::report::tree`]) over the theorem's own variables: a clause from
/// inside a push is translated back through the push's variables.
#[derive(Clone, Debug, PartialEq)]
pub struct Checkpoint {
  pub name: String,
  /// How many pushes deep the clause arose (0: in the theorem's own induction).
  pub depth: usize,
  pub hyps: Vec<Sexp>,
  pub goal: Sexp,
  /// The enabled rules that matched a term of the clause and whose condition
  /// failed: the rule, the term, the condition.
  pub near: Vec<(String, Sexp, Sexp)>,
}

impl Checkpoint {
  fn subst(&mut self, m: &HashMap<String, Sexp>) {
    fn go(x: &Sexp, m: &HashMap<String, Sexp>) -> Sexp {
      match x {
        Sexp::Sym(s) => m.get(&**s).cloned().unwrap_or_else(|| x.clone()),
        Sexp::List(l) => Sexp::list(l.iter().map(|y| go(y, m)).collect()),
        _ => x.clone(),
      }
    }
    self.hyps = self.hyps.iter().map(|h| go(h, m)).collect();
    self.goal = go(&self.goal, m);
    for (_, a, b) in &mut self.near {
      *a = go(a, m);
      *b = go(b, m);
    }
  }
}

/// An induction in progress: its label, how many cases, how many begun, how
/// many clauses pushed from it.
#[derive(Clone)]
pub struct Frame {
  pub label: Option<String>,
  pub total: usize,
  pub next: usize,
  pub pushed: usize,
  /// What the current case's hints replaced.
  pub restore: Option<Restore>,
}

/// A term with a binder (`lam`): such terms stay out of pushed clauses.
fn binder(cx: &Ctx, e: E, lam: u32) -> bool { matches!(cx.node(e), Node::App(t, xs) if *t == lam || xs.iter().any(|&a| binder(cx, a, lam))) }

/// The process names `:do-not` takes.
const PROCESSES: [&str; 7] = ["preprocess", "simplify", "eliminate-destructors", "fertilize", "generalize", "eliminate-irrelevance", "induct"];

fn debug() -> bool { std::env::var("CANON_WF_DEBUG").is_ok() }

impl<'a, 'p> Session<'a, 'p> {
  /// A proven theorem as a global rule (`rules.rs`). A permutative rule
  /// (commutativity) applies only where it makes the term smaller. A rule
  /// whose left side calls an enabled non-recursive def below its head gets
  /// ACL2's warning (W002): where rewriting an argument produces the def's
  /// call, the call opens before the enclosing term is tried, so the rule
  /// fires only on terms written with the call (`Prover::simp1` tries rules
  /// at a term before its arguments).
  pub(crate) fn add_rule(&mut self, id: u32, name: &str) {
    let Some(r) = rule_of(&self.pr.lg.env, id, name) else { return };
    // (the theory the theorem was stated in decides which defs are enabled)
    let disabled = self.prog.thms.get(name).map(|s| s.disabled.clone()).unwrap_or_default();
    let env = &self.pr.lg.env;
    let defs = self.pr.lg.prog.defs.keys();
    let mut defs: Vec<&Sym> = defs.collect();
    defs.sort();
    let rec = |h: u32| env.has_thm(&format!("{}_def", env.terms[h as usize].name));
    let names: Vec<String> = crate::rules::nonrec_defs_in_lhs(env, &r, rec)
      .into_iter()
      .filter_map(|h| defs.iter().find(|k| format!("c_{}", mangle(k)) == env.terms[h as usize].name).map(|k| k.to_string()))
      .filter(|n| !disabled.contains(n))
      .collect();
    if !names.is_empty() {
      let msg = format!("the rule's left side calls the non-recursive {} {}, which opens before the rule can match a call that rewriting produces (a call written in the goal still matches); disable {} once {} lemmas are proved", if names.len() == 1 { "def" } else { "defs" }, names.join(", "), names.join(", "), if names.len() == 1 { "its" } else { "their" });
      let w = vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W002"), Sexp::str(&msg), Sexp::sym(":defs"), Sexp::list(names.iter().map(|d| Sexp::sym(d)).collect())];
      self.st.reports.push(Sexp::list(w));
    }
    if debug() {
      eprintln!("[wf] {name}: rule{}", if r.perm { ", permutative (loop-stopper)" } else { "" });
    }
    self.st.global_rules.add(r);
  }

  /// The driver: simplify with every proven theorem as a rule; failing that,
  /// induct on the original goal by the best-scored candidate, with pushes on.
  /// The rules and defs are those enabled by the theory (`spec.disabled`,
  /// changed by an `:in-theory` hint on "Goal"): a disabled def stays closed.
  pub(crate) fn waterfall(&mut self, cx: &mut Ctx, plan: &mut Plan, goal: E, spec: &ThmSpec) -> R<P> {
    let budget = self.pr.st.wf.limit.unwrap_or(BUDGET);
    self.pr.st.budget = budget;
    self.pr.st.wf.pushed_steps = 0;
    self.pr.st.wf.do_not.clear();
    // (a theorem proved on demand inside this one records its own steps)
    let saved_rec = std::mem::replace(&mut self.pr.st.wf.rec, crate::steps::Rec::new(self.st.record_steps));
    // A conclusion `(NOT (NOT P))`: the statement with P is proved, and gives
    // this one by simplification. So the induction hypothesis is P's, an
    // equality to rewrite and fertilize with, not one under two negations.
    let r = match self.plain_statement(cx, goal)? {
      Some(plain) => match self.waterfall1(cx, plan, plain, spec) {
        Ok(p) => match self.from_plain(cx, plain, p, goal)? {
          Some(q) => Ok(q),
          None => self.waterfall1(cx, plan, goal, spec),
        },
        Err(e) => Err(e),
      },
      None => self.waterfall1(cx, plan, goal, spec),
    };
    self.pr.st.wf.steps = budget - self.pr.st.budget;
    if debug() {
      eprintln!("[wf] {} steps {} of {budget}, {}", plan.prop.name, self.pr.st.wf.steps, if r.is_ok() { "proved" } else { "failed" });
    }
    let rec = std::mem::replace(&mut self.pr.st.wf.rec, saved_rec);
    if rec.on && r.is_ok() {
      let body = plan.prop.src.as_list().and_then(|l| l.get(3)).cloned().unwrap_or_else(|| Sexp::sym("?"));
      let (vars, tparams, used) = (plan.vars.clone(), plan.tparams.clone(), plan.used.clone());
      let x = self.proof_record(rec, cx, &plan.prop.name, &vars, &tparams, &[body], &[], &used);
      self.st.steps.push((plan.prop.name.clone(), x));
    }
    self.pr.st.disabled.clear();
    self.pr.st.expand.clear();
    // a hint on a goal that never appeared
    for sh in std::mem::take(&mut self.pr.st.wf.subs) {
      if !sh.used {
        let n = &plan.prop.name;
        self.st.reports.push(Sexp::list(vec![Sexp::sym("warning"), Sexp::Sym(n.clone()), Sexp::sym(":code"), Sexp::sym("W004"), Sexp::str(&format!("the hints on \"{}\" were not used: the proof has no goal of that name", sh.name)), Sexp::sym(":goal-name"), Sexp::str(&sh.name)]));
      }
    }
    r
  }

  /// `goal`, an `(IMPLIES h .. c)` chain, with the double negations taken
  /// off its conclusion: None when it has none.
  fn plain_statement(&mut self, cx: &mut Ctx, goal: E) -> R<Option<E>> {
    let (imp, not_t) = (self.pr.tid("IMPLIES"), self.pr.tid("NOT"));
    let (mut hyps, mut g) = (vec![], goal);
    while let Node::App(t, xs) = cx.node(g).clone() {
      if t != imp || xs.len() != 2 {
        break;
      }
      hyps.push(xs[0]);
      g = xs[1];
    }
    let mut c = g;
    loop {
      match cx.node(c).clone() {
        Node::App(t, xs) if t == not_t => match cx.node(xs[0]).clone() {
          Node::App(t2, ys) if t2 == not_t => c = ys[0],
          _ => break,
        },
        _ => break,
      }
    }
    if c == g {
      return Ok(None);
    }
    for &h in hyps.iter().rev() {
      c = cx.app_n(&self.pr.lg.env, "IMPLIES", &[h, c])?;
    }
    Ok(Some(c))
  }

  /// `holds goal` from `p: holds plain` ([`Self::plain_statement`]): `goal`
  /// simplified with `plain` a fact. None when that does not prove it.
  fn from_plain(&mut self, cx: &mut Ctx, plain: E, p: P, goal: E) -> R<Option<P>> {
    let env = &self.pr.lg.env;
    let tru = cx.app_n(env, "tru", &[])?;
    let hp = pf::holds(env, cx, plain)?;
    let c0 = Context::of(env, cx, tru)?;
    let c1 = self.pr.assume(cx, &c0, hp)?;
    let on = std::mem::replace(&mut self.pr.st.wf.on, false);
    let r = self.pr.prove_leaf(cx, &c1, goal);
    self.pr.st.wf.on = on;
    let Ok(Ok(q)) = r else { return Ok(None) };
    let env = &self.pr.lg.env;
    let q = env.use_thm(cx, "exp", &[q], &[], None)?;
    let p = pf::a1i(env, cx, p, tru)?;
    let q = env.use_thm(cx, "mpd", &[p, q], &[], None)?;
    Ok(Some(env.use_thm(cx, "trud", &[q], &[], None)?))
  }

  fn waterfall1(&mut self, cx: &mut Ctx, plan: &mut Plan, goal: E, spec: &ThmSpec) -> R<P> {
    // the hints (M1.5, M1.6, M3.5): on "Goal" :induct, :use, :in-theory, :cases,
    // :do-not-induct, :do-not; on "Subgoal *i/k" (a case of the induction on
    // the original goal) :use, :cases, :in-theory, :do-not-induct, :do-not,
    // applied while that case is proved
    let mut induct: Option<Option<Sexp>> = None;
    let mut do_not_induct = false;
    let mut expand: Vec<E> = vec![];
    let mut cited = Hints::default();
    let mut disabled = spec.disabled.clone();
    let pname = plan.prop.name.clone();
    let thy = |s: &Self, x: &Sexp, d: &mut std::collections::BTreeSet<String>| -> R<()> {
      let prog = &s.prog;
      crate::hints::apply_theory(x, d, |n| prog.props.contains_key(n) || prog.defs.contains_key(n)).map_err(|m| Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {}: :in-theory: {m}", pname)).about(x)))
    };
    let bad_do_not = |x: &Sexp| Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {}: :do-not: {} is not a process (preprocess, simplify, eliminate-destructors, fertilize, generalize, eliminate-irrelevance, induct)", pname, show(x))).about(x));
    for g in spec.hints.iter().filter(|g| g.goal.eq_ignore_ascii_case("Goal")) {
      for h in &g.hints {
        match h {
          Hint::InTheory(x) => thy(self, x, &mut disabled)?,
          Hint::DoNotInduct => do_not_induct = true,
          Hint::DoNot(xs) => {
            for x in xs {
              match x.as_sym() {
                Some("induct") => do_not_induct = true,
                Some(p) if PROCESSES.contains(&p) => self.pr.st.wf.do_not.push(p.into()),
                _ => return Err(bad_do_not(x)),
              }
            }
          }
          Hint::Induct(a) => induct = Some(if a.is_sym("t") { None } else { Some(a.clone()) }),
          Hint::Use(us) => {
            for u in us {
              let x = self.use_instance(plan, u)?;
              self.hint(cx, plan, &x, &mut cited)?;
            }
          }
          Hint::Cases(ts) => {
            for t in ts {
              let (x, ty) = self.canon_term(cx, plan, t)?;
              let sp = self.split_terms(cx, plan, t, x, &ty)?;
              cited.splits.extend(sp);
            }
          }
          Hint::Expand(ts) => {
            for t in ts {
              expand.push(self.expand_term(cx, plan, t)?);
            }
          }
        }
      }
    }
    if self.pr.rec_on() {
      for g in spec.hints.iter().filter(|g| g.goal.eq_ignore_ascii_case("Goal")) {
        let hints = g.hints.iter().flat_map(|h| h.sexp()).collect();
        self.pr.st.wf.rec.evs.push(crate::steps::Ev::Hints { goal: g.goal.clone(), hints });
      }
    }
    // the induction on the original goal, chosen now when a hint on one of
    // its cases may name the case's variables (M3.5): `:induct`'s scheme, or
    // the best-scored candidate (of the original goal, so the same later)
    let has_subs = spec.hints.iter().any(|g| !g.goal.eq_ignore_ascii_case("Goal"));
    let mut early: Option<Vec<Cand>> = None;
    if let Some(arg) = &induct {
      let cand = match arg {
        None => match self.pr.induction_candidates(cx, goal, plan.hyps.len())?.into_iter().next() {
          Some(c) => c,
          None => return Err(Fail::Canon(CanonError::new(&*plan.prop.name, "E020", format!("defthm {}: :induct t: the goal suggests no induction", plan.prop.name)))),
        },
        Some(a) => {
          let (_, f, args, _) = self.induction(cx, plan, a)?;
          Cand { f, args, merged: vec![], subst: None, changed: vec![], fixed: vec![], flawed: false, score: 0, k: 0, pos: 0, shapes: 0 }
        }
      };
      early = Some(vec![cand]);
    } else if has_subs && !do_not_induct {
      early = Some(self.pr.induction_candidates(cx, goal, plan.hyps.len())?);
    }
    let case_vars = match early.as_ref().and_then(|c| c.first()) {
      Some(c) if has_subs => self.case_vars(cx, plan, c)?,
      _ => vec![],
    };
    // (the hints on the cases are elaborated with the case's variables in scope)
    let mut subs: Vec<SubHints> = vec![];
    let n_vars = plan.vars.len();
    plan.vars.extend(case_vars.iter().cloned());
    let r = self.subgoal_hints(cx, plan, spec, &disabled, &case_vars, &mut subs);
    plan.vars.truncate(n_vars);
    r?;
    // (a subgoal's theory as rules and disabled defs)
    for sh in &mut subs {
      if let Some(d) = &sh.theory {
        let env = &self.pr.lg.env;
        sh.rules = Some(self.st.global_rules.enabled_rules(d));
        sh.defs = Some(d.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect());
      }
    }
    self.pr.st.wf.subs = subs;
    let rules = self.st.global_rules.enabled_rules(&disabled);
    let env = &self.pr.lg.env;
    self.pr.st.disabled = disabled.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect();
    self.pr.set_global_rules(rules);
    self.pr.st.insts = cited.insts.clone();
    self.pr.st.law_insts = cited.law_insts.clone();
    self.pr.st.law_hyps = plan.law_hyps.clone();
    self.pr.st.splits = cited.splits.clone();
    self.pr.st.expand = expand;
    self.pr.st.ih_cites = vec![];
    self.pr.st.ih_vars = plan.vars.iter().map(|(_, v, _)| *v).collect();
    let dbg = debug();
    let name = plan.prop.name.clone();
    self.pr.st.wf.top = None;
    self.pr.st.wf.cand = None;
    self.pr.st.wf.failed.clear();
    // `:induct` on "Goal": that scheme, at once
    // (`:induct t`: the waterfall's own best candidate, as ACL2's heuristic choice; chosen above)
    if induct.is_some() {
      let cand = early.take().and_then(|c| c.into_iter().next()).expect("the :induct scheme is chosen above");
      let (f, args) = (cand.f, cand.args.clone());
      self.pr.rec_induct(cx, goal, &cand, std::slice::from_ref(&cand), true);
      self.pr.st.wf.on = true;
      let r = self.wf_attempt(cx, goal, Some(&cand));
      self.pr.st.wf.on = false;
      if dbg {
        for l in self.pr.st.wf.log.drain(..) {
          eprintln!("[wf] {name} {l}");
        }
      }
      self.pr.st.wf.log.clear();
      let ind = Some((f, args.clone()));
      return match r {
        Ok(Ok(p)) => {
          if dbg {
            eprintln!("[wf] {name} induct hint: {}", self.pr.lg.env.terms[f as usize].name);
          }
          used_thms(cx, p, &mut plan.used);
          Ok(p)
        }
        Ok(Err(stuck)) => {
          self.wf_record_stuck(cx, stuck)?;
          self.report_checkpoints(cx, plan, stuck, ind.as_ref());
          Err(Fail::Open("E021"))
        }
        Err(Fail::Kernel(e)) => {
          let rep = self.steps_checkpoint(cx, plan, &e.0);
          self.st.reports.push(rep);
          Err(Fail::Open("E021"))
        }
        Err(e) => Err(e),
      };
    }
    // Process::Simplify on the whole goal: hook off (a stuck goal is
    // abandoned, and the original goal inducted on), or with `:otf-flg t` on
    // (each stuck clause is pushed, and the theorem stands or falls by them)
    let otf = spec.otf_flg && !do_not_induct;
    self.pr.st.wf.rec.unfolded.clear();
    self.pr.st.wf.on = otf;
    let r = self.wf_attempt(cx, goal, None);
    self.pr.st.wf.on = false;
    if dbg {
      for l in self.pr.st.wf.log.drain(..) {
        eprintln!("[wf] {name} {l}");
      }
    }
    self.pr.st.wf.log.clear();
    let mut last = match r {
      Ok(Ok(p)) => {
        if dbg {
          eprintln!("[wf] {name} simplify");
        }
        if self.pr.rec_on() {
          let used = self.pr.rec_used(cx, p);
          let unfolded = self.pr.st.wf.rec.unfolded_since(0);
          self.pr.st.wf.rec.evs.push(crate::steps::Ev::Simp { goal: "Goal".into(), used, unfolded, left: None });
        }
        used_thms(cx, p, &mut plan.used);
        return Ok(p);
      }
      Ok(Err(s)) => {
        // the checkpoint at the top level: Goal, or Goal' when simplification changed it
        let c = self.stuck_context(cx, s)?;
        // (the statement under its type hypotheses: unchanged if that is s)
        let imp = self.pr.lg.env.term_id("IMPLIES");
        let mut body = goal;
        for _ in 0..plan.hyps.len() {
          if let Node::App(t, xs) = cx.node(body) {
            if *t == imp && xs.len() == 2 {
              body = xs[1];
            }
          }
        }
        let cp = self.pr.checkpoint(cx, &c, s, if s == goal || s == body { "Goal".into() } else { "Goal'".into() });
        if self.pr.rec_on() {
          self.pr.st.wf.rec.evs.push(crate::steps::Ev::Simp { goal: "Goal".into(), used: vec![], unfolded: vec![], left: Some((cp.name.clone(), (cp.hyps.clone(), cp.goal.clone()))) });
        }
        self.pr.st.wf.top = Some(cp);
        Some(s)
      }
      Err(Fail::Kernel(_)) => None,
      Err(e) => return Err(e),
    };
    // `:do-not-induct t`, or `:otf-flg t` (its pushes were the inductions): no induction on the original
    if do_not_induct || otf {
      if dbg {
        eprintln!("[wf] {name} FAILED: {}", if otf { "a pushed clause was not proved (:otf-flg t)" } else { "simplification is stuck, and induction is forbidden (:do-not-induct t)" });
      }
      match last {
        Some(stuck) => self.report_checkpoints(cx, plan, stuck, None),
        None => {
          let rep = self.steps_checkpoint(cx, plan, "too many steps");
          self.st.reports.push(rep);
        }
      }
      return Err(Fail::Open("E021"));
    }
    // Process::Induct on the original goal, hook (Process::Push) on
    let cands = match early.take() {
      Some(c) => c,
      None => self.pr.induction_candidates(cx, goal, plan.hyps.len())?,
    };
    if dbg {
      let shown: Vec<String> = cands.iter().map(|c| c.show(self.pr.lg, cx)).collect();
      eprintln!("[wf] {name} cands: {}", shown.join("; "));
    }
    let mut ind = None;
    // (committed: the best-scored candidate only; others are the advisor's, M6)
    for (i, cand) in cands.iter().enumerate().take(1) {
      ind = Some((cand.f, cand.args.clone()));
      self.pr.rec_induct(cx, goal, cand, &cands, false);
      self.pr.st.wf.on = true;
      let r = self.wf_attempt(cx, goal, Some(cand));
      self.pr.st.wf.on = false;
      if dbg {
        for l in self.pr.st.wf.log.drain(..) {
          eprintln!("[wf] {name} {l}");
        }
      }
      self.pr.st.wf.log.clear();
      match r {
        Ok(Ok(p)) => {
          if dbg {
            eprintln!("[wf] {name} induct cand {} of {}: {}", i, cands.len(), self.pr.lg.env.terms[cand.f as usize].name);
          }
          used_thms(cx, p, &mut plan.used);
          return Ok(p);
        }
        Ok(Err(s)) => {
          self.wf_record_stuck(cx, s)?;
          last = Some(s)
        }
        Err(Fail::Kernel(e)) => {
          if dbg {
            eprintln!("[wf] {name} cand {}: {}", i, e.0);
          }
        }
        Err(e) => return Err(e),
      }
    }
    if dbg {
      eprintln!("[wf] {name} FAILED with {} cands", cands.len());
      for cp in self.pr.st.wf.top.iter().chain(&self.pr.st.wf.failed) {
        let hs: Vec<String> = cp.hyps.iter().map(|h| h.to_string()).collect();
        eprintln!("[wf] {name} checkpoint {} (depth {}): {} => {}", cp.name, cp.depth, hs.join(" "), cp.goal);
      }
    }
    match last {
      Some(stuck) => self.report_checkpoints(cx, plan, stuck, ind.as_ref()),
      None => {
        let rep = self.steps_checkpoint(cx, plan, "too many steps");
        self.st.reports.push(rep);
      }
    }
    Err(Fail::Open("E021"))
  }

  /// A `(mutual (defthm a ..) (defthm b ..) ..)` group (ADR 0004), proved
  /// together by the induction that follows a mutual group of defs (ACL2's
  /// `defthm-flag` / `defret-mutual`): each theorem is about a call of one of
  /// the group's defs, with a variable where that def recurses (`:induct
  /// (f x ..)` on its "Goal" picks the call; else a call of the group whose
  /// every theorem has one, the conclusion's first). Each theorem's cases are
  /// those of its def, with induction hypotheses at the calls of every def of
  /// the group that a theorem is about. Its "Goal" hints (`:in-theory`,
  /// `:expand`, `:use`, `:cases`, `:do-not`, `:do-not-induct`) are in force
  /// while its cases are proved. Each theorem is then a rule of its own; none
  /// is a rule for the others. The uses, of every theorem.
  pub(crate) fn prove_group(&mut self, names: &[Sym]) -> R<Vec<Sym>> {
    for n in names {
      if let Some(e) = self.prog.thm_errors.get(n) {
        return Err(Fail::Canon(e.clone()));
      }
    }
    let props: Vec<crate::elab::Prop> = names.iter().map(|n| self.prog.props[n].clone()).collect();
    let specs: Vec<ThmSpec> = names.iter().map(|n| self.prog.thms.get(n).cloned().unwrap_or_default()).collect();
    let first = names[0].clone();
    let gerr = |code: &'static str, m: String| Fail::Canon(CanonError::new(&*first, code, m));
    for p in &props {
      if p.params.iter().any(|q| q.ty.is_template()) {
        return Err(gerr("E020", format!("mutual {}: a theorem of a mutual group cannot take function or interface parameters ({})", first, p.name)));
      }
      let mut calls = vec![];
      crate::elab::walk(&p.body, &mut |x| {
        if let crate::elab::ExprK::Call { name, .. } = &x.k {
          calls.push(name.clone());
        }
      });
      for c in calls {
        self.admit(&c)?;
      }
    }
    // the variables: every theorem's, by name
    let obj = self.pr.lg.obj();
    let mut vinfo: Vec<VarInfo> = vec![];
    let mut tys: Vec<(Sym, Ty)> = vec![];
    for p in &props {
      for q in &p.params {
        let n = format!("v_{}", mangle(&q.name));
        if !vinfo.iter().any(|v| v.name == n) {
          vinfo.push(VarInfo { name: n, sort: obj, bound: false });
          tys.push((q.name.clone(), q.ty.clone()));
        }
      }
    }
    let lams = crate::logic::Logic::lam_var_infos(props.iter().map(|p| crate::elab::lam_depth(&p.body)).max().unwrap_or(0), obj);
    let nl = lams.len();
    vinfo.extend(lams);
    let mut cx = Ctx::new(&self.pr.lg.env, vinfo);
    let saved_lam = self.pr.lg.set_lam(&cx, nl);
    let r = self.prove_group1(names, &props, &specs, &mut cx, &tys);
    self.pr.lg.restore_lam(saved_lam);
    r
  }

  fn prove_group1(&mut self, names: &[Sym], props: &[crate::elab::Prop], specs: &[ThmSpec], cx: &mut Ctx, tys: &[(Sym, Ty)]) -> R<Vec<Sym>> {
    let first = names[0].clone();
    let gerr = |code: &'static str, m: String| Fail::Canon(CanonError::new(&*first, code, m));
    let all: Vec<(Sym, E, Ty)> = tys.iter().enumerate().map(|(i, (n, t))| (n.clone(), cx.var(i), t.clone())).collect();
    let sc: Vec<(Sym, E)> = all.iter().map(|(n, v, _)| (n.clone(), *v)).collect();
    // each theorem's plan and goal
    let mut plans = vec![];
    let mut goals = vec![];
    for p in props {
      let vars: Vec<(Sym, E, Ty)> = p.params.iter().map(|q| all.iter().find(|(n, _, _)| *n == q.name).cloned().unwrap()).collect();
      let mut hyps = vec![];
      for (_, v, t) in &vars {
        if let Some(h) = self.pr.lg.type_hyp(cx, t, *v)? {
          hyps.push(h);
        }
      }
      self.pr.refresh_defs();
      let body = self.pr.lg.term(cx, &p.body, &sc, &[])?;
      self.pr.refresh_defs();
      let mut goal = body;
      for &h in hyps.iter().rev() {
        goal = cx.app_n(&self.pr.lg.env, "IMPLIES", &[h, goal])?;
      }
      goals.push(goal);
      plans.push(Plan { prop: p.clone(), vars, hyps, uses: vec![], tparams: vec![], tsc: vec![], laws: vec![], law_hyps: vec![], used: HashSet::new() });
    }
    // each theorem's call: `:induct`, else a call of the group every theorem has one of
    let mut calls: Vec<Option<(u32, Vec<E>)>> = vec![None; props.len()];
    for (i, sp) in specs.iter().enumerate() {
      for h in sp.for_goal("Goal") {
        if let Hint::Induct(a) = h {
          let (_, f, args, _) = self.induction(cx, &plans[i], a)?;
          if !self.pr.lg.st.groups.contains_key(&f) {
            return Err(gerr("E020", format!("mutual {}: :induct {} in {}: not a call of a def of a mutual group", first, show(a), names[i])));
          }
          calls[i] = Some((f, args));
        }
      }
    }
    let imp = self.pr.lg.env.term_id("IMPLIES");
    let found = |s: &Self, cx: &Ctx, g: E| -> Vec<(u32, Vec<E>, bool)> {
      // (the calls in the conclusion first)
      let mut concl = g;
      while let Node::App(t, xs) = cx.node(concl) {
        if *t != imp {
          break;
        }
        concl = xs[1];
      }
      let mut out: Vec<(u32, Vec<E>, bool)> = vec![];
      fn go(s: &Session, cx: &Ctx, e: E, inc: bool, out: &mut Vec<(u32, Vec<E>, bool)>) {
        if let Node::App(f, xs) = cx.node(e) {
          if let (true, Some(&k)) = (s.pr.lg.st.groups.contains_key(f), s.pr.lg.st.measured.get(f)) {
            if matches!(cx.node(xs[k]), Node::Var(_)) && !out.iter().any(|(g, a, _)| g == f && **a == **xs) {
              out.push((*f, xs.to_vec(), inc));
            }
          }
          xs.iter().for_each(|&a| go(s, cx, a, inc, out));
        }
      }
      go(s, cx, concl, true, &mut out);
      go(s, cx, g, false, &mut out);
      out
    };
    let cands: Vec<Vec<(u32, Vec<E>, bool)>> = goals.iter().map(|&g| found(self, cx, g)).collect();
    // the group: that of the :induct calls, else one every theorem calls (most in conclusions)
    let group: Vec<u32> = match calls.iter().flatten().next() {
      Some((f, _)) => self.pr.lg.st.groups[f].clone(),
      None => {
        let mut best: Option<(usize, Vec<u32>)> = None;
        for c in cands.iter().flatten() {
          let g = self.pr.lg.st.groups[&c.0].clone();
          if !cands.iter().all(|cs| cs.iter().any(|(f, _, _)| g.contains(f))) {
            continue;
          }
          let score = cands.iter().filter(|cs| cs.iter().any(|(f, _, inc)| *inc && g.contains(f))).count();
          if best.as_ref().is_none_or(|(s, _)| score > *s) {
            best = Some((score, g));
          }
        }
        // (a group admitted by its members' :measures has no group induction yet)
        let measured_group = |s: &Self, cx: &Ctx, g: E| -> bool {
          fn go(s: &Session, cx: &Ctx, e: E) -> bool {
            matches!(cx.node(e), Node::App(f, xs) if (s.pr.lg.st.groups.contains_key(f) && !s.pr.lg.st.measured.contains_key(f)) || xs.iter().any(|&a| go(s, cx, a)))
          }
          go(s, cx, g)
        };
        if best.is_none() && goals.iter().any(|&g| measured_group(self, cx, g)) {
          return Err(gerr("E016", format!("mutual {}: an induction following a mutual group admitted by its members' :measures is not implemented yet", first)));
        }
        match best {
          Some((_, g)) => g,
          None => return Err(gerr("E020", format!("mutual {}: no mutual group of defs has a call in every theorem with a variable where the def recurses; give each theorem's call with :induct (f x ..) on \"Goal\"", first))),
        }
      }
    };
    for (i, c) in calls.iter_mut().enumerate() {
      if let Some((f, _)) = c {
        if !group.contains(f) {
          return Err(gerr("E020", format!("mutual {}: the :induct calls are of defs of different mutual groups", first)));
        }
        continue;
      }
      let Some((f, a, _)) = cands[i].iter().find(|(f, _, _)| group.contains(f)) else {
        return Err(gerr("E020", format!("mutual {}: {} has no call of the group with a variable where the def recurses; give it with :induct (f x ..) on \"Goal\"", first, names[i])));
      };
      *c = Some((*f, a.clone()));
    }
    // each theorem's hints on "Goal", in force while its cases are proved,
    // and on its cases "Subgoal *1/k" (numbered as the group's one induction)
    let mut states = vec![];
    let mut do_not: Vec<String> = vec![];
    let mut all_subs: Vec<SubHints> = vec![];
    for (i, sp) in specs.iter().enumerate() {
      let pname = names[i].clone();
      let mut disabled = sp.disabled.clone();
      let mut cited = Hints::default();
      let mut ms = MemberState { on: true, ..Default::default() };
      for h in sp.for_goal("Goal") {
        match h {
          Hint::InTheory(x) => {
            let prog = &self.prog;
            crate::hints::apply_theory(x, &mut disabled, |n| prog.props.contains_key(n) || prog.defs.contains_key(n)).map_err(|m| Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {pname}: :in-theory: {m}"))))?;
          }
          Hint::DoNotInduct => ms.on = false,
          Hint::DoNot(xs) => {
            for x in xs {
              match x.as_sym() {
                Some("induct") => ms.on = false,
                Some(p) if PROCESSES.contains(&p) => do_not.push(p.into()),
                _ => return Err(Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {pname}: :do-not: {} is not a process", show(x))))),
              }
            }
          }
          Hint::Induct(_) => {}
          Hint::Use(us) => {
            for u in us {
              let x = self.use_instance(&plans[i], u)?;
              self.hint(cx, &mut plans[i], &x, &mut cited)?;
            }
          }
          Hint::Cases(ts) => {
            for t in ts {
              let (x, ty) = self.canon_term(cx, &plans[i], t)?;
              let sp = self.split_terms(cx, &plans[i], t, x, &ty)?;
              cited.splits.extend(sp);
            }
          }
          Hint::Expand(ts) => {
            for t in ts {
              ms.expand.push(self.expand_term(cx, &plans[i], t)?);
            }
          }
        }
      }
      if sp.hints.iter().any(|g| !g.goal.eq_ignore_ascii_case("Goal")) {
        let (f, args) = calls[i].clone().unwrap();
        let cand = self.pr.cand(cx, f, args, 0)?;
        let case_vars = self.case_vars(cx, &plans[i], &cand)?;
        let mut subs: Vec<SubHints> = vec![];
        let n_vars = plans[i].vars.len();
        plans[i].vars.extend(case_vars.iter().cloned());
        let r = self.subgoal_hints(cx, &mut plans[i], sp, &disabled, &case_vars, &mut subs);
        plans[i].vars.truncate(n_vars);
        r?;
        for mut sh in subs {
          if let Some(d) = &sh.theory {
            let env = &self.pr.lg.env;
            sh.rules = Some(self.st.global_rules.enabled_rules(d));
            sh.defs = Some(d.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect());
          }
          sh.member = Some(i);
          all_subs.push(sh);
        }
      }
      let env = &self.pr.lg.env;
      ms.rules = self.st.global_rules.enabled_rules(&disabled);
      ms.defs = disabled.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect();
      ms.insts = cited.insts;
      ms.law_insts = cited.law_insts;
      ms.splits = cited.splits;
      states.push(ms);
    }
    // the group's induction, with the theorems' one budget
    let budget = self.pr.st.wf.limit.unwrap_or(BUDGET) * names.len();
    self.pr.st.budget = budget;
    self.pr.st.wf.pushed_steps = 0;
    self.pr.st.wf.do_not = do_not;
    self.pr.st.wf.subs = all_subs;
    self.pr.st.wf.top = None;
    self.pr.st.wf.cand = None;
    self.pr.st.wf.failed.clear();
    self.pr.st.wf.group_failed = None;
    self.pr.st.law_hyps = vec![];
    self.pr.st.ih_cites = vec![];
    self.pr.st.ih_vars = vec![];
    self.pr.st.stuck_at = None;
    self.pr.st.recent_rules.clear();
    self.pr.st.recent_rewrites.clear();
    self.pr.st.open_counts.clear();
    self.pr.st.split_count = 0;
    self.pr.st.near.clear();
    self.pr.st.wf.dead = false;
    self.pr.st.wf.frames.clear();
    self.pr.st.wf.out_at = None;
    self.pr.st.wf.top_pushed = 0;
    self.pr.st.wf.case = "Goal".into();
    self.pr.st.wf.next_label = Some("*1".to_string());
    self.pr.st.wf.log.push("*1 (the initial Goal) is pushed for proof by induction".into());
    let members: Vec<(E, u32, Vec<E>)> = goals.iter().zip(&calls).map(|(&g, c)| (g, c.as_ref().unwrap().0, c.as_ref().unwrap().1.clone())).collect();
    let t0 = crate::clock::Instant::now();
    let saved_rec = std::mem::replace(&mut self.pr.st.wf.rec, crate::steps::Rec::new(self.st.record_steps));
    if self.pr.rec_on() {
      for (i, sp) in specs.iter().enumerate() {
        for g in sp.hints.iter().filter(|g| g.goal.eq_ignore_ascii_case("Goal")) {
          let mut hints = vec![Sexp::sym(":of"), Sexp::Sym(names[i].clone())];
          hints.extend(g.hints.iter().flat_map(|h| h.sexp()));
          self.pr.st.wf.rec.evs.push(crate::steps::Ev::Hints { goal: g.goal.clone(), hints });
        }
      }
    }
    let r = self.pr.induct_group(cx, &members, &states);
    let rec = std::mem::replace(&mut self.pr.st.wf.rec, saved_rec);
    if debug() {
      eprintln!("[wf] {first} group induction {:?}, {} steps", t0.elapsed(), budget.saturating_sub(self.pr.st.budget));
    }
    self.pr.st.wf.on = false;
    self.pr.st.wf.steps = budget.saturating_sub(self.pr.st.budget);
    let dbg = debug();
    if dbg {
      for l in self.pr.st.wf.log.drain(..) {
        eprintln!("[wf] {first} {l}");
      }
    }
    self.pr.st.wf.log.clear();
    self.pr.st.disabled.clear();
    self.pr.st.expand.clear();
    // a hint on a case that never appeared (or is another theorem's)
    for sh in std::mem::take(&mut self.pr.st.wf.subs) {
      if !sh.used {
        let n = &names[sh.member.unwrap_or(0)];
        self.st.reports.push(Sexp::list(vec![Sexp::sym("warning"), Sexp::Sym(n.clone()), Sexp::sym(":code"), Sexp::sym("W004"), Sexp::str(&format!("the hints on \"{}\" were not used: the group's induction has no case of that name for {n}", sh.name)), Sexp::sym(":goal-name"), Sexp::str(&sh.name)]));
      }
    }
    let at = self.pr.st.wf.group_failed.unwrap_or(0);
    let ind = Some((members[at].1, members[at].2.clone()));
    let pfs = match r {
      Ok(Ok(pfs)) => pfs,
      Ok(Err(stuck)) => {
        self.wf_record_stuck(cx, stuck)?;
        self.report_checkpoints(cx, &plans[at], stuck, ind.as_ref());
        return Err(Fail::Open("E021"));
      }
      Err(e) => {
        let rep = self.steps_checkpoint(cx, &plans[at], &e.0);
        self.st.reports.push(rep);
        return Err(Fail::Open("E021"));
      }
    };
    // each theorem over its own variables, then its rule
    let mut used = HashSet::new();
    for &p in &pfs {
      used_thms(cx, p, &mut used);
    }
    let named: Vec<(String, Vec<VarInfo>)> = names.iter().zip(&plans).map(|(n, pl)| (format!("t_{}", mangle(n)), pl.vars.iter().map(|(v, _, _)| VarInfo { name: format!("v_{}", mangle(v)), sort: self.pr.lg.obj(), bound: false }).collect())).collect();
    let t0 = crate::clock::Instant::now();
    let ids = self.pr.split_theorems(&format!("t_{}_mutual", mangle(&first)), cx, &pfs, &named)?;
    if debug() {
      eprintln!("[wf] {first} theorems {:?}", t0.elapsed());
    }
    for (i, &id) in ids.iter().enumerate() {
      self.st.thm_of.insert(names[i].clone(), id);
      if specs[i].rule_classes.contains(&crate::hints::RuleClass::Linear) {
        if let Ok(r) = crate::rules::linear_rule_of(&self.pr.lg.env, id, &names[i]) {
          self.st.global_rules.add(r);
        }
      }
      if specs[i].rule_classes.contains(&crate::hints::RuleClass::Rewrite) {
        self.add_rule(id, &names[i]);
      }
    }
    let mut uses: Vec<Sym> = vec![];
    for r in self.st.global_rules.enabled_rules(&Default::default()).iter().rev() {
      if used.contains(&r.thm) && !names.iter().any(|n| **n == *r.name) && !uses.iter().any(|u| **u == *r.name) {
        uses.push(r.name.as_str().into());
      }
    }
    // (one record for the group, under each theorem's name)
    if rec.on {
      let goals: Vec<Sexp> = props.iter().map(|p| p.src.as_list().and_then(|l| l.get(3)).cloned().unwrap_or_else(|| Sexp::sym("?"))).collect();
      let x = self.proof_record(rec, cx, &first, &all, &[], &goals, names, &used);
      for n in names {
        let mut l = x.as_list().unwrap().to_vec();
        l[1] = Sexp::Sym(n.clone());
        self.st.steps.push((n.clone(), Sexp::list(l)));
      }
    }
    Ok(uses)
  }

  /// The report of a failed theorem: its key checkpoints (M4.2); the stuck
  /// goal `s` when none was recorded.
  fn report_checkpoints(&mut self, cx: &mut Ctx, plan: &Plan, s: E, ind: Option<&(u32, Vec<E>)>) {
    // (the names of its suggested lemmas are new for each theorem)
    self.prog.suggested.clear();
    let iv = match ind {
      Some(i) => self.induction_parts(cx, plan, i),
      None => Default::default(),
    };
    let cps = self.checkpoints(cx, plan, ind, &iv);
    if cps.is_empty() {
      let r = self.stuck(cx, plan, s, ind, ind.is_some(), &iv);
      self.st.reports.push(r);
    }
    self.st.reports.extend(cps);
  }

  /// What the induction `(f args)` on the original goal takes apart: the
  /// theorem's variables that the recursion of `f` changes, that its scheme
  /// changes (a merged one changes more) or that `f` measures; and the names
  /// a hint on one of its cases may use ([`Self::case_vars`] of the scheme
  /// last attempted, as the hints were read with, when it is this call's).
  fn induction_parts(&mut self, cx: &mut Ctx, plan: &Plan, (f, args): &(u32, Vec<E>)) -> crate::report::Induction {
    let ch = self.pr.changing(*f).unwrap_or_default();
    let nf = self.pr.lg.st.nfun.get(f).copied().unwrap_or(0);
    let mut changed: Vec<E> = vec![];
    for (j, &a) in args.iter().enumerate() {
      if j >= nf && ch.get(j).copied().unwrap_or(false) && matches!(cx.node(a), Node::Var(_)) && !changed.contains(&a) {
        changed.push(a);
      }
    }
    let cand = match self.pr.st.wf.cand.clone().filter(|c| c.f == *f && c.args == *args) {
      Some(c) => c,
      None => Cand { f: *f, args: args.clone(), merged: vec![], subst: None, changed: changed.clone(), fixed: vec![], flawed: false, score: 0, k: 0, pos: 0, shapes: 0 },
    };
    let mut takes: Vec<E> = changed;
    takes.extend(cand.changed.iter().copied());
    if let Some(&k) = self.pr.lg.st.measured.get(&cand.f) {
      takes.extend(cand.args.get(k).copied());
    }
    let split = plan.vars.iter().filter(|(_, v, _)| takes.contains(v)).map(|(n, _, _)| n.clone()).collect();
    let case_vars = self.case_vars(cx, plan, &cand).map(|vs| vs.into_iter().map(|(n, _, _)| n).collect()).unwrap_or_default();
    crate::report::Induction { split, case_vars }
  }

  /// The context the simplifier was stuck in at `s` (its `G` holds the
  /// clause's hypotheses), or the empty one.
  fn stuck_context(&mut self, cx: &mut Ctx, s: E) -> R<Context> {
    if let Some((_, _, c)) = self.pr.st.stuck_at.as_ref().filter(|(id, g, _)| *id == cx.id && *g == s) {
      return Ok(c.clone());
    }
    let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
    Ok(Context::of(&self.pr.lg.env, cx, tru)?)
  }

  /// An induction stuck at `s` with no clause recorded as failed (it failed
  /// where no push was tried): `s` is the checkpoint, in the case last begun.
  fn wf_record_stuck(&mut self, cx: &mut Ctx, s: E) -> R<()> {
    if self.pr.st.wf.failed.is_empty() {
      let c = self.stuck_context(cx, s)?;
      let cp = self.pr.checkpoint(cx, &c, s, format!("{}'", self.pr.st.wf.case));
      self.pr.st.wf.failed.push(cp);
    }
    Ok(())
  }

  /// The hints on the cases `"Subgoal *1/k"` (M3.5), prepared at Goal:
  /// their terms are over the theorem's variables and the case's
  /// (`case_vars`, in `plan.vars` while they are elaborated), and
  /// `Prover::here` takes them into the case.
  fn subgoal_hints(&mut self, cx: &mut Ctx, plan: &mut Plan, spec: &ThmSpec, disabled: &std::collections::BTreeSet<String>, case_vars: &[(Sym, E, Ty)], subs: &mut Vec<SubHints>) -> R<()> {
    let pname = plan.prop.name.clone();
    let thy = |s: &Self, x: &Sexp, d: &mut std::collections::BTreeSet<String>| -> R<()> {
      let prog = &s.prog;
      crate::hints::apply_theory(x, d, |n| prog.props.contains_key(n) || prog.defs.contains_key(n)).map_err(|m| Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {}: :in-theory: {m}", pname)).about(x)))
    };
    let unimpl = |h: &Hint, g: &str| Fail::Canon(CanonError::new(&*pname, "E016", format!("defthm {}: the hint {} on \"{}\" is not implemented yet", pname, h.key(), g)));
    let bad_do_not = |x: &Sexp| Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {}: :do-not: {} is not a process (preprocess, simplify, eliminate-destructors, fertilize, generalize, eliminate-irrelevance, induct)", pname, show(x))));
    // (a name neither the theorem's variable nor the case's: E020, naming both)
    let n_own = plan.vars.len() - case_vars.len();
    let own: Vec<String> = plan.vars[..n_own].iter().map(|(n, _, _)| n.to_string()).collect();
    let theirs: Vec<String> = case_vars.iter().map(|(n, _, _)| n.to_string()).collect();
    let unknown = |e: Fail, g: &str| match e {
      Fail::Canon(c) if c.code == "E002" && c.message.starts_with("unknown name ") => {
        let n = &c.message["unknown name ".len()..];
        let case = if theirs.is_empty() { "the induction takes no value apart".to_string() } else { format!("the case's, as its checkpoint's :where names them: {}", theirs.join(" ")) };
        Fail::Canon(CanonError::new(&*pname, "E020", format!("defthm {}: the hints on \"{g}\": {n} is neither a variable of the theorem nor of the case (the theorem's: {}; {case})", pname, own.join(" "))))
      }
      e => e,
    };
    for g in spec.hints.iter().filter(|g| !g.goal.eq_ignore_ascii_case("Goal")) {
      // "Subgoal *1/2": a case of the induction on the original goal
      let case = g.goal.strip_prefix("Subgoal *1/").or_else(|| g.goal.strip_prefix("subgoal *1/")).filter(|k| k.parse::<usize>().is_ok());
      if case.is_none() {
        return Err(Fail::Canon(CanonError::new(&*pname, "E016", format!("defthm {}: hints on \"{}\" are not implemented yet (only \"Goal\" and the induction cases \"Subgoal *1/k\")", pname, g.goal))));
      }
      let mut sh = SubHints { name: g.goal.clone(), src: g.hints.iter().flat_map(|h| h.sexp()).collect(), ..Default::default() };
      let mut hs = Hints::default();
      for h in &g.hints {
        match h {
          Hint::InTheory(x) => {
            let mut d = disabled.clone();
            thy(self, x, &mut d)?;
            sh.theory = Some(d);
          }
          Hint::DoNotInduct => sh.do_not_induct = true,
          Hint::DoNot(xs) => {
            for x in xs {
              match x.as_sym() {
                Some("induct") => sh.do_not_induct = true,
                Some(p) if PROCESSES.contains(&p) => {}
                _ => return Err(bad_do_not(x)),
              }
            }
          }
          Hint::Use(us) => {
            for u in us {
              let x = self.use_instance(plan, u)?;
              self.hint(cx, plan, &x, &mut hs).map_err(|e| unknown(e, &g.goal))?;
            }
          }
          Hint::Cases(ts) => {
            for t in ts {
              let (x, ty) = self.canon_term(cx, plan, t).map_err(|e| unknown(e, &g.goal))?;
              let sp = self.split_terms(cx, plan, t, x, &ty)?;
              hs.splits.extend(sp);
            }
          }
          Hint::Expand(ts) => {
            for t in ts {
              sh.expand.push(self.expand_term(cx, plan, t).map_err(|e| unknown(e, &g.goal))?);
            }
          }
          _ => return Err(unimpl(h, &g.goal)),
        }
      }
      sh.insts = hs.insts;
      sh.law_insts = hs.law_insts;
      sh.splits = hs.splits;
      subs.push(sh);
    }
    Ok(())
  }

  /// The variables of the cases of the induction `cand` on the original
  /// goal, as the cases' checkpoints name them in `:where` (`proof.rs`
  /// `case_report`, `report::shape_names`), each the term over the theorem's
  /// variables it stands for: for `xs := (cons h t)`, `h` is `(CAR xs)` and
  /// `t` is `(CDR xs)`. The parts of each variable the induction changes (or
  /// that its call takes) of a datatype, one constructor deep: named by the
  /// followed def's first pattern for the variable it matches on, else by the
  /// constructor's field names, a name the theorem has taken getting a number
  /// (`t2`), as in the checkpoint.
  fn case_vars(&mut self, cx: &mut Ctx, plan: &Plan, cand: &Cand) -> R<Vec<(Sym, E, Ty)>> {
    use crate::elab::{ExprK, Pat};
    let prog = self.prog.clone();
    let mut used: std::collections::HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
    let mut out: Vec<(Sym, E, Ty)> = vec![];
    let var_of = |e: E| plan.vars.iter().find(|(_, v, _)| *v == e).cloned();
    // the followed def's first pattern with fields, for the argument it matches on
    if let Some((dn, _)) = self.pr.lg.st.defs.iter().find(|(_, d)| d.term == cand.f) {
      let d = &prog.defs[dn];
      let nf = self.pr.lg.st.nfun.get(&cand.f).copied().unwrap_or(0);
      let pos = crate::report::scrut_param(&prog, dn).and_then(|sv| d.params.iter().filter(|p| !p.ty.is_template()).position(|p| p.name == sv));
      let cl = d.body.as_ref().and_then(|b| match &b.k {
        ExprK::Match { clauses, .. } => clauses.iter().find(|c| matches!(&c.pat, Pat::Ctor(_, a, _) if !a.is_empty())),
        _ => None,
      });
      if let (Some(pos), Some(cl)) = (pos, cl) {
        if let Some((_, v, ty)) = cand.args.get(nf + pos).and_then(|&a| var_of(a)) {
          // (a pattern name the theorem uses for a variable of its own is not taken, H14)
          #[allow(clippy::too_many_arguments)]
          fn go(s: &mut Session, cx: &mut Ctx, prog: &crate::elab::Program, p: &Pat, path: E, ty: &Ty, used: &mut std::collections::HashSet<Sym>, own: &std::collections::HashSet<Sym>, out: &mut Vec<(Sym, E, Ty)>) -> R<()> {
            match p {
              Pat::Var(n, _) if !own.contains(n) && !out.iter().any(|(m, e, _)| m == n || *e == path) => {
                used.insert(n.clone());
                out.push((n.clone(), path, ty.clone()));
              }
              Pat::Ctor(c, ps, _) => {
                let fts = crate::report::field_types(prog, c, ty);
                for (k, q) in ps.iter().enumerate() {
                  let f = s.pr.lg.field(cx, c, k, path)?;
                  go(s, cx, prog, q, f, &fts[k], used, own, out)?;
                }
              }
              _ => {}
            }
            Ok(())
          }
          let own = used.clone();
          go(self, cx, &prog, &cl.pat, v, &ty, &mut used, &own, &mut out)?;
        }
      }
    }
    // the fields of each value the induction takes apart, by their own names
    // (a field of a record type, one constructor of another type, as its
    // parts, as the checkpoint's nested pattern `(cons (entry k val) rest)`)
    #[allow(clippy::too_many_arguments)]
    fn parts(s: &mut Session, cx: &mut Ctx, prog: &crate::elab::Program, v: E, ty: &Ty, depth: usize, used: &mut std::collections::HashSet<Sym>, out: &mut Vec<(Sym, E, Ty)>) -> R<()> {
      let Ty::Con(tn, _) = ty else { return Ok(()) };
      let Some(td) = prog.types.get(tn).filter(|d| !d.opaque) else { return Ok(()) };
      let record = |t: &Ty| match t {
        Ty::Con(n, _) if n != tn => prog.types.get(n).is_some_and(|d| !d.opaque && d.ctors.iter().filter(|c| !prog.ctors[*c].fields.is_empty()).count() == 1),
        _ => false,
      };
      for c in td.ctors.iter().filter(|c| !prog.ctors[*c].fields.is_empty()) {
        let fts = crate::report::field_types(prog, c, ty);
        for (k, fd) in prog.ctors[c].fields.iter().enumerate() {
          let path = s.pr.lg.field(cx, c, k, v)?;
          if out.iter().any(|(_, e, _)| *e == path) {
            continue;
          }
          if depth < 4 && record(&fts[k]) {
            parts(s, cx, prog, path, &fts[k], depth + 1, used, out)?;
            continue;
          }
          let mut n: Sym = fd.name.clone();
          let mut i = 1;
          while used.contains(&n) {
            i += 1;
            n = format!("{}{i}", fd.name).into();
          }
          used.insert(n.clone());
          out.push((n, path, fts[k].clone()));
        }
      }
      Ok(())
    }
    let mut takes: Vec<E> = cand.changed.clone();
    if let Some(&k) = self.pr.lg.st.measured.get(&cand.f) {
      takes.extend(cand.args.get(k).copied());
    }
    for (_, v, ty) in plan.vars.iter().filter(|(_, v, _)| takes.contains(v)) {
      parts(self, cx, &prog, *v, ty, 0, &mut used, &mut out)?;
    }
    Ok(out)
  }

  /// A `:use` item as a citation `(thm arg ..)`: `thm` alone or
  /// `(:instance thm (v term) ..)`; a variable not bound is the variable of
  /// the same name in this theorem.
  fn use_instance(&self, plan: &Plan, u: &Sexp) -> R<Sexp> {
    let bad = |m: String| Fail::Canon(CanonError::new(&*plan.prop.name, "E020", format!("defthm {}: :use {}: {m}", plan.prop.name, show(u))).about(u));
    let (thm, binds): (&str, &[Sexp]) = match (u.as_sym(), u.as_list()) {
      (Some(n), _) => (n, &[]),
      (_, Some(l)) if l.first().is_some_and(|h| h.is_sym(":instance")) => match l.get(1).and_then(Sexp::as_sym) {
        Some(n) => (n, &l[2..]),
        None => return Err(bad("expected (:instance name (var term) ..)".into())),
      },
      _ => return Err(bad("expected a theorem name or (:instance name (var term) ..)".into())),
    };
    // a theorem, or a law of an interface parameter, `O.total` (H15)
    let law = thm.split_once('.').and_then(|(o, l)| {
      let (_, t) = plan.tparams.iter().find(|(n, _)| &**n == o)?;
      let crate::types::Ty::Iface(i, _) = t else { return None };
      self.prog.ifaces.get(&**i)?.props.iter().find(|p| &*p.short == l).cloned()
    });
    let q = match (self.prog.props.get(thm), &law) {
      (Some(q), _) => q,
      (None, Some(l)) => l,
      (None, None) => return Err(bad(format!("{thm} is not a theorem, nor a law of an interface parameter"))),
    };
    let mut sub: Vec<(&str, &Sexp)> = vec![];
    for b in binds {
      match b.as_list() {
        Some([v, t]) if v.as_sym().is_some() => {
          let v = v.as_sym().unwrap();
          if !q.params.iter().any(|p| &*p.name == v) {
            return Err(bad(format!("{v} is not a variable of {thm}")));
          }
          sub.push((v, t));
        }
        _ => return Err(bad(format!("expected a binding (var term), not {}", show(b)))),
      }
    }
    let mut out = vec![Sexp::sym(thm)];
    // (a law takes its value arguments only: its interface is the parameter's)
    for p in q.params.iter().filter(|p| law.is_none() || !p.ty.is_template()) {
      match sub.iter().find(|(v, _)| *v == &*p.name) {
        Some((_, t)) => out.push((*t).clone()),
        None if plan.vars.iter().any(|(n, _, _)| *n == p.name) || plan.tparams.iter().any(|(n, _)| *n == p.name) => out.push(Sexp::Sym(p.name.clone())),
        None => return Err(bad(format!("the variable {} of {thm} is not bound; bind it with ({} term)", p.name, p.name))),
      }
    }
    Ok(Sexp::list(out))
  }

  /// An `:expand` term: a call of a def, over the theorem's variables.
  fn expand_term(&mut self, cx: &mut Ctx, plan: &Plan, t: &Sexp) -> R<E> {
    let (x, _) = self.canon_term(cx, plan, t)?;
    let ok = matches!(cx.node(x), Node::App(f, _) if self.pr.lg.env.terms[*f as usize].def.is_some() || self.pr.lg.st.measured.contains_key(f) || self.pr.lg.st.lex.contains_key(f));
    if !ok {
      return Err(Fail::Canon(CanonError::new(&*plan.prop.name, "E020", format!("defthm {}: :expand {}: expected a call of a def", plan.prop.name, show(t)))));
    }
    Ok(x)
  }

  /// A `defthm` that ran out of steps (or depth): the steps report (what
  /// looped, or what opened and split most) as a checkpoint, at the goal
  /// where the budget ran out (M4.3).
  fn steps_checkpoint(&mut self, cx: &Ctx, plan: &Plan, msg: &str) -> Sexp {
    let rep = self.steps_report(cx, plan, msg);
    let Some(l) = rep.as_list() else { return rep };
    let at = self.pr.st.wf.out_at.clone().unwrap_or_else(|| self.pr.st.wf.case.clone());
    let mut out = vec![Sexp::sym("checkpoint"), l[1].clone(), Sexp::sym(":goal-name"), Sexp::str(&at), Sexp::sym(":steps"), Sexp::num(self.pr.st.wf.limit.unwrap_or(BUDGET) as u64)];
    let mut i = 2;
    while i < l.len() {
      if l[i].is_sym(":code") {
        i += 2;
        continue;
      }
      out.push(l[i].clone());
      i += 1;
    }
    Sexp::list(out)
  }

  /// One attempt: simplify (`ind` None) or induct by `ind` (its steps from
  /// the theorem's one budget).
  fn wf_attempt(&mut self, cx: &mut Ctx, goal: E, ind: Option<&Cand>) -> R<Result<P, E>> {
    self.pr.st.stuck_at = None;
    self.pr.st.recent_rules.clear();
    self.pr.st.recent_rewrites.clear();
    self.pr.st.open_counts.clear();
    self.pr.st.split_count = 0;
    self.pr.st.near.clear();
    self.pr.st.wf.dead = false;
    self.pr.st.wf.frames.clear();
    self.pr.st.wf.out_at = None;
    self.pr.st.wf.top_pushed = 0;
    self.pr.st.wf.case = "Goal".into();
    self.pr.st.wf.failed.clear();
    self.pr.st.wf.next_label = ind.map(|_| "*1".to_string());
    if ind.is_some() {
      self.pr.st.wf.cand = ind.cloned();
      self.pr.st.wf.log.push("*1 (the initial Goal) is pushed for proof by induction".into());
    }
    Ok(match ind {
      Some(c) => self.pr.induct_cand(cx, goal, c)?,
      None => {
        let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
        let c0 = Context::of(&self.pr.lg.env, cx, tru)?;
        match self.pr.prove_leaf(cx, &c0, goal)? {
          Ok(p) => Ok(self.pr.lg.env.use_thm(cx, "trud", &[p], &[], None)?),
          Err(stuck) => Err(stuck),
        }
      }
    })
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// An induction following `f` on the def body `body` begins (called by
  /// `induct` and `induct_lex` around `ind_split`): its cases are the leaves of
  /// the `IF` tree that `ind_split` splits, numbered from the first, n, down to
  /// 1, as ACL2 numbers `Subgoal *1/n` .. `*1/1`.
  pub(crate) fn wf_induction_begin(&mut self, cx: &Ctx, body: E, f: u32) {
    let if_t = self.tid("IF");
    fn has_call(cx: &Ctx, e: E, f: u32) -> bool { matches!(cx.node(e), Node::App(t, xs) if *t == f || xs.iter().any(|&a| has_call(cx, a, f))) }
    fn leaves(cx: &Ctx, b: E, f: u32, if_t: u32) -> usize {
      match cx.node(b) {
        Node::App(t, xs) if *t == if_t && !has_call(cx, xs[0], f) && (has_call(cx, xs[1], f) || has_call(cx, xs[2], f)) => leaves(cx, xs[1], f, if_t) + leaves(cx, xs[2], f, if_t),
        _ => 1,
      }
    }
    let label = self.st.wf.next_label.take();
    if let Some(l) = &label {
      self.st.wf.log.push(format!("{l}: induction on {}", self.lg.env.terms[f as usize].name));
      if self.rec_on() {
        let ev = match self.st.wf.rec.pending.take() {
          Some(crate::steps::Ev::Induct { call, merged, cands, goal, group, hint, .. }) => crate::steps::Ev::Induct { label: l.clone(), call, merged, cands, goal, group, hint },
          _ => crate::steps::Ev::Induct { label: l.clone(), call: None, merged: vec![], cands: vec![], goal: None, group: vec![], hint: false },
        };
        self.st.wf.rec.evs.push(ev);
      }
    }
    self.st.wf.frames.push(Frame { label, total: leaves(cx, body, f, if_t), next: 0, pushed: 0, restore: None });
  }

  /// A group induction begins (`induct_group`): its cases are those of each
  /// theorem's def in turn, numbered as one induction's.
  pub(crate) fn wf_group_induction_begin(&mut self, cx: &Ctx, bodies: &[E], defs: &[u32]) {
    let if_t = self.tid("IF");
    fn has_call(cx: &Ctx, e: E, fs: &[u32]) -> bool { matches!(cx.node(e), Node::App(t, xs) if fs.contains(t) || xs.iter().any(|&a| has_call(cx, a, fs))) }
    fn leaves(cx: &Ctx, b: E, fs: &[u32], if_t: u32) -> usize {
      match cx.node(b) {
        Node::App(t, xs) if *t == if_t && !has_call(cx, xs[0], fs) && (has_call(cx, xs[1], fs) || has_call(cx, xs[2], fs)) => leaves(cx, xs[1], fs, if_t) + leaves(cx, xs[2], fs, if_t),
        _ => 1,
      }
    }
    let label = self.st.wf.next_label.take();
    if let Some(l) = &label {
      let names: Vec<String> = defs.iter().map(|&f| self.lg.env.terms[f as usize].name.clone()).collect();
      self.st.wf.log.push(format!("{l}: induction on the mutual group {}", names.join(" ")));
      if self.rec_on() {
        self.st.wf.rec.evs.push(crate::steps::Ev::Induct { label: l.clone(), call: None, merged: vec![], cands: vec![], goal: None, group: names, hint: false });
      }
    }
    let total = bodies.iter().map(|&b| leaves(cx, b, defs, if_t)).sum();
    self.st.wf.frames.push(Frame { label, total, next: 0, pushed: 0, restore: None });
  }

  /// A theorem of a group begins its cases (`induct_group`): its hints in force.
  pub(crate) fn wf_member_begin(&mut self, ms: &MemberState) {
    // (the last case's hints, of the theorem before, end first)
    if let Some(r) = self.st.wf.frames.last_mut().and_then(|f| f.restore.take()) {
      self.restore_case(r);
    }
    self.set_global_rules(ms.rules.clone());
    self.st.disabled = ms.defs.clone();
    self.st.insts = ms.insts.clone();
    self.st.law_insts = ms.law_insts.clone();
    self.st.splits = ms.splits.clone();
    self.st.expand = ms.expand.clone();
    self.st.wf.on = ms.on;
    self.st.simp_gen += 1;
  }

  pub(crate) fn wf_induction_end(&mut self, proved: bool) {
    if let Some(r) = self.st.wf.frames.last_mut().and_then(|f| f.restore.take()) {
      self.restore_case(r);
    }
    if let Some(Frame { label: Some(l), .. }) = self.st.wf.frames.pop() {
      self.st.wf.log.push(format!("{l} is {}", if proved { "COMPLETED" } else { "not proved" }));
      if proved && self.rec_on() {
        self.st.wf.rec.evs.push(crate::steps::Ev::InductEnd { label: l });
      }
    }
  }

  fn restore_case(&mut self, r: Restore) {
    self.st.insts = r.insts;
    self.st.law_insts = r.law_insts;
    self.st.splits = r.splits;
    self.st.expand = r.expand;
    if let Some(rs) = r.rules {
      self.st.rules = rs;
      self.st.simp_gen += 1;
    }
    if let Some(d) = r.defs {
      self.st.disabled = d;
      self.st.simp_gen += 1;
    }
    self.st.wf.on = r.on;
  }

  /// `ind_split` reached a case of the innermost induction: its name, and the
  /// hints on that name in force until the next case or the induction's end.
  pub(crate) fn wf_case_begin(&mut self) {
    if let Some(r) = self.st.wf.frames.last_mut().and_then(|f| f.restore.take()) {
      self.restore_case(r);
    }
    let Some(fr) = self.st.wf.frames.last_mut() else { return };
    fr.next += 1;
    let Some(l) = fr.label.clone() else { return };
    let k = fr.total + 1 - fr.next.min(fr.total);
    self.st.wf.case = format!("Subgoal {l}/{k}");
    self.st.wf.log.push(self.st.wf.case.clone());
    // (only the induction on the original goal: hint terms are over its variables)
    if l != "*1" || self.st.wf.depth > 0 {
      return;
    }
    let name = self.st.wf.case.clone();
    let member = self.st.wf.member;
    let Some(i) = self.st.wf.subs.iter().position(|h| h.name.eq_ignore_ascii_case(&name) && (h.member.is_none() || h.member == member)) else { return };
    self.st.wf.subs[i].used = true;
    let sh = &self.st.wf.subs[i];
    let r = Restore {
      insts: self.st.insts.clone(),
      law_insts: self.st.law_insts.clone(),
      splits: self.st.splits.clone(),
      expand: self.st.expand.clone(),
      rules: sh.rules.as_ref().map(|_| self.st.rules.clone()),
      defs: sh.defs.as_ref().map(|_| self.st.disabled.clone()),
      on: self.st.wf.on,
    };
    self.st.insts.extend(sh.insts.iter().cloned());
    self.st.law_insts.extend(sh.law_insts.iter().cloned());
    self.st.splits.extend(sh.splits.iter().copied());
    self.st.expand.extend(sh.expand.iter().copied());
    if let Some(rs) = &sh.rules {
      self.st.rules = rs.clone().into();
      self.st.simp_gen += 1;
    }
    if let Some(d) = &sh.defs {
      self.st.disabled = d.clone();
      self.st.simp_gen += 1;
    }
    if sh.do_not_induct {
      self.st.wf.on = false;
    }
    self.st.wf.log.push(format!("{name}: its hints are in force"));
    if self.rec_on() {
      self.st.wf.rec.case_hints = Some(self.st.wf.subs[i].src.clone());
    }
    self.st.wf.frames.last_mut().unwrap().restore = Some(r);
  }

  /// The clause `g` under `c` (of `cx`) as a checkpoint named `name`: its
  /// literals as a push takes them (the facts, cleaned by preprocess, the
  /// induction hypotheses among them), conclusion and near-misses.
  pub(crate) fn checkpoint(&self, cx: &Ctx, c: &Context, g: E, name: String) -> Checkpoint {
    use crate::report as rp;
    let env = &self.lg.env;
    let ren: HashMap<E, E> = self.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    let mut hyps = vec![];
    for (a, neg, _) in self.literals(cx, c, g) {
      let t = rp::tree(env, cx, a, &ren);
      // ((IF a T NIL) and (NOT (NOT a)) are a)
      let mut t = if neg { Sexp::list(vec![Sexp::sym("NOT"), t]) } else { t };
      loop {
        t = match t.as_list() {
          Some([h, a, x, y]) if h.is_sym("IF") && x.is_sym("T") && y.is_sym("NIL") => a.clone(),
          Some([n, a]) if n.is_sym("NOT") && a.as_list().is_some_and(|l| l.len() == 2 && l[0].is_sym("NOT")) => a.as_list().unwrap()[1].clone(),
          _ => break,
        };
      }
      if !hyps.contains(&t) {
        hyps.push(t);
      }
    }
    let near = self.st.near.iter().filter(|(id, ..)| *id == cx.id).map(|(_, r, at, needs, _)| (r.clone(), rp::tree(env, cx, *at, &ren), rp::tree(env, cx, *needs, &ren))).collect();
    Checkpoint { name, depth: self.st.wf.depth, hyps, goal: rp::tree(env, cx, g, &ren), near }
  }

  /// Record a clause that failed under induction, at position `at`; the first
  /// of a name (the simplifier may come back to a clause it could not push).
  fn wf_failed(&mut self, at: usize, cp: Checkpoint) {
    if !self.st.wf.failed.iter().any(|x| x.name == cp.name) {
      self.st.wf.failed.insert(at.min(self.st.wf.failed.len()), cp);
    }
  }

  /// The hook: simplification is stuck at `g` under `c`. Runs the processes
  /// after simplify on the clause. The clause has settled down (ACL2's
  /// settled-down, plan M3.3): `prove` calls the hook only after `simp` has
  /// rewritten `g` to a fixpoint and `prove_stuck` has split on every `IF` in
  /// it, so `g` has no `IF` and simplifying it again changes nothing (measured
  /// on every hook call of the benchmarks).
  pub(crate) fn wf_hook(&mut self, cx: &mut Ctx, c: &Context, g: E) -> KResult<Option<P>> {
    Ok(match self.push(cx, Clause { ctx: c, goal: g })? {
      Outcome::Proved(p) => Some(p),
      Outcome::Miss => None,
    })
  }

  /// Clause cleanup before a push (ACL2's preprocess, plan M3.1). Every step
  /// only drops literals, so the cleaned clause implies the original (the
  /// lemma is stronger, and its instance is discharged by fewer facts):
  /// - `T` (and `(NOT NIL)`) literals;
  /// - duplicates up to negation (`(NOT (NOT x))` is `x`, `(IF a NIL T)` is
  ///   `(NOT a)`), keeping the first, as hypotheses were assumed;
  /// - a conjunction `(AND a b)` / `(IF a b NIL)` whose conjuncts are all literals;
  /// - a literal about one variable that occurs nowhere else in the clause
  ///   (type facts of variables the clause is not about);
  /// - a literal about one variable `v` when `(EQUAL v c)`, `c` closed, is one:
  ///   it is true at `c`, or the clause is vacuous (and then the push fails).
  pub(crate) fn preprocess(&self, cx: &Ctx, lits: Vec<(E, bool, P)>, g: E) -> Vec<(E, bool, P)> {
    let (not_t, if_t, and_t) = (self.tid("NOT"), self.tid("IF"), self.tid("AND"));
    let (tt, nil) = (self.tid("T"), self.tid("NIL"));
    let is = |e: E, t: u32| matches!(cx.node(e), Node::App(h, xs) if *h == t && xs.is_empty());
    // (term, negated) with the negations taken off
    let norm = |mut e: E, mut neg: bool| -> (E, bool) {
      loop {
        match cx.node(e) {
          Node::App(h, xs) if *h == not_t && xs.len() == 1 => e = xs[0],
          Node::App(h, xs) if *h == if_t && xs.len() == 3 && is(xs[1], nil) && is(xs[2], tt) => e = xs[0],
          _ => return (e, neg),
        }
        neg = !neg;
      }
    };
    fn conjuncts(cx: &Ctx, e: E, if_t: u32, and_t: u32, is_nil: &dyn Fn(E) -> bool, out: &mut Vec<E>) {
      match cx.node(e) {
        Node::App(h, xs) if (*h == and_t && xs.len() == 2) || (*h == if_t && xs.len() == 3 && is_nil(xs[2])) => {
          conjuncts(cx, xs[0], if_t, and_t, is_nil, out);
          conjuncts(cx, xs[1], if_t, and_t, is_nil, out);
        }
        _ => out.push(e),
      }
    }
    let is_nil = |e: E| is(e, nil);
    let mut kept: Vec<((E, bool), (E, bool, P))> = vec![];
    for (a, neg, p) in lits {
      let n = norm(a, neg);
      if (is(n.0, tt) && !n.1) || (is(n.0, nil) && n.1) {
        continue;
      }
      if kept.iter().any(|(m, _)| *m == n) {
        continue;
      }
      kept.push((n, (a, neg, p)));
    }
    // conjunctions whose parts are literals
    let keys: Vec<(E, bool)> = kept.iter().map(|(n, _)| *n).collect();
    kept.retain(|((e, neg), _)| {
      if *neg {
        return true;
      }
      let mut cs = vec![];
      conjuncts(cx, *e, if_t, and_t, &is_nil, &mut cs);
      !(cs.len() > 1 && cs.iter().all(|&c| keys.contains(&norm(c, false))))
    });
    // literals about one variable that is nowhere else
    fn leaves(cx: &Ctx, e: E, out: &mut Vec<E>) {
      match cx.node(e) {
        Node::App(_, xs) => xs.iter().for_each(|&a| leaves(cx, a, out)),
        _ => {
          if !out.contains(&e) {
            out.push(e)
          }
        }
      }
    }
    let vs: Vec<Vec<E>> = kept.iter().map(|((e, _), _)| {
      let mut o = vec![];
      leaves(cx, *e, &mut o);
      o
    }).collect();
    let mut gv = vec![];
    leaves(cx, g, &mut gv);
    // variables equal to a closed term: (EQUAL v c)
    let eq_t = self.tid("EQUAL");
    let pinned: Vec<(usize, E)> = kept.iter().enumerate().filter_map(|(i, ((e, neg), _))| match cx.node(*e) {
      Node::App(h, xs) if !*neg && *h == eq_t && xs.len() == 2 => {
        let closed = |x: E| { let mut o = vec![]; leaves(cx, x, &mut o); o.is_empty() };
        let leaf = |x: E| !matches!(cx.node(x), Node::App(..));
        if leaf(xs[0]) && closed(xs[1]) { Some((i, xs[0])) } else if leaf(xs[1]) && closed(xs[0]) { Some((i, xs[1])) } else { None }
      }
      _ => None,
    }).collect();
    // (a constructor fact `(CONSP x)` whose fields `(CAR x)`, `(CDR x)` the
    // clause has elsewhere is kept: without it the fields are of a value of
    // unknown shape, `(CAR none)` NIL where a number is meant)
    let (consp_t, car_t, cdr_t) = (self.tid("CONSP"), self.tid("CAR"), self.tid("CDR"));
    let fielded = |i: usize| -> bool {
      let x = match cx.node(kept[i].0 .0) {
        Node::App(h, xs) if *h == consp_t && xs.len() == 1 => xs[0],
        _ => return false,
      };
      fn has_field(cx: &Ctx, e: E, x: E, car: u32, cdr: u32) -> bool {
        match cx.node(e) {
          Node::App(h, xs) => ((*h == car || *h == cdr) && xs.len() == 1 && xs[0] == x) || xs.iter().any(|&a| has_field(cx, a, x, car, cdr)),
          _ => false,
        }
      }
      has_field(cx, g, x, car_t, cdr_t) || (0..kept.len()).any(|j| j != i && has_field(cx, kept[j].0 .0, x, car_t, cdr_t))
    };
    let keep: Vec<bool> = (0..kept.len()).map(|i| {
      if vs[i].len() != 1 || fielded(i) {
        return true;
      }
      let v = vs[i][0];
      // (true at the constant, or the clause is vacuous)
      if pinned.iter().any(|&(j, w)| j != i && w == v) {
        return false;
      }
      // (not when the goal is closed, `false`: the clause is then about its
      // literals contradicting each other, and none is irrelevant, H16/H23;
      // nor when another literal is about the same variable)
      gv.is_empty() || gv.contains(&v) || (0..kept.len()).any(|j| j != i && vs[j].contains(&v))
    }).collect();
    kept.into_iter().zip(keep).filter(|(_, k)| *k).map(|(x, _)| x.1).collect()
  }

  /// The literals of the clause `g` under `c`: (term, negated, proof of the
  /// fact), the facts with binders left out, cleaned by [`Self::preprocess`].
  pub(crate) fn literals(&self, cx: &Ctx, c: &Context, g: E) -> Vec<(E, bool, P)> {
    let (holds_t, not_t, lam) = (self.tid("holds"), self.tid("not"), self.tid("lam"));
    let mut lits: Vec<(E, bool, P)> = vec![];
    for &(f, p) in &c.facts {
      let (a, neg) = match cx.node(f) {
        Node::App(h, xs) if *h == holds_t => (xs[0], false),
        Node::App(h, xs) if *h == not_t => match cx.node(xs[0]) {
          Node::App(h2, ys) if *h2 == holds_t => (ys[0], true),
          _ => continue,
        },
        _ => continue,
      };
      if !lits.iter().any(|(b, n, _)| *b == a && *n == neg) {
        lits.push((a, neg, p));
      }
    }
    lits.retain(|(a, _, _)| !binder(cx, *a, lam));
    self.preprocess(cx, lits, g)
  }

  /// Process::Push: `G -> holds g` for a clause the simplifier is stuck at, as
  /// an instance of a lemma proved on its own: the clause (the facts as
  /// hypotheses, `g` the conclusion) over fresh variables, with destructors
  /// eliminated (a variable `x` known to be a cons whose `(CAR x)` or
  /// `(CDR x)` occurs is `(CONS a d)` throughout: `lossy::Elim`), by
  /// simplification and then the best induction.
  fn push(&mut self, cx: &mut Ctx, cl: Clause) -> KResult<Outcome> {
    let (c, g) = (cl.ctx, cl.goal);
    if !self.st.wf.on || self.st.wf.dead || self.st.relieving > 0 || self.st.quiet || c.absurd {
      return Ok(Outcome::Miss);
    }
    // (a clause that cannot be pushed fails where it is: a checkpoint)
    let unpushed = |me: &mut Self, cx: &Ctx| {
      let cp = me.checkpoint(cx, c, g, format!("{}'", me.st.wf.case));
      me.wf_failed(usize::MAX, cp);
      Ok(Outcome::Miss)
    };
    if self.st.wf.depth >= MAX_PUSH_DEPTH {
      return unpushed(self, cx);
    }
    let (lam, obj) = (self.tid("lam"), self.lg.obj());
    // (a goal with a binder is not pushed)
    if binder(cx, g, lam) {
      return unpushed(self, cx);
    }
    let mut lits = self.literals(cx, c, g);
    // the interface laws: hypotheses of the lemma too (their bound variables
    // become the lemma's, after the others)
    let laws = self.st.law_hyps.clone();
    // destructor elimination (M5.1): the eliminated terms are conses of fresh
    // variables; their `(CONSP x)` literals are true there and dropped
    let law_sts: Vec<E> = laws.iter().map(|l| l.0).collect();
    let el = self.elim_destructors(cx, c, &lits, g, &law_sts)?;
    let (not_u, consp) = (self.tid("NOT"), self.tid("CONSP"));
    lits.retain(|(a, neg, _)| !el.is_test(cx, not_u, consp, *a, *neg));
    let nlits = lits.len();
    // the leaves, and the parts of eliminated terms, become the lemma's variables
    let mut map: HashMap<E, usize> = HashMap::new();
    let mut origs: Vec<E> = vec![];
    fn scan(cx: &Ctx, e: E, el: &Elim, map: &mut HashMap<E, usize>, origs: &mut Vec<E>) {
      if map.contains_key(&e) {
        return;
      }
      if let Some((a, d)) = el.parts(e) {
        scan(cx, a, el, map, origs);
        scan(cx, d, el, map, origs);
        return;
      }
      match cx.node(e) {
        Node::App(_, xs) if !el.is_part(e) => {
          for &a in xs.iter() {
            scan(cx, a, el, map, origs);
          }
        }
        _ => {
          map.insert(e, origs.len());
          origs.push(e);
        }
      }
    }
    scan(cx, g, &el, &mut map, &mut origs);
    for (a, _, _) in &lits {
      scan(cx, *a, &el, &mut map, &mut origs);
    }
    for (st, _) in &laws {
      scan(cx, *st, &el, &mut map, &mut origs);
    }
    // (a bound variable of a law's binder; dummies are marked bound too, and stay free here)
    let bound = |e: E| cx.is_bound(e) && matches!(cx.node(e), Node::Var(_));
    origs.sort_by_key(|&e| bound(e));
    for (i, &e) in origs.iter().enumerate() {
      map.insert(e, i);
    }
    let vars: Vec<VarInfo> = origs.iter().enumerate().map(|(i, &e)| VarInfo { name: format!("s{i}"), sort: cx.sort(e), bound: bound(e) }).collect();
    if vars.iter().any(|v| v.sort != obj && v.sort != self.lg.env.sort_id("fun")) {
      return unpushed(self, cx);
    }
    let mut cx2 = Ctx::new(&self.lg.env, vars);
    fn tr(env: &Env, cx: &Ctx, cx2: &mut Ctx, e: E, map: &HashMap<E, usize>, memo: &mut HashMap<E, E>, el: &Elim) -> KResult<E> {
      if let Some(&i) = map.get(&e) {
        return Ok(cx2.var(i));
      }
      if let Some(&r) = memo.get(&e) {
        return Ok(r);
      }
      let (t, xs): (u32, Vec<E>) = match (el.parts(e), cx.node(e).clone()) {
        (Some((a, d)), _) => (env.term_id("CONS"), vec![a, d]),
        (None, Node::App(t, xs)) => (t, xs.to_vec()),
        _ => return kerr("internal: a leaf that is no variable of the pushed goal"),
      };
      let mut ys = vec![];
      for &a in xs.iter() {
        ys.push(tr(env, cx, cx2, a, map, memo, el)?);
      }
      let r = cx2.app(env, t, &ys)?;
      memo.insert(e, r);
      Ok(r)
    }
    let mut memo = HashMap::new();
    let mut laws2 = vec![];
    for (st, _) in &laws {
      let s2 = tr(&self.lg.env, cx, &mut cx2, *st, &map, &mut memo, &el)?;
      let h = cx2.add_hyp(s2);
      laws2.push((s2, h));
    }
    let mut goal2 = tr(&self.lg.env, cx, &mut cx2, g, &map, &mut memo, &el)?;
    let mut hyps2 = vec![];
    for (a, neg, _) in &lits {
      let mut h = tr(&self.lg.env, cx, &mut cx2, *a, &map, &mut memo, &el)?;
      if *neg {
        h = cx2.app_n(&self.lg.env, "NOT", &[h])?;
      }
      hyps2.push(h);
    }
    for &h in hyps2.iter().rev() {
      goal2 = cx2.app_n(&self.lg.env, "IMPLIES", &[h, goal2])?;
    }
    let shown = self.lg.env.show(&cx2, goal2);
    // its name: the clause after simplification (a prime), pushed as *1.1 ..
    let parent = self.st.wf.frames.iter_mut().rev().find(|f| f.label.is_some());
    let (clause_name, label) = match parent {
      Some(fr) => {
        fr.pushed += 1;
        (format!("{}'", self.st.wf.case), format!("{}.{}", fr.label.as_ref().unwrap(), fr.pushed))
      }
      None => {
        self.st.wf.top_pushed += 1;
        (format!("{}'", self.st.wf.case), format!("*{}", self.st.wf.top_pushed))
      }
    };
    // proved on its own: the rules stay, the rest of the proof's state is put aside
    let rules = self.st.rules.clone();
    let held = self.st.held.clone();
    let disabled = self.st.disabled.clone();
    let saved = self.isolate();
    self.st.rules = rules;
    self.st.held = held;
    let saved_laws = std::mem::replace(&mut self.st.law_hyps, laws2);
    // (the :expand terms are of this clause's context, not the lemma's)
    let saved_expand = std::mem::take(&mut self.st.expand);
    let saved_case = self.st.wf.case.clone();
    // (the clause, should it fail, goes before the checkpoints of its own proof)
    let cp = self.checkpoint(cx, c, g, clause_name.clone());
    let failed_at = self.st.wf.failed.len();
    // (the record: the push, its eliminated destructors, its variables as the terms they stand for)
    let rec_at = (self.st.wf.rec.evs.len(), self.st.wf.rec.cases.len(), self.st.split_count, self.st.wf.rec.unfolded.len());
    if self.rec_on() {
      use crate::steps::Ev;
      let r = &self.st.wf.rec;
      let clause = (cp.hyps.iter().map(|h| r.map(h.clone())).collect(), r.map(cp.goal.clone()));
      let mut evs = vec![Ev::Push { label: label.clone(), from: clause_name.clone(), clause }];
      for &(x, a, d, _) in &el.elim {
        evs.push(Ev::Elim { x: self.rec_tree(cx, x), a: self.rec_tree(cx, a), d: self.rec_tree(cx, d) });
      }
      let m = origs.iter().enumerate().map(|(i, &e)| (format!("s{i}"), self.rec_tree(cx, e))).collect();
      self.st.wf.rec.evs.extend(evs);
      self.st.wf.rec.enter(m);
    }
    self.st.disabled = disabled;
    self.st.wf.depth += 1;
    let before = self.st.budget;
    // (the pushed clause's steps come from the theorem's budget: `unisolate`
    // puts back the budget before the push, so what is left is kept)
    let r = (|| -> KResult<Option<P>> {
      // Process::Simplify on the pushed clause, hook off
      let tru = cx2.app_n(&self.lg.env, "tru", &[])?;
      let c0 = Context::of(&self.lg.env, &mut cx2, tru)?;
      let on = std::mem::replace(&mut self.st.wf.on, false);
      let r1 = self.prove_leaf(&mut cx2, &c0, goal2);
      self.st.wf.on = on;
      if let Ok(p) = r1? {
        if self.rec_on() {
          let used = self.rec_used(&cx2, p);
          let unfolded = self.st.wf.rec.unfolded_since(rec_at.3);
          self.st.wf.rec.evs.push(crate::steps::Ev::Simp { goal: label.clone(), used, unfolded, left: None });
        }
        return Ok(Some(self.lg.env.use_thm(&mut cx2, "trud", &[p], &[], None)?));
      }
      // the lossy processes (fertilize ..), gated: their child is proved
      // instead, by simplification and then induction, and gives the clause back
      if self.st.law_hyps.is_empty() {
        if let Some(mut l) = self.lossy(&mut cx2, goal2)? {
          for s in &l.steps {
            self.st.wf.log.push(format!("{label} ({clause_name}) {s}"));
          }
          if self.rec_on() {
            for (kn, t, ty) in std::mem::take(&mut l.rec_gens) {
              let t = self.st.wf.rec.map(t);
              self.st.wf.rec.generalize(&kn, t, ty);
            }
            for ev in std::mem::take(&mut l.rec) {
              let ev = ev.mapped(&self.st.wf.rec);
              self.st.wf.rec.evs.push(ev);
            }
          }
          let tru = l.cx.app_n(&self.lg.env, "tru", &[])?;
          let c0 = Context::of(&self.lg.env, &mut l.cx, tru)?;
          let on = std::mem::replace(&mut self.st.wf.on, false);
          let r1 = self.prove_leaf(&mut l.cx, &c0, l.goal);
          self.st.wf.on = on;
          let p3 = match r1? {
            Ok(p) => {
              if self.rec_on() {
                let used = self.rec_used(&l.cx, p);
                let unfolded = self.st.wf.rec.unfolded_since(rec_at.3);
                self.st.wf.rec.evs.push(crate::steps::Ev::Simp { goal: label.clone(), used, unfolded, left: None });
              }
              Some(self.lg.env.use_thm(&mut l.cx, "trud", &[p], &[], None)?)
            }
            Err(_) => {
              let cands = self.induction_candidates(&mut l.cx, l.goal, 0)?;
              let Some(c) = cands.first() else { return Ok(None) };
              self.st.wf.log.push(format!("{label} ({clause_name}) is pushed for proof by induction"));
              self.st.wf.next_label = Some(label.clone());
              let goal3 = l.goal;
              self.rec_induct(&l.cx, goal3, c, &cands, false);
              self.induct_cand(&mut l.cx, goal3, c)?.ok()
            }
          };
          return match p3 {
            Some(p3) => Ok(Some(self.lossy_restore(&mut cx2, l, p3)?)),
            None => Ok(None),
          };
        }
      }
      // Process::Induct on the pushed clause, hook on
      let cands = self.induction_candidates(&mut cx2, goal2, 0)?;
      let Some(c) = cands.first() else { return Ok(None) };
      self.st.wf.log.push(format!("{label} ({clause_name}) is pushed for proof by induction"));
      self.st.wf.next_label = Some(label.clone());
      self.rec_induct(&cx2, goal2, c, &cands, false);
      Ok(self.induct_cand(&mut cx2, goal2, c)?.ok())
    })();
    if self.rec_on() {
      self.st.wf.rec.leave();
    }
    self.st.wf.depth -= 1;
    self.st.wf.next_label = None;
    // (where the steps ran out, if they did: the innermost goal, M4.3)
    if matches!(&r, Err(e) if e.0.contains("too many steps") || e.0.contains("recursed too deeply")) && self.st.wf.out_at.is_none() {
      self.st.wf.out_at = Some(self.st.wf.case.clone());
    }
    self.st.wf.case = saved_case;
    self.st.law_hyps = saved_laws;
    self.st.expand = saved_expand;
    let left = self.st.budget;
    if self.st.wf.depth == 0 {
      self.st.wf.pushed_steps += before - left;
    }
    self.unisolate(saved);
    self.st.budget = left;
    // (the splits and defs opened inside the push are not the parent's case's)
    self.st.wf.rec.pushed_splits += self.st.split_count - rec_at.2;
    self.st.wf.rec.unfolded.truncate(rec_at.3);
    let unrecord = |me: &mut Self| {
      me.st.wf.rec.evs.truncate(rec_at.0);
      me.st.wf.rec.cases.truncate(rec_at.1);
    };
    let p2 = match r {
      Ok(Some(p)) => p,
      Ok(None) | Err(_) => {
        // the checkpoints of the pushed proof, in this clause's terms
        let env = &self.lg.env;
        let ren: HashMap<E, E> = self.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
        let m: HashMap<String, Sexp> = origs.iter().enumerate().map(|(i, &e)| (format!("s{i}"), crate::report::tree(env, cx, e, &ren))).collect();
        for x in &mut self.st.wf.failed[failed_at..] {
          x.subst(&m);
        }
        self.wf_failed(failed_at, cp);
        self.st.wf.log.push(format!("pushed, not proved (depth {}, {nlits} literals): {}", self.st.wf.depth + 1, shown.chars().take(400).collect::<String>()));
        unrecord(self);
        self.st.wf.dead = true;
        return Ok(Outcome::Miss);
      }
    };
    // (what failed inside on the way is not a checkpoint)
    self.st.wf.failed.truncate(failed_at);
    self.st.wf.log.push(format!("pushed and proved (depth {}, {nlits} literals): {}", self.st.wf.depth + 1, shown.chars().take(400).collect::<String>()));
    // the parent from the child: add it as a theorem, instantiate, discharge the literals
    let name = format!("t_pushed_{}", self.lg.env.thms.len());
    self.lg.env.add_thm(&name, &mut cx2, p2, false)?;
    let sub: Vec<(String, E)> = origs.iter().enumerate().map(|(i, &e)| (format!("s{i}"), e)).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let env = &self.lg.env;
    let law_ps: Vec<P> = laws.iter().map(|&(_, p)| p).collect();
    let mut p = env.use_thm(cx, &name, &law_ps, &sub, None)?;
    p = pf::a1i(env, cx, p, c.g)?;
    if !el.elim.is_empty() {
      // the instance has each eliminated x as (CONS (CAR x) (CDR x)): back to x
      let Node::App(_, hs) = cx.node(cx.concl(p)).clone() else { return kerr("internal: pushed instance") };
      let Node::App(_, s) = cx.node(hs[1]).clone() else { return kerr("internal: pushed instance") };
      let (s2, p2) = self.elim_restore(cx, c.g, &el, s[0], p)?;
      let env = &self.lg.env;
      let mut want = g;
      for (a, neg, _) in lits.iter().rev() {
        let h = if *neg { cx.app_n(env, "NOT", &[*a])? } else { *a };
        want = cx.app_n(env, "IMPLIES", &[h, want])?;
      }
      if s2 != want {
        // (the clause had a (CONS (CAR x) (CDR x)) of its own)
        self.st.wf.log.push("destructor elimination: the instance does not give the clause back".into());
        unrecord(self);
        return Ok(Outcome::Miss);
      }
      p = p2;
    }
    let env = &self.lg.env;
    for (_, neg, fp) in &lits {
      let hp = if *neg { env.use_thm(cx, "nhd_NOT", &[*fp], &[], None)? } else { *fp };
      p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
    }
    if self.rec_on() {
      self.st.wf.rec.evs.push(crate::steps::Ev::PushEnd);
    }
    Ok(Outcome::Proved(p))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::{Program, Source};
  use crate::logic::Logic;
  use crate::proof::{Session, Status};
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  const DEFS: &str = "(defun app ((xs (List A)) (ys (List A))) (List A)
      (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
    (defun ln ((xs (List A))) Nat
      (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
    (defun rv ((xs (List A))) (List A)
      (match xs (nil nil) ((cons h t) (app (rv t) (list h)))))";

  /// Each theorem's checkpoints after the waterfall fails on it: the top
  /// one, then those under induction.
  fn checkpoints(src: &str, names: &[&str]) -> Vec<(Option<Checkpoint>, Vec<Checkpoint>)> {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(format!("{DEFS}\n{src}"))).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    let mut sess = Session::new(&mut lg);
    let mut out = vec![];
    for n in names {
      let r = sess.prove_prop(n).unwrap();
      assert!(!matches!(r, crate::proof::Status::Proven { .. }), "{n} proved");
      out.push((sess.pr.st.wf.top.take(), std::mem::take(&mut sess.pr.st.wf.failed)));
    }
    out
  }

  fn syms(x: &Sexp, out: &mut Vec<String>) {
    match x {
      Sexp::Sym(s) => out.push(s.to_string()),
      Sexp::List(l) => l.iter().for_each(|y| syms(y, out)),
      _ => {}
    }
  }

  #[test]
  fn checkpoints_of_failing_theorems() {
    let r = checkpoints(
      "(defthm rv-ln ((xs (List A))) (= (ln (rv xs)) (ln xs))
         :hints ((\"Goal\" :do-not '(fertilize generalize))))
       (defthm ln-app-sym ((xs (List A)) (ys (List A))) (= (ln (app xs ys)) (ln (app ys xs)))
         :hints ((\"Goal\" :do-not '(fertilize generalize))))",
      &["rv-ln", "ln-app-sym"],
    );
    let names = |f: &[Checkpoint]| f.iter().map(|c| (c.name.clone(), c.depth)).collect::<Vec<_>>();
    let s = |x: &str| x.to_string();
    // (fertilization and generalization ruled out: they prove both)
    // rv-ln:
    // simplification leaves the goal as it is; the step case is pushed as
    // *1.1, whose step case is pushed as *1.1.1 and fails there
    let (top, failed) = &r[0];
    let top = top.as_ref().unwrap();
    assert_eq!(top.name, "Goal");
    assert_eq!(top.goal.to_string(), "(EQUAL (c_ln (c_rv v_xs)) (c_ln v_xs))");
    assert_eq!(names(failed), vec![(s("Subgoal *1/1'"), 0), (s("Subgoal *1.1/1'"), 1), (s("Subgoal *1.1.1/1'"), 2)]);
    // (the induction hypothesis is a literal of the clause)
    assert!(failed[0].hyps.iter().any(|h| h.to_string() == "(EQUAL (c_ln (c_rv (CDR v_xs))) (c_ln (CDR v_xs)))"), "{:?}", failed[0].hyps);
    assert_eq!(failed[0].goal.to_string(), "(EQUAL (c_ln (c_app (c_rv (CDR v_xs)) (CONS (CAR v_xs) NIL))) (BINARY_PLUS 1 (c_ln (CDR v_xs))))");
    // ln-app-sym: the step case of the induction on xs, then of the pushed clause's on ys
    let (top, failed) = &r[1];
    assert_eq!(top.as_ref().unwrap().name, "Goal");
    assert_eq!(names(&failed[..2]), vec![(s("Subgoal *1/2'"), 0), (s("Subgoal *1.1/2'"), 1)]);
    assert!(failed[1].hyps.contains(&Sexp::list(vec![Sexp::sym("CONSP"), Sexp::sym("v_ys")])), "{:?}", failed[1].hyps);
    // the clauses from inside pushes are over the theorem's own variables
    for (_, f) in &r {
      for c in f {
        let mut v = vec![];
        c.hyps.iter().chain([&c.goal]).for_each(|h| syms(h, &mut v));
        assert!(v.iter().all(|x| !(x.starts_with('s') && x[1..].parse::<u32>().is_ok())), "{}: {v:?}", c.name);
      }
    }
  }

  const SRC: &str = "(defun app ((xs (List A)) (ys (List A))) (List A)
      (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
    (defun rv ((xs (List A))) (List A)
      (match xs (nil nil) ((cons h t) (app (rv t) (list h)))))
    (defun ln ((xs (List A))) Nat
      (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
    (defun tk ((n Nat) (xs (List A))) (List A)
      (if (= n 0) nil (match xs (nil nil) ((cons h t) (cons h (tk (- n 1) t))))))
    (defthm tk-all ((n Nat) (xs (List A))) (implies (>= n (ln xs)) (= (tk n xs) xs)))
    (defthm rv-app ((a (List A)) (b (List A))) (= (rv (app a b)) (app (rv b) (rv a)))
      :hints ((\"Goal\" :do-not '(fertilize generalize))))";

  /// Proved?, and the steps of `name` in a fresh session (fresh hash seeds),
  /// with the budget `limit` (default [`super::BUDGET`]).
  fn run(name: &str, limit: Option<usize>) -> (bool, usize, usize) {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(SRC.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    let mut sess = Session::new(&mut lg);
    sess.pr.st.wf.limit = limit;
    let st = sess.prove_prop(name).unwrap();
    (matches!(st, Status::Proven { .. }), sess.pr.st.wf.steps, sess.pr.st.wf.pushed_steps)
  }

  /// M3.3: one deterministic step counter per theorem, shared by its pushes.
  /// rv-app (no lemmas, no fertilization or generalization, which prove it)
  /// fails after pushing `*1.1` and `*1.1.1`, in the same
  /// number of steps every time. tk-all proves in n steps, k of them in the
  /// clause it pushes (`*1.1`): with a budget of n it proves, with n - 1 it
  /// does not, nor with n - k (which suffices if a pushed clause gets a budget
  /// of its own, as before M3.3).
  #[test]
  fn budget_shared_and_deterministic() {
    let a = run("rv-app", None);
    assert!(!a.0 && a.1 > a.2 && a.2 > 0 && a.1 < super::BUDGET, "{a:?}");
    for _ in 0..3 {
      assert_eq!(run("rv-app", None), a);
    }
    let (ok, n, k) = run("tk-all", None);
    assert!(ok && n > k && k > 0, "{n} {k}");
    assert_eq!(run("tk-all", Some(n)), (true, n, k));
    assert!(!run("tk-all", Some(n - 1)).0);
    assert!(!run("tk-all", Some(n - k)).0);
  }
}
