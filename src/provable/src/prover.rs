//! The closing step (design B, ADR 0002): normalise, split, decide.
//!
//! [`Prover::simp`] rewrites a term under a [`Context`] and proves
//! `G -> e = e'`. It applies, in this order and nothing else:
//!
//! 1. the base theory's built-in rules (`CAR (CONS a b) = a`, `IF T b c = b`, ..);
//! 2. the facts of the context (an `IF` whose test is a fact, an equation);
//! 3. the cited rules (none yet);
//! 4. definitions: the connectives and non-recursive defs always open; a
//!    recursive def opens by its `_def` equation only when every constructor
//!    test guarding one of its own calls is decided (Provable Lisp's unfolding rule);
//!    type predicates open freely.
//!
//! An `IF` whose test is undecided is split: each branch is simplified with
//! the test assumed. A goal is closed when it simplifies to `T`, or to a fact.

use crate::kernel::{Ctx, Env, KResult, KernelError, Node, Tmpl, VarInfo, E, P};
use crate::linear::{Kind, Lin, Oracle};
use crate::logic::Logic;
use crate::proofs::{self as pf, Context};
use std::collections::HashMap;

pub use crate::rules::{rule_of, Rule};
use crate::rules::{Orient, RuleSet, Side};

fn kerr<T>(msg: impl Into<String>) -> KResult<T> { Err(KernelError(msg.into())) }

/// The base theory's unconditional rewrite rules `lhs = rhs`.
/// A term with no variables (a held helper opens on such arguments: it is evaluated).
fn closed_term(cx: &Ctx, e: E) -> bool {
  match cx.node(e) {
    Node::App(_, xs) => xs.iter().all(|&x| closed_term(cx, x)),
    _ => false,
  }
}

/// The built-in rules: theorems of the base theory, each an equation
/// `lhs = rhs` (or `G -> lhs = rhs`) whose hypotheses are conditions on its
/// variables, `G -> holds (P a)` (a fact, or a number by the arithmetic) or
/// `a = T \/ a = NIL` (a Boolean). They rewrite left to right wherever they
/// match. A new built-in simplification is a theorem added here, not code.
const SHELL_RULES: &[&str] = &[
  "CAR_CONSe", "CDR_CONSe", "CONSP_CONSe", "CAR_NIL", "CDR_NIL", "CONSP_NIL", "EQUAL_id", "IF_T", "IF_NIL", "IF_same", "INTEGERP_0e",
  "INTEGERP_1e", "PLUS_assoce", "STAR_assoce", "PLUS_0e", "PLUS_0re",
  // (so sums negated differently are one term, also inside a call's arguments)
  "neg_sum", "neg_neg_fix",
  // (conditional: a cons is the cons of its parts; a number is fixed and a
  // number; a Boolean compared with T or NIL is itself or its negation)
  "CONS_CAR_CDRd", "FIX_num", "NUMBERP_Td", "INTEGERP_NILe", "EQUAL_T", "EQUAL_F", "EQUAL_Tl", "EQUAL_Fl",
];

/// A built-in rule (see SHELL_RULES).
#[derive(Clone)]
struct Shell {
  id: u32,
  head: u32,
  lhs: Tmpl,
  rhs: Tmpl,
  /// The variable index of `G`, when the theorem is stated under it.
  g: Option<u32>,
  conds: Vec<Cond>,
}

#[derive(Clone)]
enum Cond {
  /// `G -> holds (P a)`
  Holds(u32, Tmpl),
  /// `a = T \/ a = NIL`
  Bool(Tmpl),
}

impl Shell {
  fn of(env: &crate::kernel::Env, id: u32) -> Option<Shell> {
    let th = &env.thms[id as usize];
    let (eq, im, holds) = (env.term_id("eq"), env.term_id("im"), env.term_id("holds"));
    let app = |t: &Tmpl| match t {
      Tmpl::App(h, xs) => Some((*h, xs.clone())),
      _ => None,
    };
    let (h, xs) = app(&th.concl)?;
    let (g, body) = if h == im {
      match &xs[0] {
        Tmpl::Var(v) => (Some(*v), xs[1].clone()),
        _ => return None,
      }
    } else {
      (None, th.concl.clone())
    };
    let (h, xs) = app(&body)?;
    if h != eq {
      return None;
    }
    let (head, _) = app(&xs[0])?;
    let mut conds = vec![];
    for hy in &th.hyps {
      let (h1, ys) = app(hy)?;
      if h1 == im && g.is_some() && matches!(&ys[0], Tmpl::Var(v) if Some(*v) == g) {
        let (h2, zs) = app(&ys[1])?;
        if h2 != holds {
          return None;
        }
        let (p, ws) = app(&zs[0])?;
        if ws.len() != 1 {
          return None;
        }
        conds.push(Cond::Holds(p, ws[0].clone()));
      } else {
        // a = T \/ a = NIL
        let (_, ys) = (h1, ys);
        let (e1, l) = app(&ys[0])?;
        let (e2, r) = app(&ys[1])?;
        if e1 != eq || e2 != eq || l[0] != r[0] {
          return None;
        }
        conds.push(Cond::Bool(l[0].clone()));
      }
    }
    Some(Shell { id, head, lhs: xs[0].clone(), rhs: xs[1].clone(), g, conds })
  }
}

/// Backchaining (R2, plan 0003 section 3.3): the cited rules relieve a rule's
/// conditions down to this many conditions deep (`Prover::relieving`); below
/// that only the type lemmas do, as before R2.
pub const BACKCHAIN_LIMIT: usize = 2;

/// Free-variable matching (R3): at most this many bindings of a rule's free
/// variables are tried where it matches.
pub const FREE_MATCH_LIMIT: usize = 8;

/// The defs that always open (the connectives).
const OPENABLE: &[&str] = &["NOT", "AND", "OR", "IMPLIES", "IFF", "BOOLEANP"];

/// The state of a proof in progress, set aside while a lemma is proved on its own.
pub(crate) struct Isolated {
  rules: RuleSet,
  insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  splits: Vec<E>,
  subst_var: Vec<(E, E)>,
  pending: Vec<E>,
  ih_cites: Vec<(Vec<E>, Vec<E>)>,
  law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  opened: HashMap<u32, usize>,
  relieving: usize,
  ancestors: Vec<(u64, E)>,
  type_hyp: bool,
  depth: usize,
  fact_splits: usize,
  goal_simp: bool,
  stuck_at: Option<(u64, E, Context)>,
  last_stuck: Option<E>,
  near: Vec<(u64, String, E, E, usize)>,
  recent_rules: Vec<String>,
  budget: usize,
  held: std::collections::HashSet<u32>,
  disabled: std::collections::HashSet<u32>,
  quiet: bool,
}

pub struct Prover<'a, 'p> {
  pub lg: &'a mut Logic<'p>,
  /// Everything else the prover keeps (cloned for the incremental checker's
  /// marks, `gate::Stepper`).
  pub st: ProverState,
}

/// The prover's caches, rules and per-proof state: owned, so that a clone is
/// a complete snapshot of it (the incremental checker, `gate::Stepper`).
#[derive(Clone)]
pub struct ProverState {
  /// The rules for proving a def's measure obligations (its lemmas cited in their defproof).
  pub measure_rules: HashMap<String, Vec<Rule>>,
  /// Defs that could not be shown to terminate, with why.
  pub unadmitted: HashMap<String, String>,
  /// Built-in rules by the head of their left side: (theorem, lhs, rhs).
  shell: HashMap<u32, Vec<Shell>>,
  /// Recursive defs (by term) to their `_def` theorems.
  pub(crate) rec_defs: HashMap<u32, u32>,
  /// Steps left: every rewrite costs one, and a proof that runs out stops.
  pub budget: usize,
  depth: usize,
  /// Openings of each recursive def on the current path (at most 3 nested).
  opened: HashMap<u32, usize>,
  /// The def the last root step opened, if any.
  last_open: Option<u32>,
  /// While deciding a guard: recursive defs do not open.
  pub(crate) quiet: bool,
  /// While a stuck goal is assumed false (`prove1`): not again inside.
  refuting: bool,
  /// Inside [`Prover::settle`]: the facts it simplifies do not settle in turn.
  settling: bool,
  /// Recursive defs proved to return numbers: term to the theorem `holds (ACL2_NUMBERP (f xs))`.
  num_thms: HashMap<u32, u32>,
  /// Nested case splits on disjunctions among the facts.
  fact_splits: usize,
  /// Whether a goal is being simplified (not a fact): a call of a Bool def
  /// that is a fact is then T, as the fact's own equations would be wrecked.
  goal_simp: bool,
  /// Recursive defs returning Bool: the theorem `f x .. = T \/ f x .. = NIL`.
  bool_thms: HashMap<u32, u32>,
  /// Predicate pairs whose subtype lemma has been tried.
  subtyped: std::collections::HashSet<(u32, u32)>,
  /// Defs whose type has been inferred (or tried).
  typed: std::collections::HashSet<u32>,
  /// Type lemmas of generic defs at instances tried (def, predicate): the
  /// theorem, or None when it failed.
  instanced: HashMap<(u32, u32), Option<u32>>,
  /// The rules cited by the proof (step 2 of the closing step), or the
  /// enabled global rules of a waterfall proof; indexed by head.
  pub rules: RuleSet,
  /// Generated type lemmas, the `:type-prescription` rules (`rules.rs`; by
  /// the typing walk, `typing.rs`, and the size, subtype lemmas): always on,
  /// also when relieving conditions.
  pub type_rules: Vec<Rule>,
  /// How many rule conditions deep the prover is relieving: the cited rules
  /// are on to [`BACKCHAIN_LIMIT`] (backchaining), off below.
  pub(crate) relieving: usize,
  /// The conditions being relieved, outermost first (context id, condition):
  /// ACL2's ancestors. A condition equal to one of them, or of the same head
  /// and not smaller in the loop-stopper's order, fails at once, so that a
  /// rule does not relieve its own condition by a larger instance of it.
  ancestors: Vec<(u64, E)>,
  /// Relieving a variable's type condition (`Rule::type_hyps`): by the type
  /// lemmas only, cited rules off (ACL2's type reasoning; backchaining
  /// through them costs steps for nothing).
  type_hyp: bool,
  /// Cited instances (theorem, arguments): hypotheses of every leaf goal.
  /// Cited instances: theorem, substitution, hypothesis proofs, and the
  /// citing case's tests (an instance is left out of a case that decides
  /// one of them false: there its terms are about values it is not about).
  pub insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  /// The cited rules that rewrote most recently (the last 64), for `:looped`.
  pub recent_rules: Vec<String>,
  /// The last rewrites by cited rules (rule, from, to), for a loop's report.
  pub recent_rewrites: Vec<(String, E, E)>,
  /// Per proof: the defs opened, by term, and the case splits made (for a
  /// report of where the steps went).
  pub open_counts: HashMap<u32, usize>,
  pub split_count: usize,
  /// Near-misses: a cited rule that matched a term and whose condition was
  /// not relieved (context id, rule, the term, the condition, how many
  /// conditions were relieved before it). Per rule and term, the attempt
  /// that got furthest.
  pub near: Vec<(u64, String, E, E, usize)>,
  /// The current theorem's interface laws: statement and hypothesis proof.
  pub law_hyps: Vec<(E, P)>,
  /// Cited instances of laws: the law's proof, its bound variables, the arguments.
  pub law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  /// Terms to split on (`cases`) in every leaf goal.
  pub splits: Vec<E>,
  /// In an induction on `v`: the generic value `x` that stands for it in the
  /// cases (and the generic values of generalized arguments).
  subst_var: Vec<(E, E)>,
  /// The innermost goal a failed proof stopped at.
  last_stuck: Option<E>,
  /// The last goal the closing step could not prove, with its context (for stuck reports).
  pub stuck_at: Option<(u64, E, Context)>,
  /// The terms inductions put for variables (generic values, projections of a
  /// tuple), with the variables: stuck reports show the variables.
  pub renames: Vec<(u64, E, E)>,
  /// Facts (the induction hypotheses) to simplify once a case's hypotheses are assumed.
  pending: Vec<E>,
  /// While an induction splits on a test holding recursive calls: those
  /// calls, which give induction hypotheses in the cases under it.
  ind_test_calls: Vec<E>,
  /// `(ih ..)` citations, as values of `ih_vars` (the statement's variables).
  /// `(ih ..)` citations: the arguments, and the citing case's tests (a
  /// citation is left out of a case that decides one of them false).
  pub ih_cites: Vec<(Vec<E>, Vec<E>)>,
  pub ih_vars: Vec<E>,
  /// Non-recursive defs inside a cited rule's left side: not unfolded while
  /// the rule is cited (so the rule can match them).
  pub held: std::collections::HashSet<u32>,
  /// Defs disabled by the theory of a waterfall proof (`in-theory`): not
  /// unfolded at all, except on constant arguments.
  pub disabled: std::collections::HashSet<u32>,
  /// `:expand` terms (goal-level, taken into a case by `here`): calls opened
  /// whatever the unfolding rule or the theory says (ACL2's :expand).
  pub expand: Vec<E>,
  /// Non-recursive defs tried for a type lemma.
  pub(crate) nonrec_tried: std::collections::HashSet<u32>,
  /// Arithmetic questions that failed: (context id, facts, goal, kind).
  arith_failed: std::collections::HashSet<(u64, Vec<E>, E, u8)>,
  /// Conditions that failed in a context (by its facts): not tried again there.
  relieve_failed: std::collections::HashSet<(u64, Vec<E>, E, u8)>,
  /// Conditions proved under a context (its context id and G): their proofs.
  relieve_ok: HashMap<(u64, E, E), P>,
  /// Simplified forms by context, fact count, term and mode; `simp_gen`
  /// changes with the rules and held defs.
  simp_memo: HashMap<(u64, E, usize, E, bool, bool, usize, u64), Option<(E, P)>>,
  pub(crate) simp_gen: u64,
  /// The waterfall driver's state (`waterfall.rs`): pushed clauses.
  pub wf: crate::waterfall::Pool,
  /// The type lemmas proved by the typing walk (`typing.rs`, M2).
  pub walk: crate::typing::Typing,
  /// In an induction step's leaf (context id): the subterms of its top clause
  /// (the goal, the case's tests and induction hypotheses, the induction
  /// def's body in the case), and the sides of the hypotheses' equalities.
  /// A recursive call that is such a side opens there only when the
  /// recursive calls it gives are on terms of the top clause (ACL2's
  /// `rewrite-fncallp`, T6): `(to-list l)` stays closed in the hypothesis
  /// `(= (cons .. (to-list (del-min l))) (to-list l))` and in the goal, and
  /// cross-fertilization can replace it.
  leaf_top: Option<(u64, std::collections::HashSet<E>, std::collections::HashSet<E>)>,
  /// The predicates of the type rules about each def's calls (`call_type`),
  /// for the type rules as they were (their count and last theorem).
  call_preds: ((usize, u32), HashMap<u32, Vec<u32>>),
  /// `call_type`'s answers by context (its id and `G`) and call, and the
  /// calls it failed at (by term context, call and type rules).
  call_types: HashMap<(u64, E, E), ((usize, u32), (crate::types::Ty, P))>,
  call_types_failed: std::collections::HashSet<(u64, E, (usize, u32))>,
}

impl ProverState {
  /// Forget the memo tables keyed by a proof context (its id). A context
  /// lives in one proof, inside one gate item (a `Ctx` is no part of this
  /// state), and ids are not reused, so their entries are dead after the
  /// item. The stepping checker calls this after each unit, so that its
  /// marks do not copy them.
  pub fn forget_contexts(&mut self) {
    self.simp_memo = HashMap::new();
    self.call_types = HashMap::new();
    self.call_types_failed = Default::default();
    self.relieve_ok = HashMap::new();
    self.relieve_failed = Default::default();
    self.arith_failed = Default::default();
  }
}

/// Integer and Nat facts for the arithmetic: the context's, the structure of
/// a term, and the generated type lemmas whose conditions are facts.
struct Known<'x> {
  env: &'x Env,
  type_rules: &'x [Rule],
  /// The cited rules (inequalities among them are linear facts).
  rules: &'x [Rule],
  /// Conditions of type lemmas that were not facts (for the prover to try).
  missed: std::cell::RefCell<Vec<E>>,
  /// The current theorem's interface laws (hypotheses of cited generic theorems).
  laws: &'x [(E, P)],
}

impl Known<'_> {
  /// `G -> holds c` for a type lemma whose conclusion is about `t` (as `(INTEGERP t)`
  /// or `(AND (INTEGERP t) ..)`), its conditions facts of the context: (proof, conclusion).
  fn rule_about(&self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<(P, E)>> {
    let env = self.env;
    let (and, int) = (env.term_id("AND"), env.term_id("INTEGERP"));
    for r in self.type_rules {
      let pat = match &r.concl {
        Tmpl::App(h, xs) if *h == int => xs[0].clone(),
        Tmpl::App(h, xs) if *h == and => match &xs[0] {
          Tmpl::App(h2, ys) if *h2 == int => ys[0].clone(),
          _ => continue,
        },
        _ => continue,
      };
      let n = env.thms[r.thm as usize].args.len();
      let mut sub = vec![None; n];
      if !cx.match_tmpl(&pat, t, &mut sub) || sub.iter().any(Option::is_none) {
        continue;
      }
      let sub: Vec<E> = sub.into_iter().map(Option::unwrap).collect();
      let mut hps = vec![];
      for h in &r.hyps {
        let hi = cx.inst(env, h, &sub, &[])?;
        match self.type_holds(cx, c, hi, 0)? {
          Some(p) => hps.push(p),
          None => break,
        }
      }
      if hps.len() < r.hyps.len() {
        continue;
      }
      let th = &env.thms[r.thm as usize];
      let pairs: Vec<(String, E)> = th.var_names.iter().cloned().zip(sub.iter().copied()).collect();
      let pairs: Vec<(&str, E)> = pairs.iter().map(|(a, b)| (a.as_str(), *b)).collect();
      let mut p = env.use_thm(cx, &th.name.clone(), &[], &pairs, None)?;
      p = pf::a1i(env, cx, p, c.g)?;
      for hp in hps {
        p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
      }
      let concl = cx.inst(env, &r.concl, &sub, &[])?;
      return Ok(Some((p, concl)));
    }
    Ok(None)
  }

  /// `G -> holds h`: a fact, or a type lemma's conclusion (such as `(p_List_Nat (f x))`)
  /// with its conditions met the same way.
  fn type_holds(&self, cx: &mut Ctx, c: &Context, h: E, depth: usize) -> KResult<Option<P>> {
    if let Some(p) = c.holds_fact(self.env, cx, h)? {
      return Ok(Some(p));
    }
    if depth >= 4 {
      return Ok(None);
    }
    let env = self.env;
    let mut found = false;
    'rules: for r in self.type_rules {
      let n = env.thms[r.thm as usize].args.len();
      let mut sub = vec![None; n];
      if !cx.match_tmpl(&r.concl, h, &mut sub) || sub.iter().any(Option::is_none) {
        continue;
      }
      let sub: Vec<E> = sub.into_iter().map(Option::unwrap).collect();
      found = true;
      let mut hps = vec![];
      for hy in &r.hyps {
        let hi = cx.inst(env, hy, &sub, &[])?;
        match self.type_holds(cx, c, hi, depth + 1)? {
          Some(p) => hps.push(p),
          None => continue 'rules,
        }
      }
      let th = &env.thms[r.thm as usize];
      let pairs: Vec<(String, E)> = th.var_names.iter().cloned().zip(sub.iter().copied()).collect();
      let pairs: Vec<(&str, E)> = pairs.iter().map(|(a, b)| (a.as_str(), *b)).collect();
      let mut p = env.use_thm(cx, &th.name.clone(), &[], &pairs, None)?;
      p = pf::a1i(env, cx, p, c.g)?;
      for hp in hps {
        p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
      }
      return Ok(Some(p));
    }
    if !found {
      let mut m = self.missed.borrow_mut();
      if !m.contains(&h) {
        m.push(h);
      }
    }
    Ok(None)
  }

  /// The two parts of `G -> holds (AND a b)`, as `G -> holds a` and `G -> holds b`.
  fn and_parts(&self, cx: &mut Ctx, c: &Context, p: P, concl: E) -> KResult<(P, P)> {
    let env = self.env;
    let Node::App(_, xs) = cx.node(concl).clone() else { unreachable!() };
    let nil = cx.app_n(env, "NIL", &[])?;
    let ite = cx.app_n(env, "IF", &[xs[0], xs[1], nil])?;
    let h = pf::holds(env, cx, ite)?;
    let target = pf::im(env, cx, c.g, h)?;
    let p = env.conv(cx, target, p);
    Ok((env.use_thm(cx, "IF_and_l", &[p], &[], None)?, env.use_thm(cx, "IF_and_r", &[p], &[], None)?))
  }
}

impl Known<'_> {
  /// `G -> holds c` for rule r at sub, its conditions facts of the context; or None.
  fn by_facts(&self, cx: &mut Ctx, c: &Context, r: &Rule, sub: &[E]) -> KResult<Option<P>> {
    let env = self.env;
    let mut hps = vec![];
    for h in &r.hyps {
      let hi = cx.inst(env, h, sub, &[])?;
      match c.holds_fact(env, cx, hi)? {
        Some(p) => hps.push(p),
        None => {
          // (a condition that is no fact: the closing step may prove it, see prove_stuck)
          let mut m = self.missed.borrow_mut();
          if !m.contains(&hi) {
            m.push(hi);
          }
          return Ok(None);
        }
      }
    }
    let mut p = use_rule_thm(env, cx, r.thm, sub, self.laws)?;
    p = pf::a1i(env, cx, p, c.g)?;
    for hp in hps {
      p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
    }
    Ok(Some(p))
  }
}

impl Known<'_> {
  /// `G -> holds c` for a `:linear` rule r at sub: each condition a fact, or
  /// an inequality the context's arithmetic proves (with no rules, so no
  /// chaining); or None.
  fn by_arith(&self, cx: &mut Ctx, c: &Context, r: &Rule, sub: &[E]) -> KResult<Option<P>> {
    let env = self.env;
    let mut hps = vec![];
    for h in &r.hyps {
      let hi = cx.inst(env, h, sub, &[])?;
      if let Some(p) = c.holds_fact(env, cx, hi)? {
        hps.push(p);
        continue;
      }
      let (lt, not) = (env.term_id("LT"), env.term_id("NOT"));
      let (e, want) = match cx.node(hi).clone() {
        Node::App(t, _) if t == lt => (hi, true),
        Node::App(t, xs) if t == not && matches!(cx.node(xs[0]), Node::App(t2, _) if *t2 == lt) => (xs[0], false),
        _ => (hi, true),
      };
      let lin = Lin { env };
      let mut inner = Known { env, type_rules: self.type_rules, rules: &[], missed: Default::default(), laws: self.laws };
      let proved = if matches!(cx.node(e), Node::App(t, _) if *t == lt) { lin.prove_lt(cx, c, e, want, &mut inner, true)? } else { None };
      match proved {
        Some(p) => hps.push(env.use_thm(cx, if want { "holds_eqT" } else { "NOT_holds" }, &[p], &[], None)?),
        None => {
          let mut m = self.missed.borrow_mut();
          if !m.contains(&hi) {
            m.push(hi);
          }
          return Ok(None);
        }
      }
    }
    let mut p = use_rule_thm(env, cx, r.thm, sub, self.laws)?;
    p = pf::a1i(env, cx, p, c.g)?;
    for hp in hps {
      p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
    }
    Ok(Some(p))
  }
}

impl Oracle for Known<'_> {
  fn linear_facts(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Vec<(E, E, Kind, P)>> {
    let env = self.env;
    let (lt, not) = (env.term_id("LT"), env.term_id("NOT"));
    let mut out = vec![];
    for r in self.rules {
      let (kind, a, b) = match &r.concl {
        Tmpl::App(h, xs) if *h == lt => (Kind::Lt, xs[0].clone(), xs[1].clone()),
        // (an equation, of a :linear rule only: an equation :rewrite rule rewrites)
        Tmpl::App(h, xs) if r.linear && *h == env.term_id("EQUAL") => (Kind::Eq, xs[0].clone(), xs[1].clone()),
        Tmpl::App(h, xs) if *h == not => match &xs[0] {
          Tmpl::App(h2, ys) if *h2 == lt => (Kind::Le, ys[0].clone(), ys[1].clone()),
          _ => continue,
        },
        _ => continue,
      };
      // (a :linear rule at its triggers, its conditions relieved by arithmetic
      // too; an inequality :rewrite rule at either side, by the facts)
      let pats: Vec<&Tmpl> = if r.linear { r.triggers.iter().collect() } else { vec![&a, &b] };
      for side in pats {
        let Some(sub) = match_rule(env, cx, r.thm, side, t, self.laws)? else { continue };
        let p = if r.linear { self.by_arith(cx, c, r, &sub)? } else { self.by_facts(cx, c, r, &sub)? };
        // (an equation's fact is x = y)
        let p = match p {
          Some(p) if kind == Kind::Eq => Some(env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?),
          p => p,
        };
        if let Some(p) = p {
          let x = cx.inst(env, &a, &sub, &[])?;
          let y = cx.inst(env, &b, &sub, &[])?;
          out.push((x, y, kind, p));
          break;
        }
      }
    }
    Ok(out)
  }

  fn int_proof(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>> { int_proof(self, cx, c, t, 0) }

  fn nonneg(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>> {
    let env = self.env;
    let zero = cx.app_n(env, "ZERO", &[])?;
    let lt = cx.app_n(env, "LT", &[t, zero])?;
    let nl = cx.app_n(env, "NOT", &[lt])?;
    let hn = pf::holds(env, cx, nl)?;
    if let Some(p) = c.find(hn) {
      return Ok(Some(p));
    }
    // a product of natural numbers (`STAR_nonneg`)
    if let Node::App(h, xs) = cx.node(t).clone() {
      if h == env.term_id("BINARY_STAR") {
        let (a, b) = (xs[0], xs[1]);
        let Some(ia) = int_proof(self, cx, c, a, 1)? else { return Ok(None) };
        let Some(ib) = int_proof(self, cx, c, b, 1)? else { return Ok(None) };
        let Some(na) = self.nonneg(cx, c, a)? else { return Ok(None) };
        let Some(nb) = self.nonneg(cx, c, b)? else { return Ok(None) };
        return Ok(Some(env.use_thm(cx, "STAR_nonneg", &[ia, ib, na, nb], &[], None)?));
      }
    }
    match self.rule_about(cx, c, t)? {
      Some((p, concl)) if matches!(cx.node(concl), Node::App(h, _) if *h == env.term_id("AND")) => Ok(Some(self.and_parts(cx, c, p, concl)?.1)),
      _ => Ok(None),
    }
  }
}

/// `G -> holds (INTEGERP t)`: facts, numerals, + * - of integers, ACL2_COUNT, type lemmas.
fn int_proof(k: &mut Known<'_>, cx: &mut Ctx, c: &Context, t: E, depth: usize) -> KResult<Option<P>> {
  let env = k.env;
  let int = cx.app_n(env, "INTEGERP", &[t])?;
  let hi = pf::holds(env, cx, int)?;
  if let Some(p) = c.find(hi) {
    return Ok(Some(p));
  }
  let closed = |cx: &mut Ctx, name: &str, sub: &[(&str, E)]| -> KResult<P> {
    let p = env.use_thm(cx, name, &[], sub, None)?;
    pf::a1i(env, cx, p, c.g)
  };
  // (a numeral is a unary chain (+ 1 (+ 1 .. 1)), as deep as the number is
  // large: it is proved link by link from the inside, in a loop, so that
  // neither the depth limit below nor the stack bounds the numerals)
  let one_t = env.term_id("ONE");
  let plus_t = env.term_id("BINARY_PLUS");
  let mut chain = vec![t];
  let mut cur = t;
  while let Node::App(h, xs) = cx.node(cur).clone() {
    if h != plus_t || !matches!(cx.node(xs[0]), Node::App(o, ys) if *o == one_t && ys.is_empty()) {
      break;
    }
    cur = xs[1];
    chain.push(cur);
  }
  if chain.len() > 1 && matches!(cx.node(cur), Node::App(o, ys) if *o == one_t && ys.is_empty()) {
    let one = cur;
    let one_p = closed(cx, "INTEGERP_1", &[])?;
    let mut p = one_p;
    for &outer in chain.iter().rev().skip(1) {
      let Node::App(_, xs) = cx.node(outer).clone() else { unreachable!() };
      let ax = closed(cx, "INTEGERP_PLUS", &[("a", one), ("b", xs[1])])?;
      let both = env.use_thm(cx, "AND_i", &[one_p, p], &[], None)?;
      p = env.use_thm(cx, "IMPLIES_mp", &[ax, both], &[], None)?;
    }
    return Ok(Some(p));
  }
  if depth > 30 {
    return Ok(None);
  }
  let Node::App(h, xs) = cx.node(t).clone() else { return Ok(None) };
  match env.terms[h as usize].name.as_str() {
    "ZERO" => Ok(Some(closed(cx, "INTEGERP_0", &[])?)),
    "ONE" => Ok(Some(closed(cx, "INTEGERP_1", &[])?)),
    n @ ("BINARY_PLUS" | "BINARY_STAR") => {
      let Some(p) = int_proof(k, cx, c, xs[0], depth + 1)? else { return Ok(None) };
      let Some(q) = int_proof(k, cx, c, xs[1], depth + 1)? else { return Ok(None) };
      let ax = closed(cx, if n == "BINARY_PLUS" { "INTEGERP_PLUS" } else { "INTEGERP_STAR" }, &[("a", xs[0]), ("b", xs[1])])?;
      let both = env.use_thm(cx, "AND_i", &[p, q], &[], None)?;
      Ok(Some(env.use_thm(cx, "IMPLIES_mp", &[ax, both], &[], None)?))
    }
    "UNARY_MINUS" => {
      let Some(p) = int_proof(k, cx, c, xs[0], depth + 1)? else { return Ok(None) };
      let ax = closed(cx, "INTEGERP_MINUS", &[("a", xs[0])])?;
      Ok(Some(env.use_thm(cx, "IMPLIES_mp", &[ax, p], &[], None)?))
    }
    "ACL2_COUNT" => Ok(Some(closed(cx, "INTEGERP_ACL2_COUNT", &[("a", xs[0])])?)),
    _ => match k.rule_about(cx, c, t)? {
      Some((p, concl)) if matches!(cx.node(concl), Node::App(h, _) if *h == env.term_id("AND")) => Ok(Some(k.and_parts(cx, c, p, concl)?.0)),
      Some((p, _)) => Ok(Some(p)),
      None => Ok(None),
    },
  }
}

/// The hypotheses of a theorem (interface laws) at a substitution, each
/// matched against a law of the current theorem (which binds its bound
/// variables): their proofs, or None if some law is not among them.
pub fn law_proofs(env: &crate::kernel::Env, cx: &mut Ctx, thm: u32, sub: &mut Vec<Option<E>>, laws: &[(E, P)]) -> KResult<Option<Vec<P>>> {
  let hyps = env.thms[thm as usize].hyps.clone();
  let mut out = vec![];
  'h: for h in &hyps {
    for &(stmt, p) in laws {
      let mut s2 = sub.clone();
      if cx.match_tmpl(h, stmt, &mut s2) {
        *sub = s2;
        out.push(p);
        continue 'h;
      }
    }
    return Ok(None);
  }
  Ok(Some(out))
}

/// The bound variables a substitution leaves open (a theorem's binder of
/// function terms, unused here): dummies.
pub fn fill_bound(env: &crate::kernel::Env, cx: &mut Ctx, thm: u32, sub: &mut [Option<E>]) {
  let obj = env.sort_id("obj");
  let th = &env.thms[thm as usize];
  for (i, a) in th.args.iter().enumerate() {
    if a.bound && sub[i].is_none() {
      sub[i] = Some(match th.lam_var(i) {
        Some(d) => cx.lam_filler(d, obj),
        None => cx.filler(i, obj),
      });
    }
  }
}

/// Match a rule's pattern, then its laws: the substitution, None at the
/// variables the pattern does not bind (a rule's free variables, R3).
fn match_partial(env: &crate::kernel::Env, cx: &mut Ctx, thm: u32, pat: &Tmpl, e: E, laws: &[(E, P)]) -> KResult<Option<Vec<Option<E>>>> {
  let n = env.thms[thm as usize].args.len();
  let mut sub = vec![None; n];
  if !cx.match_tmpl(pat, e, &mut sub) {
    return Ok(None);
  }
  if law_proofs(env, cx, thm, &mut sub, laws)?.is_none() {
    return Ok(None);
  }
  fill_bound(env, cx, thm, &mut sub);
  Ok(Some(sub))
}

/// Match a rule's pattern, then its laws: the full substitution.
fn match_rule(env: &crate::kernel::Env, cx: &mut Ctx, thm: u32, pat: &Tmpl, e: E, laws: &[(E, P)]) -> KResult<Option<Vec<E>>> {
  Ok(match_partial(env, cx, thm, pat, e, laws)?.and_then(|sub| sub.into_iter().collect()))
}

/// `use_thm` of a rule's theorem at a full substitution, its laws from the current theorem's.
fn use_rule_thm(env: &crate::kernel::Env, cx: &mut Ctx, thm: u32, sub: &[E], laws: &[(E, P)]) -> KResult<P> {
  let th = &env.thms[thm as usize];
  let mut s2: Vec<Option<E>> = sub.iter().map(|&e| Some(e)).collect();
  let hps = law_proofs(env, cx, thm, &mut s2, laws)?.ok_or_else(|| KernelError("internal: a rule's law is not available".into()))?;
  let pairs: Vec<(String, E)> = th.var_names.iter().cloned().zip(sub.iter().copied()).collect();
  let pairs: Vec<(&str, E)> = pairs.iter().map(|(a, b)| (a.as_str(), *b)).collect();
  env.use_thm(cx, &th.name.clone(), &hps, &pairs, None)
}

impl<'a, 'p> Prover<'a, 'p> {
  pub fn new(lg: &'a mut Logic<'p>) -> Prover<'a, 'p> {
    let mut shell: HashMap<u32, Vec<Shell>> = HashMap::new();
    for n in SHELL_RULES {
      if !lg.env.has_thm(n) {
        continue;
      }
      let id = lg.env.thm_id(n);
      match Shell::of(&lg.env, id) {
        Some(r) => shell.entry(r.head).or_default().push(r),
        None => panic!("internal: built-in rule {n} is not of a table rule's shape"),
      }
    }
    let mut p = Prover { lg, st: ProverState { measure_rules: HashMap::new(), unadmitted: HashMap::new(), shell, rec_defs: HashMap::new(), budget: 200_000, depth: 0, opened: HashMap::new(), last_open: None, quiet: false, refuting: false, settling: false, num_thms: HashMap::new(), bool_thms: HashMap::new(), goal_simp: false, fact_splits: 0, typed: Default::default(), instanced: Default::default(), subtyped: Default::default(), rules: Default::default(), type_rules: vec![], relieving: 0, ancestors: vec![], type_hyp: false, insts: vec![], recent_rules: vec![], recent_rewrites: vec![], open_counts: HashMap::new(), split_count: 0, near: vec![], law_hyps: vec![], law_insts: vec![], splits: vec![], subst_var: vec![], last_stuck: None, stuck_at: None, renames: vec![], pending: vec![], ind_test_calls: vec![], ih_cites: vec![], ih_vars: vec![], arith_failed: Default::default(), relieve_failed: Default::default(), relieve_ok: HashMap::new(), simp_memo: HashMap::new(), simp_gen: 0, wf: Default::default(), held: Default::default(), disabled: Default::default(), expand: vec![], nonrec_tried: Default::default(), walk: Default::default(), leaf_top: None, call_preds: Default::default(), call_types: HashMap::new(), call_types_failed: Default::default() } };
    p.refresh_defs();
    // (division and remainder, when the program uses them: admitted by the prover, as their measure needs proofs)
    let prog = p.lg.prog;
    let exprs: Vec<&crate::elab::Expr> = prog.defs.values().filter_map(|d| d.body.as_ref()).chain(prog.props.values().map(|q| &q.body)).chain(prog.ifaces.values().flat_map(|i| i.props.iter().map(|q| &q.body))).collect();
    for e in exprs {
      let _ = p.ensure_prims(e);
    }
    p
  }

  /// Learn the recursive defs admitted so far (their `_def` equations), and
  /// infer which of them return numbers.
  pub fn refresh_defs(&mut self) {
    let new = self.learn_defs();
    self.subtype_lemmas();
    crate::typing::nonrec_rules(self);
    crate::typing::fun_instance_rules(self);
    if new.is_empty() {
      return;
    }
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    for t in new {
      self.infer_num(t);
      self.infer_bool(t);
      crate::typing::rec_rule(self, t);
      self.infer_size(t);
    }
    (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
  }

  /// For a type's predicate at some arguments and at type variables (the
  /// predicate a generic def's parameters have): the lemma `(p_c x) -> (p_g x)`,
  /// by induction following `p_c`, as a type rule.
  fn subtype_lemmas(&mut self) {
    let preds = self.lg.st.pred_types.clone();
    for (tg, ig) in &preds {
      let crate::types::Ty::Con(n, ga) = tg else { continue };
      if ga.is_empty() || !ga.iter().all(|a| matches!(a, crate::types::Ty::Tv(_))) {
        continue;
      }
      for (tc, ic) in &preds {
        if ic == ig || !matches!(tc, crate::types::Ty::Con(m, _) if m == n) || !self.st.subtyped.insert((*ic, *ig)) {
          continue;
        }
        if !self.st.rec_defs.contains_key(ic) || !self.lg.st.measured.contains_key(ic) {
          continue;
        }
        let obj = self.lg.obj();
        let mut cx = Ctx::new(&self.lg.env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
        let snap = self.lg.env.snapshot();
        let r = (|| -> KResult<Option<u32>> {
          let x = cx.var(0);
          let pc = cx.app(&self.lg.env, *ic, &[x])?;
          let pg = cx.app(&self.lg.env, *ig, &[x])?;
          let goal = cx.app_n(&self.lg.env, "IMPLIES", &[pc, pg])?;
          let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
          let budget = std::mem::replace(&mut self.st.budget, 50_000);
          let r = self.induct(&mut cx, goal, x, *ic, &[x], 0);
          self.st.budget = budget;
          (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
          match r? {
            Ok(p) => {
              let name = format!("{}_sub_{}", self.lg.env.terms[*ic as usize].name, self.lg.env.terms[*ig as usize].name);
              Ok(Some(self.lg.env.add_thm(&name, &mut cx, p, false)?))
            }
            Err(_) => Ok(None),
          }
        })();
        match r {
          Ok(Some(id)) => {
            if let Some(rule) = rule_of(&self.lg.env, id, "subtype") {
              self.st.type_rules.push(rule);
            }
          }
          r => {
            if std::env::var("PROVABLE_DEBUG").is_ok() {
              eprintln!("[subtype] {} -> {}: {:?}", self.lg.env.terms[*ic as usize].name, self.lg.env.terms[*ig as usize].name, r.err().map(|e| e.0));
            }
            self.restore_env(snap)
          }
        }
      }
    }
  }

  /// Admit a Provable Lisp def (and what it calls): structurally, else with one of
  /// its Nat parameters as the measure (the obligations proved here).
  pub fn admit(&mut self, name: &str) -> KResult<crate::logic::DefInfo> {
    if let Some(i) = self.lg.st.defs.get(name) {
      return Ok(i.clone());
    }
    if let Some(m) = self.st.unadmitted.get(name) {
      return kerr(m.clone());
    }
    let d = self.lg.prog.defs.get(name).ok_or_else(|| KernelError(format!("unknown def {name}")))?;
    for c in callees(d) {
      self.admit(&c)?;
    }
    let r = if d.measure.is_some() && !d.group.is_empty() {
      let group = d.group.clone();
      self.admit_group_expr(&group).map(|_| self.lg.st.defs[name].clone())
    } else if d.measure.is_some() && d.self_calls > 0 {
      self.admit_expr(name)
    } else {
      match self.lg.admit(name) {
        Ok(i) => Ok(i),
        Err(e) if e.0.contains("does not shrink") && d.group.is_empty() => match self.admit_nat(name)? {
          Some(i) => Ok(i),
          None => Err(e),
        },
        Err(e) => Err(e),
      }
    };
    if let Err(e) = &r {
      if is_termination_failure(&e.0) {
        self.st.unadmitted.insert(name.into(), e.0.clone());
      }
    }
    self.refresh_defs();
    r
  }

  /// A def with its own `:measure`: each obligation by the closing step, with
  /// the lemmas cited in the obligations' defproof as rules.
  fn admit_expr(&mut self, name: &str) -> KResult<crate::logic::DefInfo> {
    use crate::logic::Measure;
    let rules = self.st.measure_rules.get(name).cloned().unwrap_or_default();
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let saved_held = (std::mem::take(&mut self.st.held), std::mem::take(&mut self.st.disabled));
    self.set_rules(rules);
    let budget = std::mem::replace(&mut self.st.budget, 100_000);
    let cp = self.lg.checkpoint();
    let r = (|| -> KResult<crate::logic::DefInfo> {
      let meas = Measure::Expr { def: name.into(), thms: vec![] };
      let (mut cx, stmts) = self.lg.measure_obligations(name, &meas)?;
      let tru = cx.app_n(&self.lg.env, "tru", &[])?;
      let c0 = Context::of(&self.lg.env, &mut cx, tru)?;
      let mut ids = vec![];
      for (j, st) in stmts.into_iter().enumerate() {
        match self.prove(&mut cx, &c0, st)? {
          Ok(p) => {
            let p = self.lg.env.use_thm(&mut cx, "trud", &[p], &[], None)?;
            ids.push(self.lg.env.add_thm(&format!("c_{}_measure_{}", crate::logic::mangle(name), j + 1), &mut cx, p, false)?);
          }
          Err(g) => {
            if std::env::var("PROVABLE_DEBUG").is_ok() {
              eprintln!("[admit_expr] obligation {} stuck at {}", j + 1, self.lg.env.show(&cx, g));
            }
            return kerr(format!("{name}: could not prove measure obligation {} ({name}.measure.{})", j + 1, j + 1));
          }
        }
      }
      self.lg.admit_measured(name, Measure::Expr { def: name.into(), thms: ids })
    })();
    if r.is_err() {
      self.lg.rollback(cp);
    }
    self.st.budget = budget;
    (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
    (self.st.held, self.st.disabled) = saved_held;
    r
  }

  /// A mutual group whose members have their own `:measure`s (ADR 0006
  /// 3.4): its obligations, one per call of a member, proved as a def's
  /// (the lemmas cited in the members' measure defproofs as rules), then
  /// the group admitted by its flag function with the members' measures.
  fn admit_group_expr(&mut self, names: &[crate::syntax::Sym]) -> KResult<()> {
    if names.iter().all(|n| self.lg.st.defs.contains_key(&**n)) {
      return Ok(());
    }
    for n in names {
      for c in callees(&self.lg.prog.defs[&**n]) {
        self.admit(&c)?;
      }
    }
    let mut rules = vec![];
    for n in names {
      rules.extend(self.st.measure_rules.get(&**n).cloned().unwrap_or_default());
    }
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let saved_held = (std::mem::take(&mut self.st.held), std::mem::take(&mut self.st.disabled));
    self.set_rules(rules);
    let budget = std::mem::replace(&mut self.st.budget, 100_000);
    let cp = self.lg.checkpoint();
    let first = names[0].clone();
    let r = (|| -> KResult<()> {
      let (mut cx, stmts) = self.lg.group_obligations(names)?;
      let tru = cx.app_n(&self.lg.env, "tru", &[])?;
      let c0 = Context::of(&self.lg.env, &mut cx, tru)?;
      let mut ids = vec![];
      for (j, st) in stmts.into_iter().enumerate() {
        match self.prove(&mut cx, &c0, st)? {
          Ok(p) => {
            let p = self.lg.env.use_thm(&mut cx, "trud", &[p], &[], None)?;
            ids.push(self.lg.env.add_thm(&format!("c_{}_gmeasure_{}", crate::logic::mangle(&first), j + 1), &mut cx, p, false)?);
          }
          Err(g) => {
            if std::env::var("PROVABLE_DEBUG").is_ok() {
              eprintln!("[admit_group_expr] obligation {} stuck at {}", j + 1, self.lg.env.show(&cx, g));
            }
            return kerr(format!("{first}: could not prove measure obligation {} of the mutual group", j + 1));
          }
        }
      }
      self.lg.admit_group_measured(names, ids)
    })();
    if r.is_err() {
      self.lg.rollback(cp);
    }
    self.st.budget = budget;
    (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
    (self.st.held, self.st.disabled) = saved_held;
    if let Err(e) = &r {
      for n in names {
        self.st.unadmitted.insert(n.to_string(), e.0.clone());
      }
    }
    r
  }

  /// Nat division or remainder (`/`, `%`), admitted on first use: by the
  /// measure `(nfix a)`, its obligation proved by the closing step.
  pub fn ensure_div(&mut self, div: bool) -> KResult<()> {
    use crate::logic::{Logic, Measure};
    let key = if div { "%nat-div" } else { "%nat-mod" };
    if self.lg.st.divs.contains_key(&div) {
      return Ok(());
    }
    let mname = if div { "c_nat_div" } else { "c_nat_mod" };
    let params: Vec<crate::syntax::Sym> = vec!["a".into(), "b".into()];
    let body = Logic::div_body(div);
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let budget = std::mem::replace(&mut self.st.budget, 50_000);
    let cp = self.lg.checkpoint();
    let r = (|| -> KResult<crate::logic::DefInfo> {
      let (mut cx, stmts) = self.lg.measure_obligations_of(key, &params, &[true, true], &body, &Measure::Nat { k: 0, thms: vec![] })?;
      let tru = cx.app_n(&self.lg.env, "tru", &[])?;
      let c0 = Context::of(&self.lg.env, &mut cx, tru)?;
      let mut ids = vec![];
      for (j, st) in stmts.into_iter().enumerate() {
        match self.prove(&mut cx, &c0, st)? {
          Ok(p) => {
            let p = self.lg.env.use_thm(&mut cx, "trud", &[p], &[], None)?;
            ids.push(self.lg.env.add_thm(&format!("{mname}_m_{}", j + 1), &mut cx, p, false)?);
          }
          Err(g) => return kerr(format!("internal: {mname}'s measure obligation is stuck at {}", self.lg.env.show(&cx, g))),
        }
      }
      self.lg.admit_measured_of(key, mname, &params, &body, Measure::Nat { k: 0, thms: ids })
    })();
    self.st.budget = budget;
    (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
    match r {
      Ok(info) => {
        self.lg.st.divs.insert(div, info.term);
        self.refresh_defs();
        Ok(())
      }
      Err(e) => {
        self.lg.rollback(cp);
        Err(e)
      }
    }
  }

  /// Admit what an expression's `/` and `%` need.
  pub fn ensure_prims(&mut self, e: &crate::elab::Expr) -> KResult<()> {
    let mut ops = (false, false);
    crate::elab::walk(e, &mut |y| {
      if let crate::elab::ExprK::Prim { op, .. } = &y.k {
        match op {
          crate::elab::Prim::Div => ops.0 = true,
          crate::elab::Prim::Mod => ops.1 = true,
          _ => {}
        }
      }
    });
    if ops.0 {
      self.ensure_div(true)?;
    }
    if ops.1 {
      self.ensure_div(false)?;
    }
    Ok(())
  }

  /// A def recursing on a Nat parameter (counting down): the measure
  /// `(nfix n)`, each call's decrease proved by the closing step.
  fn admit_nat(&mut self, name: &str) -> KResult<Option<crate::logic::DefInfo>> {
    let d = &self.lg.prog.defs[name];
    let nats: Vec<usize> = d.params.iter().filter(|p| !p.ty.is_template()).enumerate().filter(|(_, p)| matches!(&p.ty, crate::types::Ty::Con(t, a) if a.is_empty() && &**t == "Nat")).map(|(i, _)| i).collect();
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.subst_var), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let budget = std::mem::replace(&mut self.st.budget, 50_000);
    let mut out = None;
    for k in nats {
      let cp = self.lg.checkpoint();
      let r = (|| -> KResult<Option<crate::logic::DefInfo>> {
        let (mut cx, stmts) = self.lg.measure_obligations(name, &crate::logic::Measure::Nat { k, thms: vec![] })?;
        let tru = cx.app_n(&self.lg.env, "tru", &[])?;
        let c0 = Context::of(&self.lg.env, &mut cx, tru)?;
        let mut ids = vec![];
        for (j, st) in stmts.into_iter().enumerate() {
          match self.prove(&mut cx, &c0, st)? {
            Ok(p) => {
              let p = self.lg.env.use_thm(&mut cx, "trud", &[p], &[], None)?;
              ids.push(self.lg.env.add_thm(&format!("c_{}_m{}_{}", crate::logic::mangle(name), k, j + 1), &mut cx, p, false)?);
            }
            Err(g) => {
              if std::env::var("PROVABLE_DEBUG").is_ok() {
                eprintln!("[admit_nat] obligation {} stuck at {}", j + 1, self.lg.env.show(&cx, g));
              }
              return Ok(None);
            }
          }
        }
        Ok(Some(self.lg.admit_measured(name, crate::logic::Measure::Nat { k, thms: ids })?))
      })();
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        eprintln!("[admit_nat] {name} on {k}: {:?}", r.as_ref().map(|o| o.is_some()));
      }
      match r {
        Ok(Some(i)) => {
          out = Some(i);
          break;
        }
        _ => self.lg.rollback(cp),
      }
    }
    self.st.budget = budget;
    (self.st.rules, self.st.insts, self.st.splits, self.st.subst_var, self.st.pending, self.st.ih_cites) = saved;
    Ok(out)
  }

  /// Set the cited rules, and hold the non-recursive defs inside their left sides.
  pub fn set_rules(&mut self, rules: Vec<Rule>) {
    let mut held = std::collections::HashSet::new();
    for r in &rules {
      held.extend(crate::rules::nonrec_defs_in_lhs(&self.lg.env, r, |h| self.st.rec_defs.contains_key(&h)));
    }
    self.set_global_rules(rules);
    self.st.held = held;
  }

  /// Set the rules of a waterfall proof: nothing is held (as ACL2, an enabled
  /// non-recursive def opens before a rule about it can match; W002 says so).
  pub fn set_global_rules(&mut self, rules: Vec<Rule>) {
    self.st.simp_gen += 1;
    self.st.held.clear();
    self.st.rules = rules.into();
  }

  /// Register the recursive defs admitted since the last call; the new ones.
  fn learn_defs(&mut self) -> Vec<u32> {
    let mut new = vec![];
    for (i, t) in self.lg.env.terms.iter().enumerate() {
      if self.st.rec_defs.contains_key(&(i as u32)) {
        continue;
      }
      let d = format!("{}_def", t.name);
      if self.lg.env.has_thm(&d) {
        self.st.rec_defs.insert(i as u32, self.lg.env.thm_id(&d));
        new.push(i as u32);
      }
    }
    new
  }

  /// For a recursive def returning Bool: `holds (BOOLEANP (f x ..))` by
  /// induction following `f`, as `f x .. = T \/ f x .. = NIL` (so that a call
  /// known to hold is `T`).
  fn infer_bool(&mut self, f: u32) {
    let Some(cname) = self.lg.st.defs.iter().find(|(_, d)| d.term == f).map(|(n, _)| n.clone()) else { return };
    if !self.lg.prog.defs[&cname].ret.is_con("Bool") || self.st.bool_thms.contains_key(&f) {
      return;
    }
    if let Some(g) = self.lg.st.groups.get(&f).cloned() {
      return self.infer_bool_group(&g);
    }
    let Some(&def_thm) = self.st.rec_defs.get(&f) else { return };
    let names = self.lg.env.thms[def_thm as usize].var_names[..self.lg.env.thms[def_thm as usize].nfree()].to_vec();
    let vars: Vec<crate::kernel::VarInfo> = names.iter().enumerate().map(|(i, n)| crate::kernel::VarInfo { name: n.clone(), sort: self.lg.env.thms[def_thm as usize].args[i].sort, bound: false }).collect();
    let mut cx = Ctx::new(&self.lg.env, vars);
    let snap = self.lg.env.snapshot();
    let saved_budget = std::mem::replace(&mut self.st.budget, 20_000);
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let r = (|| -> KResult<bool> {
      let args: Vec<E> = (0..names.len()).map(|i| cx.var(i)).collect();
      let call = cx.app(&self.lg.env, f, &args)?;
      let goal = cx.app_n(&self.lg.env, "BOOLEANP", &[call])?;
      match self.induct_def(&mut cx, goal, f, &args)? {
        Ok(p) => {
          let env = &self.lg.env;
          let p = env.use_thm(&mut cx, "booleanp_bool", &[p], &[], None)?;
          let name = format!("{}_bool", env.terms[f as usize].name);
          let id = self.lg.env.add_thm(&name, &mut cx, p, false)?;
          self.st.bool_thms.insert(f, id);
          Ok(true)
        }
        Err(s) => {
          if std::env::var("PROVABLE_DEBUG").is_ok() {
            eprintln!("[infer_bool] {cname} stuck at {}", self.lg.env.show(&cx, s));
          }
          Ok(false)
        }
      }
    })();
    (self.st.rules, self.st.insts, self.st.splits, self.st.pending, self.st.ih_cites) = saved;
    self.st.budget = saved_budget;
    if !matches!(r, Ok(true)) {
      self.restore_env(snap);
    }
  }

  /// The Bool lemmas of the Bool defs of a mutual group, by one group
  /// induction (`induct_group`); once per group.
  fn infer_bool_group(&mut self, group: &[u32]) {
    if !self.st.typed.insert(u32::MAX - group[0]) {
      return;
    }
    let mut ms: Vec<(u32, String, Vec<crate::kernel::VarInfo>)> = vec![];
    let mut all: Vec<crate::kernel::VarInfo> = vec![];
    for &g in group {
      let Some(cname) = self.lg.st.defs.iter().find(|(_, d)| d.term == g).map(|(n, _)| n.clone()) else { continue };
      if !self.lg.prog.defs[&cname].ret.is_con("Bool") || self.st.bool_thms.contains_key(&g) {
        continue;
      }
      let Some(&def_thm) = self.st.rec_defs.get(&g) else { return };
      let th = &self.lg.env.thms[def_thm as usize];
      let vars: Vec<crate::kernel::VarInfo> = th.var_names[..th.nfree()].iter().zip(&th.args).map(|(n, a)| crate::kernel::VarInfo { name: n.clone(), sort: a.sort, bound: false }).collect();
      for v in &vars {
        if !all.iter().any(|w| w.name == v.name) {
          all.push(v.clone());
        }
      }
      ms.push((g, format!("{}_boolp", self.lg.env.terms[g as usize].name), vars));
    }
    if ms.is_empty() {
      return;
    }
    let mut cx = Ctx::new(&self.lg.env, all);
    let snap = self.lg.env.snapshot();
    let saved_budget = std::mem::replace(&mut self.st.budget, 20_000 * ms.len());
    let saved = (std::mem::take(&mut self.st.rules), std::mem::take(&mut self.st.insts), std::mem::take(&mut self.st.splits), std::mem::take(&mut self.st.pending), std::mem::take(&mut self.st.ih_cites));
    let r = (|| -> KResult<bool> {
      let mut members = vec![];
      for (g, _, vars) in &ms {
        let args: Vec<E> = vars.iter().map(|v| cx.var_named(&v.name).unwrap()).collect();
        let call = cx.app(&self.lg.env, *g, &args)?;
        let goal = cx.app_n(&self.lg.env, "BOOLEANP", &[call])?;
        members.push((goal, *g, args));
      }
      let pfs = match self.induct_group(&mut cx, &members, &[])? {
        Ok(p) => p,
        Err(st) => {
          if std::env::var("PROVABLE_DEBUG").is_ok() {
            eprintln!("[infer_bool] group stuck at {}", self.lg.env.show(&cx, st));
          }
          return Ok(false);
        }
      };
      let named: Vec<(String, Vec<crate::kernel::VarInfo>)> = ms.iter().map(|(_, n, v)| (n.clone(), v.clone())).collect();
      let gname = format!("{}_g", ms[0].1);
      let ids = self.split_theorems(&gname, &mut cx, &pfs, &named)?;
      for ((g, _, vars), id) in ms.iter().zip(ids) {
        let env = &self.lg.env;
        let mut c2 = Ctx::new(env, vars.clone());
        let sub: Vec<(String, E)> = vars.iter().enumerate().map(|(i, v)| (v.name.clone(), c2.var(i))).collect();
        let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
        let q = env.use_thm(&mut c2, &env.thms[id as usize].name.clone(), &[], &sub, None)?;
        let q = env.use_thm(&mut c2, "booleanp_bool", &[q], &[], None)?;
        let name = format!("{}_bool", env.terms[*g as usize].name);
        let bid = self.lg.env.add_thm(&name, &mut c2, q, false)?;
        self.st.bool_thms.insert(*g, bid);
      }
      Ok(true)
    })();
    (self.st.rules, self.st.insts, self.st.splits, self.st.pending, self.st.ih_cites) = saved;
    self.st.budget = saved_budget;
    if !matches!(r, Ok(true)) {
      if let Err(e) = &r {
        if std::env::var("PROVABLE_DEBUG").is_ok() {
          eprintln!("[infer_bool] group: {}", e.0);
        }
      }
      self.restore_env(snap);
    }
  }

  /// For a size function (`z_<key>`): that its values are Nats, by induction.
  pub(crate) fn infer_size(&mut self, f: u32) {
    let fname = self.lg.env.terms[f as usize].name.clone();
    if !fname.starts_with("z_") && fname != "c_nat_div" && fname != "c_nat_mod" {
      return;
    }
    let Some(&def_thm) = self.st.rec_defs.get(&f) else { return };
    if self.lg.env.has_thm(&format!("{fname}_type")) {
      return;
    }
    let names = self.lg.env.thms[def_thm as usize].var_names[..self.lg.env.thms[def_thm as usize].nfree()].to_vec();
    let vars: Vec<crate::kernel::VarInfo> = names.iter().enumerate().map(|(i, n)| crate::kernel::VarInfo { name: n.clone(), sort: self.lg.env.thms[def_thm as usize].args[i].sort, bound: false }).collect();
    let mut cx = Ctx::new(&self.lg.env, vars);
    let args: Vec<E> = (0..names.len()).map(|i| cx.var(i)).collect();
    let goal = (|| -> KResult<Option<E>> {
      let call = cx.app(&self.lg.env, f, &args)?;
      self.lg.type_hyp(&mut cx, &crate::types::nat(), call)
    })();
    let Ok(Some(goal)) = goal else { return };
    let snap = self.lg.env.snapshot();
    let saved = self.isolate();
    self.st.budget = 50_000;
    self.infer_size_attempt(f, &fname, &mut cx, &args, goal, snap);
    self.unisolate(saved);
  }

  /// The state of the proof in progress, taken away so that a lemma (a type
  /// lemma, proved on demand) is proved on its own; `unisolate` puts it back.
  pub(crate) fn isolate(&mut self) -> Isolated {
    self.st.simp_gen += 1;
    Isolated {
      rules: std::mem::take(&mut self.st.rules),
      insts: std::mem::take(&mut self.st.insts),
      splits: std::mem::take(&mut self.st.splits),
      subst_var: std::mem::take(&mut self.st.subst_var),
      pending: std::mem::take(&mut self.st.pending),
      ih_cites: std::mem::take(&mut self.st.ih_cites),
      law_insts: std::mem::take(&mut self.st.law_insts),
      opened: std::mem::take(&mut self.st.opened),
      relieving: std::mem::replace(&mut self.st.relieving, 0),
      ancestors: std::mem::take(&mut self.st.ancestors),
      type_hyp: std::mem::replace(&mut self.st.type_hyp, false),
      depth: std::mem::replace(&mut self.st.depth, 0),
      fact_splits: std::mem::replace(&mut self.st.fact_splits, 0),
      goal_simp: std::mem::replace(&mut self.st.goal_simp, false),
      stuck_at: self.st.stuck_at.take(),
      last_stuck: self.st.last_stuck.take(),
      near: std::mem::take(&mut self.st.near),
      recent_rules: std::mem::take(&mut self.st.recent_rules),
      budget: self.st.budget,
      held: std::mem::take(&mut self.st.held),
      disabled: std::mem::take(&mut self.st.disabled),
      quiet: std::mem::replace(&mut self.st.quiet, false),
    }
  }

  pub(crate) fn unisolate(&mut self, s: Isolated) {
    self.st.simp_gen += 1;
    self.st.rules = s.rules;
    self.st.insts = s.insts;
    self.st.splits = s.splits;
    self.st.subst_var = s.subst_var;
    self.st.pending = s.pending;
    self.st.ih_cites = s.ih_cites;
    self.st.law_insts = s.law_insts;
    self.st.opened = s.opened;
    self.st.relieving = s.relieving;
    self.st.ancestors = s.ancestors;
    self.st.type_hyp = s.type_hyp;
    self.st.depth = s.depth;
    self.st.fact_splits = s.fact_splits;
    self.st.goal_simp = s.goal_simp;
    self.st.stuck_at = s.stuck_at;
    self.st.last_stuck = s.last_stuck;
    self.st.near = s.near;
    self.st.recent_rules = s.recent_rules;
    self.st.budget = s.budget;
    self.st.held = s.held;
    self.st.disabled = s.disabled;
    self.st.quiet = s.quiet;
  }

  /// Undo the theorems added since `snap`, and forget the lemmas among them
  /// (type rules, Bool and number lemmas, instances), so that nothing refers
  /// to a theorem that is gone.
  pub(crate) fn restore_env(&mut self, snap: (usize, usize, usize)) {
    self.lg.restore(snap);
    let n = snap.1 as u32;
    self.st.rec_defs.retain(|t, th| (*t as usize) < snap.0 && *th < n);
    self.st.type_rules.retain(|r| r.thm < n);
    self.st.bool_thms.retain(|_, t| *t < n);
    self.st.num_thms.retain(|_, t| *t < n);
    self.st.instanced.retain(|_, t| t.is_none_or(|t| t < n));
  }

  /// Prove a size function's lemma by induction; whether it was.
  fn infer_size_attempt(&mut self, f: u32, cname: &str, cx: &mut Ctx, args: &[E], goal: E, snap: (usize, usize, usize)) -> bool {
    let r = (|| -> KResult<Option<u32>> {
      match self.induct_def(cx, goal, f, args)? {
        Ok(p) => {
          let name = format!("{}_type", self.lg.env.terms[f as usize].name);
          Ok(Some(self.lg.env.add_thm(&name, cx, p, false)?))
        }
        Err(s) => {
          if std::env::var("PROVABLE_DEBUG").is_ok() {
            eprintln!("[infer_size] {} stuck at {}", self.lg.env.terms[f as usize].name, self.lg.env.show(cx, s));
          }
          Ok(None)
        }
      }
    })();
    match r {
      Ok(Some(id)) => {
        let rule = rule_of(&self.lg.env, id, &format!("{cname}-type"));
        if std::env::var("PROVABLE_DEBUG").is_ok() {
          eprintln!("[infer_size] {cname}: proved (rule {})", rule.is_some());
        }
        if let Some(rule) = rule {
          self.st.type_rules.push(rule);
        }
        true
      }
      r => {
        if let Err(e) = r {
          if std::env::var("PROVABLE_DEBUG").is_ok() {
            eprintln!("[infer_size] {}: {}", self.lg.env.terms[f as usize].name, e.0);
          }
        }
        self.restore_env(snap);
        false
      }
    }
  }

  /// `G -> holds c` by the rule at the substitution `sub`, its conditions relieved; or None.
  fn apply_rule(&mut self, cx: &mut Ctx, c: &Context, r: &Rule, sub: &[E]) -> KResult<Option<P>> {
    if self.st.relieving > 4 {
      return Ok(None);
    }
    let th = &self.lg.env.thms[r.thm as usize];
    let pairs: Vec<(String, E)> = th.var_names.iter().cloned().zip(sub.iter().copied()).collect();
    let pairs: Vec<(&str, E)> = pairs.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let mut hps = vec![];
    // (a cited rule tried at the top level: a condition it fails at is a near-miss)
    let cited = self.st.relieving == 0 && self.st.rules.iter().any(|x| x.thm == r.thm);
    for (k, h) in r.hyps.iter().enumerate() {
      let hi = cx.inst(&self.lg.env, h, sub, &[])?;
      if let Some(&p) = self.st.relieve_ok.get(&(cx.id, c.g, hi)) {
        hps.push(p);
        continue;
      }
      let key = self.arith_key(cx, c, hi, 2);
      if self.st.relieve_failed.contains(&key) || self.ancestor_loop(cx, hi) {
        if cited {
          self.note_near(cx, r, sub, hi, k)?;
        }
        return Ok(None);
      }
      self.st.relieving += 1;
      self.st.ancestors.push((cx.id, hi));
      let ty = self.st.type_hyp;
      self.st.type_hyp |= r.type_hyps.get(k).copied().unwrap_or(false);
      let saved = self.st.budget;
      let res = self.prove(cx, c, hi);
      self.st.type_hyp = ty;
      self.st.ancestors.pop();
      self.st.relieving -= 1;
      // (remembered also when the ancestors check made it fail, which depends
      // on what is being relieved: retrying such failures costs too many steps)
      if matches!(res, Ok(Err(_))) {
        self.st.relieve_failed.insert(key);
      }
      match res {
        Ok(Ok(p)) => {
          self.st.relieve_ok.insert((cx.id, c.g, hi), p);
          hps.push(p)
        }
        Ok(Err(s)) => {
          if std::env::var("PROVABLE_DEBUG").is_ok() {
            eprintln!("[relieve] {}: {} stuck at {}", r.name, self.lg.env.show(cx, hi), self.lg.env.show(cx, s));
          }
          if cited {
            self.note_near(cx, r, sub, hi, k)?;
          }
          return Ok(None);
        }
        Err(e) if e.0.contains("too many steps") => {
          self.st.budget = saved / 2;
          if cited {
            self.note_near(cx, r, sub, hi, k)?;
          }
          return Ok(None);
        }
        Err(e) => return Err(e),
      }
    }
    let env = &self.lg.env;
    let mut p = use_rule_thm(env, cx, r.thm, sub, &self.st.law_hyps)?;
    let _ = &pairs;
    p = pf::a1i(env, cx, p, c.g)?;
    for hp in hps {
      p = env.use_thm(cx, "IMPLIES_mp", &[p, hp], &[], None)?;
    }
    Ok(Some(p))
  }

  /// `G -> holds c` by the rule at the substitution `sub`, which leaves the
  /// rule's free variables unbound (None): ACL2's free-variable matching (R3).
  /// Each binding that matching the hypotheses against the facts gives is
  /// tried in turn, the first whose conditions are relieved wins. The proof
  /// and the full substitution; or None.
  fn apply_rule_free(&mut self, cx: &mut Ctx, c: &Context, r: &Rule, sub: Vec<Option<E>>) -> KResult<Option<(P, Vec<E>)>> {
    if sub.iter().all(Option::is_some) {
      let sub: Vec<E> = sub.into_iter().map(Option::unwrap).collect();
      return Ok(self.apply_rule(cx, c, r, &sub)?.map(|p| (p, sub)));
    }
    let mut subs = vec![];
    self.free_bindings(cx, c, r, 0, sub, &mut subs);
    for sub in subs {
      if let Some(p) = self.apply_rule(cx, c, r, &sub)? {
        return Ok(Some((p, sub)));
      }
    }
    Ok(None)
  }

  /// The full substitutions that extend `sub` by matching the rule's
  /// hypotheses from the `k`th on (not the variables' types; a conjunction
  /// conjunct by conjunct, in order) against the context's facts: a
  /// hypothesis `h` against a fact `holds h'`, `(NOT h)` against
  /// `~ holds h'`, `(EQUAL a b)` against `a' = b'`. Each fact that matches
  /// the first hypothesis with an unbound variable is a choice; at most
  /// [`FREE_MATCH_LIMIT`] substitutions.
  fn free_bindings(&self, cx: &Ctx, c: &Context, r: &Rule, k: usize, sub: Vec<Option<E>>, out: &mut Vec<Vec<E>>) {
    if out.len() >= FREE_MATCH_LIMIT {
      return;
    }
    if sub.iter().all(Option::is_some) {
      let full: Vec<E> = sub.into_iter().map(Option::unwrap).collect();
      if !out.contains(&full) {
        out.push(full);
      }
      return;
    }
    fn unbound(t: &Tmpl, sub: &[Option<E>]) -> bool {
      match t {
        Tmpl::Var(i) => sub[*i as usize].is_none(),
        Tmpl::Dummy(..) => false,
        Tmpl::App(_, xs) => xs.iter().any(|x| unbound(x, sub)),
      }
    }
    let (if_t, and_t, nil_t) = (self.tid("IF"), self.tid("AND"), self.tid("NIL"));
    // (the conjuncts of `(and a b)`, which is `(IF a b NIL)`, in order)
    fn conjuncts<'t>(t: &'t Tmpl, ids: (u32, u32, u32), out: &mut Vec<&'t Tmpl>) {
      match t {
        Tmpl::App(h, xs) if *h == ids.0 && matches!(&xs[2], Tmpl::App(n, _) if *n == ids.2) => {
          conjuncts(&xs[0], ids, out);
          conjuncts(&xs[1], ids, out);
        }
        Tmpl::App(h, xs) if *h == ids.1 && xs.len() == 2 => {
          conjuncts(&xs[0], ids, out);
          conjuncts(&xs[1], ids, out);
        }
        _ => out.push(t),
      }
    }
    let Some(i) = (k..r.hyps.len()).find(|&i| !r.type_hyps[i] && unbound(&r.hyps[i], &sub)) else { return };
    let mut parts = vec![];
    conjuncts(&r.hyps[i], (if_t, and_t, nil_t), &mut parts);
    let Some(h) = parts.into_iter().find(|h| unbound(h, &sub)) else { return };
    let (holds, not, eq) = (self.tid("holds"), self.tid("not"), self.tid("eq"));
    let (not_t, equal_t) = (self.tid("NOT"), self.tid("EQUAL"));
    for &(f, _) in c.facts.iter() {
      let Node::App(fh, fx) = cx.node(f) else { continue };
      let mut s2 = sub.clone();
      let ok = if *fh == holds {
        cx.match_tmpl(h, fx[0], &mut s2)
      } else if *fh == not {
        match (h, cx.node(fx[0])) {
          (Tmpl::App(n, ys), Node::App(h2, zs)) if *n == not_t && *h2 == holds => cx.match_tmpl(&ys[0], zs[0], &mut s2),
          _ => false,
        }
      } else if *fh == eq {
        match h {
          Tmpl::App(q, ys) if *q == equal_t => cx.match_tmpl(&ys[0], fx[0], &mut s2) && cx.match_tmpl(&ys[1], fx[1], &mut s2),
          _ => false,
        }
      } else {
        false
      };
      // (a match binds every variable of the conjunct, so this ends)
      if ok {
        self.free_bindings(cx, c, r, i, s2, out);
        if out.len() >= FREE_MATCH_LIMIT {
          return;
        }
      }
    }
  }

  /// Whether the cited rules are on: at the top, and while relieving a
  /// condition down to [`BACKCHAIN_LIMIT`] deep (R2).
  fn rules_on(&self) -> bool { self.st.relieving <= BACKCHAIN_LIMIT && !self.st.type_hyp }

  /// ACL2's ancestors check: condition `h` is one being relieved, or has the
  /// head of one and is not smaller than it in the loop-stopper's order (the
  /// rule would relieve its condition by a larger instance of it, and so on).
  fn ancestor_loop(&self, cx: &Ctx, h: E) -> bool {
    let head = |e: E| match cx.node(e) {
      Node::App(t, _) => Some(*t),
      _ => None,
    };
    self.st.ancestors.iter().any(|&(id, a)| id == cx.id && (a == h || (head(a).is_some() && head(a) == head(h) && !crate::rules::term_lt(cx, h, a))))
  }

  fn note_near(&mut self, cx: &mut Ctx, r: &Rule, sub: &[E], needs: E, k: usize) -> KResult<()> {
    if self.st.near.len() >= 2000 {
      return Ok(());
    }
    let lhs = match &r.eq {
      Some((l, _)) => l.clone(),
      None => r.concl.clone(),
    };
    let at = cx.inst(&self.lg.env, &lhs, sub, &[])?;
    let id = cx.id;
    match self.st.near.iter_mut().find(|(i, n, a, _, _)| *i == id && *n == r.name && *a == at) {
      Some(x) if k > x.4 => {
        x.3 = needs;
        x.4 = k;
      }
      Some(_) => {}
      None => self.st.near.push((id, r.name.clone(), at, needs, k)),
    }
    Ok(())
  }

  /// `G -> holds a` by a rule whose conclusion is `a` (type lemmas always;
  /// cited rules unless relieving a condition).
  fn by_rule(&mut self, cx: &mut Ctx, c: &Context, a: E) -> KResult<Option<P>> {
    let Node::App(h, args) = cx.node(a).clone() else { return Ok(None) };
    // (a type predicate of a generic def's call: its type lemma at that instance)
    if args.len() == 1 {
      if let Node::App(f, _) = cx.node(args[0]).clone() {
        if self.st.rec_defs.contains_key(&f) && self.lg.st.pred_types.iter().any(|(_, p)| *p == h) && !self.st.instanced.contains_key(&(f, h)) {
          self.st.instanced.insert((f, h), None);
          let id = crate::typing::instance_rule(self, f, h);
          self.st.instanced.insert((f, h), id);
        }
      }
    }
    let mut cands: Vec<Rule> = self.st.type_rules.clone();
    if self.rules_on() {
      cands.extend(self.st.rules.with_head(h).cloned());
    }
    for r in cands {
      if r.eq.is_some() || !matches!(&r.concl, Tmpl::App(t, _) if *t == h) {
        continue;
      }
      let Some(sub) = match_partial(&self.lg.env, cx, r.thm, &r.concl, a, &self.st.law_hyps)? else { continue };
      if let Some((p, _)) = self.apply_rule_free(cx, c, &r, sub)? {
        return Ok(Some(p));
      }
    }
    Ok(None)
  }

  /// Prove `holds (ACL2_NUMBERP (f xs))` by induction, when every value `f`'s
  /// equation can return looks numeric (ACL2's type prescriptions).
  fn infer_num(&mut self, f: u32) {
    if !self.st.typed.insert(f) || !self.lg.env.terms[f as usize].name.starts_with("c_") {
      return;
    }
    if !self.lg.st.measured.contains_key(&f) && !self.lg.st.lex.contains_key(&f) && !self.lg.st.explicit.contains_key(&f) {
      return;
    }
    let def_thm = self.st.rec_defs[&f];
    let obj = self.lg.obj();
    let names = self.lg.env.thms[def_thm as usize].var_names[..self.lg.env.thms[def_thm as usize].nfree()].to_vec();
    let vars: Vec<crate::kernel::VarInfo> = names.iter().enumerate().map(|(i, n)| crate::kernel::VarInfo { name: n.clone(), sort: self.lg.env.thms[def_thm as usize].args[i].sort, bound: false }).collect();
    let _ = obj;
    let mut cx = Ctx::new(&self.lg.env, vars);
    let snap = self.lg.env.snapshot();
    let saved_budget = std::mem::replace(&mut self.st.budget, 20_000);
    let r = (|| -> KResult<bool> {
      let args: Vec<E> = (0..names.len()).map(|i| cx.var(i)).collect();
      let call = cx.app(&self.lg.env, f, &args)?;
      let sub: Vec<(&str, E)> = names.iter().map(|n| n.as_str()).zip(args.iter().copied()).collect();
      let q = self.lg.env.use_thm(&mut cx, &self.lg.env.thms[def_thm as usize].name.clone(), &[], &sub, None)?;
      let body = cx.concl_rhs(q, &self.lg.env);
      if !self.num_shaped(&cx, body, f) {
        return Ok(false);
      }
      let goal = cx.app_n(&self.lg.env, "ACL2_NUMBERP", &[call])?;
      match self.induct_def(&mut cx, goal, f, &args)? {
        Ok(p) => {
          let name = format!("{}_num", self.lg.env.terms[f as usize].name);
          let id = self.lg.env.add_thm(&name, &mut cx, p, false)?;
          self.st.num_thms.insert(f, id);
          Ok(true)
        }
        Err(_) => Ok(false),
      }
    })();
    self.st.budget = saved_budget;
    if !matches!(r, Ok(true)) {
      self.restore_env(snap);
    }
  }

  /// Do all the values `e` can return look numeric (calls of `f` counting as numbers)?
  fn num_shaped(&self, cx: &Ctx, e: E, f: u32) -> bool {
    let Node::App(t, xs) = cx.node(e) else { return false };
    let n = self.lg.env.terms[*t as usize].name.as_str();
    match n {
      "IF" => self.num_shaped(cx, xs[1], f) && self.num_shaped(cx, xs[2], f),
      "ZERO" | "ONE" | "BINARY_PLUS" | "BINARY_STAR" | "UNARY_MINUS" | "ACL2_COUNT" => true,
      _ => *t == f || self.st.num_thms.contains_key(t),
    }
  }

  /// `G -> holds (ACL2_NUMBERP t)`: arithmetic, numerals, defs known to return numbers, facts.
  pub fn num_proof(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>> {
    let env = &self.lg.env;
    let g = c.g;
    let Node::App(h, xs) = cx.node(t).clone() else { return self.num_fact(cx, c, t) };
    let n = env.terms[h as usize].name.clone();
    let closed = |cx: &mut Ctx, name: &str, sub: &[(&str, E)]| -> KResult<Option<P>> {
      let p = env.use_thm(cx, name, &[], sub, None)?;
      Ok(Some(pf::a1i(env, cx, p, g)?))
    };
    let eq_t = |cx: &mut Ctx, name: &str, sub: &[(&str, E)]| -> KResult<Option<P>> {
      let p = env.use_thm(cx, name, &[], sub, None)?;
      let p = pf::a1i(env, cx, p, g)?;
      Ok(Some(env.use_thm(cx, "holds_eqT", &[p], &[], None)?))
    };
    match n.as_str() {
      "BINARY_PLUS" => closed(cx, "ACL2_NUMBERP_PLUS", &[("a", xs[0]), ("b", xs[1])]),
      "BINARY_STAR" => closed(cx, "ACL2_NUMBERP_STAR", &[("a", xs[0]), ("b", xs[1])]),
      "UNARY_MINUS" => closed(cx, "ACL2_NUMBERP_MINUS", &[("a", xs[0])]),
      "ZERO" => closed(cx, "num_0", &[]),
      "ONE" => eq_t(cx, "ACL2_NUMBERP_1e", &[]),
      "ACL2_COUNT" => eq_t(cx, "ACL2_NUMBERP_ACL2_COUNTe", &[("a", xs[0])]),
      _ => {
        if let Some(&id) = self.st.num_thms.get(&h) {
          let th = &env.thms[id as usize];
          let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(xs.iter().copied()).collect();
          let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
          return closed(cx, &th.name.clone(), &sub);
        }
        self.num_fact(cx, c, t)
      }
    }
  }

  fn num_fact(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>> {
    let env = &self.lg.env;
    let num = cx.app_n(env, "ACL2_NUMBERP", &[t])?;
    let hn = pf::holds(env, cx, num)?;
    if let Some(p) = c.find(hn) {
      return Ok(Some(p));
    }
    let int = cx.app_n(env, "INTEGERP", &[t])?;
    let hi = pf::holds(env, cx, int)?;
    if let Some(p) = c.find(hi) {
      let r = env.use_thm(cx, "int_rat", &[p], &[], None)?;
      return Ok(Some(env.use_thm(cx, "rat_num", &[r], &[], None)?));
    }
    // a call of a def whose type lemma makes it an integer (a Nat or an
    // Int), so `(FIX (pluses ..))` is `(pluses ..)` (ADR 0006, 3.7)
    if self.tname(cx, t).starts_with("c_") {
      let mut k = Known { env, type_rules: &self.st.type_rules, rules: &[], missed: Default::default(), laws: &self.st.law_hyps };
      if let Some(p) = int_proof(&mut k, cx, c, t, 0)? {
        let r = env.use_thm(cx, "int_rat", &[p], &[], None)?;
        return Ok(Some(env.use_thm(cx, "rat_num", &[r], &[], None)?));
      }
    }
    Ok(None)
  }

  fn tick(&mut self) -> KResult<()> {
    if self.st.budget == 0 {
      return kerr("the proof took too many steps");
    }
    self.st.budget -= 1;
    Ok(())
  }

  pub(crate) fn tid(&self, n: &str) -> u32 { self.lg.env.term_id(n) }
  fn is(&self, cx: &Ctx, e: E, n: &str) -> bool { matches!(cx.node(e), Node::App(t, _) if *t == self.tid(n)) }

  // -------------------------------------------------------------------------
  // contexts

  /// The context with `f` assumed, and what follows from it directly:
  /// the conjuncts of `(IF a b NIL)`, `~ holds x` from `holds (NOT x)`, and an
  /// equation `x = t` for a variable `x` from `holds (EQUAL x t)`.
  pub fn assume(&mut self, cx: &mut Ctx, c: &Context, f: E) -> KResult<Context> {
    let mut c2 = c.extend(&self.lg.env, cx, f)?;
    let p = c2.find(f).unwrap();
    self.saturate(cx, &mut c2, f, p, 0)?;
    self.call_fields(cx, &mut c2, f, 0)?;
    self.call_ctor_rest(cx, &mut c2, f, 0)?;
    Ok(c2)
  }

  fn saturate(&mut self, cx: &mut Ctx, c: &mut Context, f: E, p: P, depth: usize) -> KResult<()> {
    if depth > 64 {
      return Ok(());
    }
    let env = &self.lg.env;
    let Node::App(h, xs) = cx.node(f).clone() else { return Ok(()) };
    let (holds_t, not_t, if_t) = (env.term_id("holds"), env.term_id("not"), env.term_id("IF"));
    // an IF fact whose test is now decided, either way round
    let mut derived = vec![];
    if h == holds_t {
      // f = holds a: the IF facts with test a give their then-branch
      for &(g, q) in c.facts.iter() {
        if let Node::App(gh, gx) = cx.node(g) {
          if *gh == holds_t {
            if let Node::App(it, ix) = cx.node(gx[0]) {
              if *it == if_t && ix[0] == xs[0] {
                derived.push(("IF_mp", q, p));
              }
            }
          }
        }
      }
      // f = holds (IF a b c) with a known either way
      if let Node::App(it, ix) = cx.node(xs[0]).clone() {
        if it == if_t {
          let ha = pf::holds(env, cx, ix[0])?;
          let nha = pf::not(env, cx, ha)?;
          if let Some(q) = c.find(ha) {
            derived.push(("IF_mp", p, q));
          } else if let Some(q) = c.find(nha) {
            derived.push(("IF_nmp", p, q));
          } else if ix[2] == ix[0] {
            // (IF a b a), as (OR a a): a, by cases on it
            let h1 = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", ha)], None)?;
            let h1 = env.use_thm(cx, "exp", &[h1], &[], None)?;
            let pw = env.use_thm(cx, "anwl", &[p], &[("b", nha)], None)?;
            let nr = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", nha)], None)?;
            let h2 = env.use_thm(cx, "IF_nmp", &[pw, nr], &[], None)?;
            let h2 = env.use_thm(cx, "exp", &[h2], &[], None)?;
            let q = env.use_thm(cx, "casesd", &[h1, h2], &[], None)?;
            self.add_fact(cx, c, ha, q, depth + 1)?;
          }
        }
      }
    } else if h == not_t {
      // ~ holds (NOT a), or ~ holds (IF a NIL T): a holds (at any depth:
      // the fact shrinks)
      if let Node::App(hh, hx) = cx.node(xs[0]).clone() {
        if hh == holds_t {
          if let Node::App(nt, nx) = cx.node(hx[0]).clone() {
            let (nil, tru) = (env.term_id("NIL"), env.term_id("T"));
            let is = |cx: &Ctx, e: E, t: u32| matches!(cx.node(e), Node::App(h, _) if *h == t);
            let neg = nt == env.term_id("NOT") || (nt == if_t && is(cx, nx[1], nil) && is(cx, nx[2], tru));
            if neg {
              let na = cx.app_n(env, "NOT", &[nx[0]])?;
              let hn = pf::holds(env, cx, na)?;
              let nhn = pf::not(env, cx, hn)?;
              let target = pf::im(env, cx, c.g, nhn)?;
              let pn = env.conv(cx, target, p);
              let q = env.use_thm(cx, "NOT_nhd", &[pn], &[], None)?;
              let fq = consequent(cx, q);
              self.add_fact(cx, c, fq, q, depth + 1)?;
            } else if nt == if_t && depth < 8 {
              // ~ holds (IF a T c), a negated disjunction: ~ a and ~ c (H24);
              // ~ holds (IF a b T): a and ~ b; and with the test known, the
              // branch it selects fails
              let (a, b, cc) = (nx[0], nx[1], nx[2]);
              let ha = pf::holds(env, cx, a)?;
              let nha = pf::not(env, cx, ha)?;
              let t_id = env.term_id("T");
              let test = if is(cx, b, t_id) {
                let ht = env.use_thm(cx, "holds_T", &[], &[], None)?;
                Some((false, env.use_thm(cx, "IF_nh_b", &[ht, p], &[], None)?))
              } else if is(cx, cc, t_id) {
                let ht = env.use_thm(cx, "holds_T", &[], &[], None)?;
                Some((true, env.use_thm(cx, "IF_nh_c", &[ht, p], &[], None)?))
              } else if let Some(q) = c.find(ha) {
                Some((true, q))
              } else {
                c.find(nha).map(|q| (false, q))
              };
              if let Some((pos, q)) = test {
                let fresh = c.find(consequent(cx, q)).is_none();
                let lemma = if pos { "IF_hd" } else { "IF_nhd" };
                let e = env.use_thm(cx, lemma, &[q], &[("b", b), ("c", cc)], None)?;
                let r = env.use_thm(cx, "nhd_eq", &[e, p], &[], None)?;
                if fresh {
                  let fq = consequent(cx, q);
                  self.add_fact(cx, c, fq, q, depth + 1)?;
                }
                let fr = consequent(cx, r);
                self.add_fact(cx, c, fr, r, depth + 1)?;
              }
            }
          }
        }
      }
      let env = &self.lg.env;
      // a != b with a <= b known (or b <= a): the strict inequality, once
      if let Node::App(hh, hx) = cx.node(xs[0]).clone() {
        if hh == holds_t && depth < 4 {
          if let Node::App(eqt, ab) = cx.node(hx[0]).clone() {
            if eqt == env.term_id("EQUAL") && ab[0] != ab[1] {
              if let Some((lt, q)) = self.strict_from_ne(cx, c, ab[0], ab[1], p)? {
                self.add_fact(cx, c, lt, q, depth + 1)?;
              }
            }
            // (not (= c x)), c a constant: also (not (= x c)), the form the
            // facts about x's shape are looked up in
            if eqt == self.tid("EQUAL") && self.side(cx, ab[0]) == Side::Value && self.orient(cx, ab[0], ab[1]) == Orient::Backward {
              let env = &self.lg.env;
              let es = env.use_thm(cx, "EQUAL_symm", &[], &[("a", ab[0]), ("b", ab[1])], None)?;
              let es = pf::a1i(env, cx, es, c.g)?;
              let q = env.use_thm(cx, "nhd_eq", &[es, p], &[], None)?;
              let fq = consequent(cx, q);
              self.add_fact(cx, c, fq, q, depth + 1)?;
            }
          }
        }
      }
    }
    let env = &self.lg.env;
    if h == not_t {
      // f = ~ holds a: the IF facts with test a give their else-branch; ~ holds (NOT a) gives a
      if let Node::App(hh, hx) = cx.node(xs[0]).clone() {
        if hh == holds_t {
          for &(g, q) in c.facts.iter() {
            if let Node::App(gh, gx) = cx.node(g) {
              if *gh == holds_t {
                if let Node::App(it, ix) = cx.node(gx[0]) {
                  if *it == if_t && ix[0] == hx[0] {
                    derived.push(("IF_nmp", q, p));
                  }
                }
              }
            }
          }
          if let Node::App(nt, nx) = cx.node(hx[0]).clone() {
            if nt == env.term_id("NOT") {
              let _ = nx;
              derived.push(("NOT_nhd", p, p));
            }
          }
        }
      }
    }
    for (lemma, a, b) in derived {
      let env = &self.lg.env;
      let q = if lemma == "NOT_nhd" { env.use_thm(cx, lemma, &[a], &[], None)? } else { env.use_thm(cx, lemma, &[a, b], &[], None)? };
      let fq = consequent(cx, q);
      self.add_fact(cx, c, fq, q, depth)?;
    }
    let env = &self.lg.env;
    if h == env.term_id("eq") {
      return self.cons_facts(cx, c, xs[0], xs[1], p, depth);
    }
    if h == env.term_id("holds") {
      // (AND a b), (OR a b), (IMPLIES a b) facts as the IFs they are
      if let Node::App(t, ys) = cx.node(xs[0]).clone() {
        let tn = env.terms[t as usize].name.as_str();
        if matches!(tn, "AND" | "OR" | "IMPLIES") {
          let (tru, nil) = (cx.app_n(env, "T", &[])?, cx.app_n(env, "NIL", &[])?);
          let ite = match tn {
            "AND" => cx.app_n(env, "IF", &[ys[0], ys[1], nil])?,
            "OR" => cx.app_n(env, "IF", &[ys[0], ys[0], ys[1]])?,
            _ => {
              let inner = cx.app_n(env, "IF", &[ys[1], tru, nil])?;
              cx.app_n(env, "IF", &[ys[0], inner, tru])?
            }
          };
          let hi = pf::holds(env, cx, ite)?;
          let target = pf::im(env, cx, c.g, hi)?;
          let q = env.conv(cx, target, p);
          return self.add_fact(cx, c, hi, q, depth);
        }
      }
      let env = &self.lg.env;
      let x = xs[0];
      if let Node::App(t, ys) = cx.node(x).clone() {
        if t == env.term_id("IF") && self.is(cx, ys[2], "NIL") {
          let l = env.use_thm(cx, "IF_and_l", &[p], &[], None)?;
          let r = env.use_thm(cx, "IF_and_r", &[p], &[], None)?;
          let (fl, fr) = (consequent(cx, l), consequent(cx, r));
          self.add_fact(cx, c, fl, l, depth)?;
          self.add_fact(cx, c, fr, r, depth)?;
        } else if t == env.term_id("IF") && self.is(cx, ys[1], "NIL") && self.is(cx, ys[2], "T") {
          // (IF a NIL T) is (NOT a)
          let na = cx.app_n(env, "NOT", &[ys[0]])?;
          let hn = pf::holds(env, cx, na)?;
          let target = pf::im(env, cx, c.g, hn)?;
          let pn = env.conv(cx, target, p);
          let q = env.use_thm(cx, "NOT_hd", &[pn], &[], None)?;
          let fq = consequent(cx, q);
          self.add_fact(cx, c, fq, q, depth)?;
        } else if t == env.term_id("NOT") {
          let q = env.use_thm(cx, "NOT_hd", &[p], &[], None)?;
          let fq = consequent(cx, q);
          self.add_fact(cx, c, fq, q, depth)?;
        } else if t == env.term_id("EQUAL") && self.side(cx, ys[0]) == Side::Value && self.orient(cx, ys[0], ys[1]) == Orient::Backward {
          // (= c x), c a constant: the fact (= x c), which gives the equation
          // x = c (a constant is never rewritten, so as it stood the fact was
          // used by nothing: `(= nil ys)` did not prove `(= ys nil)`)
          let es = env.use_thm(cx, "EQUAL_symm", &[], &[("a", ys[1]), ("b", ys[0])], None)?;
          let es = pf::a1i(env, cx, es, c.g)?;
          let hb = env.use_thm(cx, "holds_eq", &[es, p], &[], None)?;
          let fb = consequent(cx, hb);
          return self.add_fact(cx, c, fb, hb, depth);
        } else if t == env.term_id("EQUAL") && self.orient(cx, ys[0], ys[1]) == Orient::Forward {
          // a side that holds: the other holds too (rather than an equation
          // rewriting the fact away, as `(ordered ys) = (AND (lb y yt) ..)`)
          if let Some(ha) = c.holds_fact(env, cx, ys[0])? {
            let q = env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?;
            let qc = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
            let hb = env.use_thm(cx, "holds_eq", &[qc, ha], &[], None)?;
            let fb = consequent(cx, hb);
            return self.add_fact(cx, c, fb, hb, depth);
          }
          let q = env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?;
          let fq = consequent(cx, q);
          self.add_fact(cx, c, fq, q, depth)?;
        } else if t == env.term_id("EQUAL") && self.orient(cx, ys[0], ys[1]) == Orient::Backward {
          // (= x (f x)), as an induction hypothesis of (= xs (id xs)): the
          // term rewrites to its part, never the part into the term (H3)
          let q = env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?;
          let q = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
          let fq = consequent(cx, q);
          self.add_fact(cx, c, fq, q, depth)?;
        }
      }
    }
    Ok(())
  }

  /// From `p: G -> l = r`: for conses on both sides, their parts are equal; a
  /// cons equal to NIL (or the other way round) gives `T = NIL`.
  fn cons_facts(&mut self, cx: &mut Ctx, c: &mut Context, l: E, r: E, p: P, depth: usize) -> KResult<()> {
    // x = NIL: (CONSP x) fails, so a fact (CONSP x) contradicts it at once
    // (rather than deciding tests the wrong way under contradictory facts)
    let env = &self.lg.env;
    if self.is(cx, r, "NIL") && !matches!(cx.node(l), Node::App(_, a) if a.is_empty()) {
      let cp = cx.app_n(env, "CONSP", &[l])?;
      let nil = cx.app_n(env, "NIL", &[])?;
      let rw: HashMap<E, (E, P)> = [(l, (nil, p))].into();
      if let Some((_, q)) = pf::congr(env, cx, c.g, cp, &rw)? {
        let cn = env.use_thm(cx, "CONSP_NIL", &[], &[], None)?;
        let cn = pf::a1i(env, cx, cn, c.g)?;
        let q = pf::eqtrd(env, cx, Some(q), Some(cn))?.unwrap();
        let e = pf::eq(env, cx, cp, nil)?;
        let nn = env.use_thm(cx, "notnot1", &[], &[("a", e)], None)?;
        let q = env.use_thm(cx, "syl", &[nn, q], &[], None)?;
        let hc = pf::holds(env, cx, cp)?;
        let nhc = pf::not(env, cx, hc)?;
        let target = pf::im(env, cx, c.g, nhc)?;
        let q = env.conv(cx, target, q);
        if c.find(nhc).is_none() {
          self.add_fact(cx, c, nhc, q, depth + 1)?;
        }
      }
    }
    let env = &self.lg.env;
    let cons = env.term_id("CONS");
    let is_cons = |cx: &Ctx, y: E| matches!(cx.node(y), Node::App(t, _) if *t == cons);
    if is_cons(cx, l) && is_cons(cx, r) {
      let (Node::App(_, a), Node::App(_, b)) = (cx.node(l).clone(), cx.node(r).clone()) else { unreachable!() };
      for (k, (lemma, ax)) in [("CAReqd", "CAR_CONSe"), ("CDReqd", "CDR_CONSe")].into_iter().enumerate() {
        if a[k] == b[k] {
          continue;
        }
        let env = &self.lg.env;
        let q = env.use_thm(cx, lemma, &[p], &[], None)?;
        let la = env.use_thm(cx, ax, &[], &[("a", a[0]), ("b", a[1])], None)?;
        let la = pf::a1i(env, cx, la, c.g)?;
        let la = env.use_thm(cx, "eqcomd", &[la], &[], None)?;
        let lb = env.use_thm(cx, ax, &[], &[("a", b[0]), ("b", b[1])], None)?;
        let lb = pf::a1i(env, cx, lb, c.g)?;
        let q = pf::eqtrd(env, cx, Some(la), Some(q))?;
        let q = pf::eqtrd(env, cx, q, Some(lb))?.unwrap();
        let fq = consequent(cx, q);
        self.add_fact(cx, c, fq, q, depth + 1)?;
      }
      return Ok(());
    }
    let (cons_side, nil_side) = if is_cons(cx, l) && self.is(cx, r, "NIL") {
      (l, true)
    } else if is_cons(cx, r) && self.is(cx, l, "NIL") {
      (r, false)
    } else {
      return Ok(());
    };
    // CONSP of both sides: T = NIL
    let env = &self.lg.env;
    let Node::App(_, a) = cx.node(cons_side).clone() else { unreachable!() };
    let q = env.use_thm(cx, "CONSPeqd", &[p], &[], None)?;
    let q = if nil_side { q } else { env.use_thm(cx, "eqcomd", &[q], &[], None)? };
    // q: CONSP (CONS ..) = CONSP NIL
    let ct = env.use_thm(cx, "CONSP_CONSe", &[], &[("a", a[0]), ("b", a[1])], None)?;
    let ct = pf::a1i(env, cx, ct, c.g)?;
    let ct = env.use_thm(cx, "eqcomd", &[ct], &[], None)?;
    let cn = env.use_thm(cx, "CONSP_NIL", &[], &[], None)?;
    let cn = pf::a1i(env, cx, cn, c.g)?;
    let q = pf::eqtrd(env, cx, Some(ct), Some(q))?;
    let q = pf::eqtrd(env, cx, q, Some(cn))?.unwrap();
    let fq = consequent(cx, q);
    c.facts.push((fq, q));
    Ok(())
  }

  /// From `pne: G -> ~ holds (EQUAL a b)` for integers a, b, with a <= b (or b <= a)
  /// known by linear arithmetic: `holds (LT a b)` (or `(LT b a)`) with its proof.
  fn strict_from_ne(&mut self, cx: &mut Ctx, c: &Context, a: E, b: E, pne: P) -> KResult<Option<(E, P)>> {
    let lin = Lin { env: &self.lg.env };
    let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: &[], missed: Default::default(), laws: &self.st.law_hyps };
    if int_proof(&mut k, cx, c, a, 0)?.is_none() || int_proof(&mut k, cx, c, b, 0)?.is_none() {
      return Ok(None);
    }
    let env = &self.lg.env;
    for (x, y) in [(a, b), (b, a)] {
      // x < y when not y < x: by cases on the disequality
      let lt_yx = cx.app_n(env, "LT", &[y, x])?;
      if lin.prove_lt(cx, c, lt_yx, false, &mut k, true)?.is_none() {
        continue;
      }
      let lt = cx.app_n(env, "LT", &[x, y])?;
      if let Some(p) = lin.refute_ctx(cx, c, lt, &mut k)? {
        let _ = pne;
        return Ok(Some((pf::holds(env, cx, lt)?, p)));
      }
    }
    Ok(None)
  }

  fn add_fact(&mut self, cx: &mut Ctx, c: &mut Context, f: E, p: P, depth: usize) -> KResult<()> {
    if c.find(f).is_some() {
      return Ok(());
    }
    c.facts.push((f, p));
    if let Node::App(h, xs) = cx.node(f).clone() {
      if h == self.tid("holds") && self.is(cx, xs[0], "NIL") {
        c.absurd = true;
      }
    }
    self.saturate(cx, c, f, p, depth + 1)?;
    self.consp_from_car(cx, c, f, p, depth)?;
    self.call_fields(cx, c, f, depth)?;
    self.call_ctor_rest(cx, c, f, depth)
  }

  /// A fact deciding a constructor test of a call's value (`(CONSP (f ..))`,
  /// `(EQUAL (CAR (f ..)) 'tag)` or `(EQUAL (f ..) 'tag)`, either way): the
  /// call's type predicate (by its type lemma), unfolded at the call, its
  /// cases decided by the facts. When they exclude all constructors but a
  /// nullary one, the call is that constructor, `(EQUAL (f ..) NIL)` or
  /// `(EQUAL (f ..) 'tag)`; when they exclude all, `holds NIL`. So from
  /// `~(CONSP (find k m))` the call is `none` (ADR 0006, 3.1).
  fn call_ctor_rest(&mut self, cx: &mut Ctx, c: &mut Context, f: E, depth: usize) -> KResult<()> {
    if depth > 32 || c.absurd {
      return Ok(());
    }
    let env = &self.lg.env;
    let (holds_t, not_t, consp_t, equal_t, car_t) = (env.term_id("holds"), env.term_id("not"), env.term_id("CONSP"), env.term_id("EQUAL"), env.term_id("CAR"));
    let mut a = f;
    if let Node::App(h, xs) = cx.node(a) {
      if *h == not_t {
        a = xs[0];
      }
    }
    let Node::App(h, xs) = cx.node(a).clone() else { return Ok(()) };
    if h != holds_t {
      return Ok(());
    }
    // the call whose constructor the fact tests
    let x = match cx.node(xs[0]).clone() {
      Node::App(t, ys) if t == consp_t => ys[0],
      Node::App(t, ys) if t == equal_t && self.tname(cx, ys[1]).starts_with("Q_") => match cx.node(ys[0]) {
        Node::App(t2, zs) if *t2 == car_t => zs[0],
        _ => ys[0],
      },
      // (`(EQUAL x NIL)`: the nullary constructor of a nil/cons type)
      Node::App(t, ys) if t == equal_t && self.is(cx, ys[1], "NIL") => ys[0],
      _ => return Ok(()),
    };
    // a call, by its type lemma; or a variable, by its type hypothesis (so
    // a list that is not nil is a cons, as a call's value is)
    let typed = if self.tname(cx, x).starts_with("c_") {
      self.call_type(cx, c, x)?
    } else if matches!(cx.node(x), Node::Var(_)) {
      let mut found = None;
      for &(g, q) in &c.facts {
        let Node::App(gh, gx) = cx.node(g) else { continue };
        if *gh != holds_t {
          continue;
        }
        let Node::App(pr, pa) = cx.node(gx[0]) else { continue };
        if pa.len() == 1 && pa[0] == x {
          if let Some((ty, _)) = self.lg.st.pred_types.iter().find(|(_, id)| id == pr) {
            found = Some((ty.clone(), q));
            break;
          }
        }
      }
      found
    } else {
      None
    };
    let Some((ty, px)) = typed else { return Ok(()) };
    let crate::types::Ty::Con(tname, _) = &ty else { return Ok(()) };
    if self.lg.prog.types.get(tname).is_none_or(|d| d.opaque) {
      return Ok(());
    }
    let Some(hp) = self.lg.type_hyp(cx, &ty, x)? else { return Ok(()) };
    let env = &self.lg.env;
    let Node::App(pid, _) = cx.node(hp).clone() else { return Ok(()) };
    let pname = env.terms[pid as usize].name.clone();
    // G -> holds (body of p at x)
    let (mut cur, mut q) = if env.has_thm(&format!("{pname}_def")) {
      let th = &env.thms[env.thm_id(&format!("{pname}_def")) as usize];
      let vn = th.var_names[0].clone();
      let eqn = env.use_thm(cx, &format!("{pname}_def"), &[], &[(vn.as_str(), x)], None)?;
      let body = cx.concl_rhs(eqn, env);
      let eqn = pf::a1i(env, cx, eqn, c.g)?;
      let eqc = env.use_thm(cx, "eqcomd", &[eqn], &[], None)?;
      (body, env.use_thm(cx, "holds_eq", &[eqc, px], &[], None)?)
    } else {
      let body = env.unfold(cx, hp, None)?;
      let hb = pf::holds(env, cx, body)?;
      let tg = pf::im(env, cx, c.g, hb)?;
      (body, env.conv(cx, tg, px))
    };
    let if_t = env.term_id("IF");
    let nil_t = env.term_id("NIL");
    loop {
      let env = &self.lg.env;
      match cx.node(cur).clone() {
        Node::App(t, ys) if t == if_t => {
          if let Some(pa) = c.holds_fact(env, cx, ys[0])? {
            q = env.use_thm(cx, "IF_mp", &[q, pa], &[], None)?;
            cur = ys[1];
            continue;
          }
          let ha = pf::holds(env, cx, ys[0])?;
          let na = pf::not(env, cx, ha)?;
          if let Some(pn) = c.find(na) {
            q = env.use_thm(cx, "IF_nmp", &[q, pn], &[], None)?;
            cur = ys[2];
            continue;
          }
          // the test is open. When the facts refute the else branch (the
          // last constructor: `(EQUAL x NIL)`, or none), the test holds:
          // under its negation the else branch would
          let hc = pf::holds(env, cx, ys[2])?;
          let nc = pf::not(env, cx, hc)?;
          let Some(pnc) = c.find(nc) else { return Ok(()) };
          let pw = env.use_thm(cx, "anwl", &[q], &[("b", na)], None)?;
          let nr = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", na)], None)?;
          let h2 = env.use_thm(cx, "IF_nmp", &[pw, nr], &[], None)?;
          let h2 = env.use_thm(cx, "exp", &[h2], &[], None)?;
          let h2 = env.use_thm(cx, "con1d", &[h2], &[], None)?;
          let pa = env.use_thm(cx, "mpd", &[pnc, h2], &[], None)?;
          return self.add_fact(cx, c, ha, pa, depth + 1);
        }
        // all constructors excluded
        Node::App(t, _) if t == nil_t => break,
        // the one nullary constructor left
        Node::App(t, ys) if t == equal_t && ys[0] == x => break,
        _ => return Ok(()),
      }
    }
    let env = &self.lg.env;
    let hf = pf::holds(env, cx, cur)?;
    if c.find(hf).is_some() {
      return Ok(());
    }
    self.add_fact(cx, c, hf, q, depth + 1)
  }

  /// A constructor test of a call's value, `(CONSP (f ..))` or `(EQUAL (CAR
  /// (f ..)) 'tag)`, that decides its constructor: the type facts of that
  /// constructor's fields at the call (`(natp (CAR (f ..)))` for a `(Maybe
  /// Nat)` result), from the call's type lemma (its result type, at the
  /// call's instance) and the fixed field lemmas (`typing::field_facts`). So
  /// a case split on a call's constructor knows its fields' types, as a
  /// destructor-eliminated variable's parts know theirs.
  fn call_fields(&mut self, cx: &mut Ctx, c: &mut Context, f: E, depth: usize) -> KResult<()> {
    if depth > 32 || c.absurd {
      return Ok(());
    }
    let env = &self.lg.env;
    let Node::App(h, xs) = cx.node(f).clone() else { return Ok(()) };
    if h != env.term_id("holds") {
      return Ok(());
    }
    let (consp, equal, car) = (env.term_id("CONSP"), env.term_id("EQUAL"), env.term_id("CAR"));
    // (x, and the tag the fact gives it, if any)
    let (x, tag) = match cx.node(xs[0]).clone() {
      Node::App(t, ys) if t == consp => (ys[0], None),
      Node::App(t, ys) if t == equal && self.tname(cx, ys[1]).starts_with("Q_") => match cx.node(ys[0]) {
        Node::App(t2, zs) if *t2 == car => (zs[0], Some(ys[1])),
        _ => return Ok(()),
      },
      _ => return Ok(()),
    };
    // (a call of a def)
    if !self.tname(cx, x).starts_with("c_") {
      return Ok(());
    }
    let Some((ty, px)) = self.call_type(cx, c, x)? else { return Ok(()) };
    let crate::types::Ty::Con(tname, _) = &ty else { return Ok(()) };
    let prog = self.lg.prog;
    let Some(d) = prog.types.get(tname).filter(|d| !d.opaque) else { return Ok(()) };
    let with_fields: Vec<&crate::syntax::Sym> = d.ctors.iter().filter(|cn| !prog.ctors[*cn].fields.is_empty()).collect();
    // the constructor the fact decides: by its tag (a tagged type), or the
    // one with fields when the fact is `(CONSP x)` (nil/cons shape, or a
    // type of one constructor)
    let cn = match (self.lg.shape(tname), tag) {
      (_, _) if d.ctors.len() == 1 => match (with_fields.first(), tag) {
        (Some(cn), None) => (*cn).clone(),
        _ => return Ok(()),
      },
      (crate::logic::Shape::NilCons, None) => match with_fields.first() {
        Some(cn) => (*cn).clone(),
        None => return Ok(()),
      },
      (crate::logic::Shape::Tagged, Some(tg)) => {
        let mut found = None;
        for cn in &with_fields {
          if self.lg.tag(cx, cn)? == tg {
            found = Some(crate::syntax::Sym::clone(cn));
            break;
          }
        }
        match found {
          Some(cn) => cn,
          None => return Ok(()),
        }
      }
      _ => return Ok(()),
    };
    let pt = if d.ctors.len() == 1 {
      None
    } else {
      let test = self.lg.ctor_test(cx, &cn, x)?;
      match c.holds_fact(&self.lg.env, cx, test)? {
        Some(q) => Some(q),
        None => return Ok(()),
      }
    };
    let facts = crate::typing::field_facts(self, cx, c, x, &ty, &cn, px, pt)?;
    for (hf, q) in facts {
      self.add_fact(cx, c, hf, q, depth + 1)?;
    }
    Ok(())
  }

  /// The datatype of a call's value and `G -> holds (p x)`, by a type lemma
  /// about the call (its conditions facts, or type lemmas in their turn).
  fn call_type(&mut self, cx: &mut Ctx, c: &Context, x: E) -> KResult<Option<(crate::types::Ty, P)>> {
    // (by context; a call whose type was not found is not tried again in
    // the same term context while the type rules are the same: its
    // conditions are mostly the clause's own type hypotheses)
    let rules = (self.st.type_rules.len(), self.st.type_rules.last().map_or(0, |r| r.thm));
    if let Some((_, r)) = self.st.call_types.get(&(cx.id, c.g, x)).filter(|(k, _)| *k == rules) {
      return Ok(Some(r.clone()));
    }
    if self.st.call_types_failed.contains(&(cx.id, x, rules)) {
      return Ok(None);
    }
    let r = self.call_type1(cx, c, x)?;
    match &r {
      Some(r) => {
        self.st.call_types.insert((cx.id, c.g, x), (rules, r.clone()));
      }
      None => {
        self.st.call_types_failed.insert((cx.id, x, rules));
      }
    }
    Ok(r)
  }

  fn call_type1(&mut self, cx: &mut Ctx, c: &Context, x: E) -> KResult<Option<(crate::types::Ty, P)>> {
    let Node::App(fh, _) = cx.node(x).clone() else { return Ok(None) };
    // (the predicates of the type rules about calls of each def, indexed
    // again when type rules are added)
    let key = (self.st.type_rules.len(), self.st.type_rules.last().map_or(0, |r| r.thm));
    if self.st.call_preds.0 != key {
      let mut m: HashMap<u32, Vec<u32>> = HashMap::new();
      for r in &self.st.type_rules {
        if let Tmpl::App(pr, args) = &r.concl {
          if let [Tmpl::App(g, _)] = &args[..] {
            let v = m.entry(*g).or_default();
            if !v.contains(pr) {
              v.push(*pr);
            }
          }
        }
      }
      self.st.call_preds = (key, m);
    }
    let preds = self.st.call_preds.1.get(&fh).cloned().unwrap_or_default();
    for pr in preds {
      let Some(ty) = self.lg.st.pred_types.iter().find(|(_, q)| *q == pr).map(|(t, _)| t.clone()) else { continue };
      let h = cx.app(&self.lg.env, pr, &[x])?;
      let k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: &[], missed: Default::default(), laws: &self.st.law_hyps };
      if let Some(p) = k.type_holds(cx, c, h, 0)? {
        return Ok(Some((ty, p)));
      }
    }
    Ok(None)
  }

  /// A fact `holds (P .. (CAR x) ..)` that fails when `(CAR x)` is NIL makes
  /// `x` a cons: a record's fields, `(INTEGERP (CAR (CDR e)))`, show that
  /// `(CDR e)` is a cons, so a record is the cons of its parts (eta).
  fn consp_from_car(&mut self, cx: &mut Ctx, c: &mut Context, f: E, _p: P, depth: usize) -> KResult<()> {
    if depth > 32 || c.absurd {
      return Ok(());
    }
    let env = &self.lg.env;
    let Node::App(h, xs) = cx.node(f).clone() else { return Ok(()) };
    if h != env.term_id("holds") {
      return Ok(());
    }
    let a = xs[0];
    let Node::App(_, args) = cx.node(a).clone() else { return Ok(()) };
    let car = env.term_id("CAR");
    let Some(x) = args.iter().find_map(|&y| match cx.node(y) {
      Node::App(t, z) if *t == car => Some(z[0]),
      _ => None,
    }) else {
      return Ok(());
    };
    let cp = cx.app_n(env, "CONSP", &[x])?;
    let hcp = pf::holds(env, cx, cp)?;
    let nhcp = pf::not(env, cx, hcp)?;
    if c.find(hcp).is_some() || c.find(nhcp).is_some() {
      return Ok(());
    }
    // under (CAR x) = NIL the fact becomes holds (P .. NIL ..), which simplifies to holds NIL
    let carx = cx.app_n(env, "CAR", &[x])?;
    let nil = cx.app_n(env, "NIL", &[])?;
    let e = pf::eq(env, cx, carx, nil)?;
    let ce = c.extend(env, cx, e)?;
    let pe = ce.find(e).unwrap();
    let pf_ = ce.find(f).unwrap();
    let rw: HashMap<E, (E, P)> = [(carx, (nil, pe))].into();
    let Some((a2, q1)) = pf::congr(env, cx, ce.g, a, &rw)? else { return Ok(()) };
    let saved = std::mem::replace(&mut self.st.quiet, true);
    let r = self.simp(cx, &ce, a2);
    self.st.quiet = saved;
    let Some((to, q2)) = r? else { return Ok(()) };
    if !self.is(cx, to, "NIL") {
      return Ok(());
    }
    let env = &self.lg.env;
    let q = pf::eqtrd(env, cx, Some(q1), Some(q2))?.unwrap();
    let iff = env.use_thm(cx, "holdseqd", &[q], &[], None)?;
    let hn = env.use_thm(cx, "mpbid", &[iff, pf_], &[], None)?;
    // G -> e -> ~ NIL = NIL, so G -> ~ e
    let hn = env.use_thm(cx, "exp", &[hn], &[], None)?;
    let nn = pf::eq(env, cx, nil, nil)?;
    let n_nn = pf::not(env, cx, nn)?;
    let ie = pf::im(env, cx, e, n_nn)?;
    let target = pf::im(env, cx, c.g, ie)?;
    let hn = env.conv(cx, target, hn);
    let ne = env.use_thm(cx, "con2d", &[hn], &[], None)?;
    let refl = env.use_thm(cx, "eqidd", &[], &[("G", c.g), ("a", nil)], None)?;
    let ne = env.use_thm(cx, "mpd", &[refl, ne], &[], None)?;
    let q = env.use_thm(cx, "CONSP_CARd", &[ne], &[], None)?;
    self.add_fact(cx, c, hcp, q, depth + 1)
  }

  /// `G -> holds a` or `G -> ~ holds a` from the facts: Some(true / false, proof).
  fn decided(&mut self, cx: &mut Ctx, c: &Context, a: E) -> KResult<Option<(bool, P)>> {
    let env = &self.lg.env;
    let ha = pf::holds(env, cx, a)?;
    if let Some(p) = c.find(ha) {
      return Ok(Some((true, p)));
    }
    let nha = pf::not(env, cx, ha)?;
    if let Some(p) = c.find(nha) {
      return Ok(Some((false, p)));
    }
    if let Some(p) = self.by_rule(cx, c, a)? {
      return Ok(Some((true, p)));
    }
    Ok(None)
  }

  // -------------------------------------------------------------------------
  // the simplifier

  /// `G -> e = e'`, or None when `e` does not change.
  pub fn simp(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    // (under contradictory facts nothing is simplified: tests would be decided
    // the wrong way and evaluation need not end; the case closes by contradiction)
    if c.absurd {
      return Ok(None);
    }
    self.tick()?;
    if self.st.depth > 2000 {
      return kerr("the simplifier recursed too deeply");
    }
    // (memo: the same term in the same context, with the same facts and mode)
    let key = (cx.id, c.g, c.facts.len(), e, self.st.quiet, self.st.goal_simp, if self.rules_on() { self.st.relieving } else { BACKCHAIN_LIMIT + 1 }, self.st.simp_gen);
    if let Some(r) = self.st.simp_memo.get(&key) {
      return Ok(*r);
    }
    self.st.depth += 1;
    let r = self.simp1(cx, c, e);
    self.st.depth -= 1;
    if let Ok(v) = &r {
      if self.st.simp_memo.len() > 200_000 {
        self.st.simp_memo.clear();
      }
      self.st.simp_memo.insert(key, *v);
    }
    r
  }

  fn simp1(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    if std::env::var("PROVABLE_PROFILE").is_ok() {
      let env = &self.lg.env;
      let h = match cx.node(e) { Node::App(t, _) => env.terms[*t as usize].name.clone(), _ => "var".into() };
      eprintln!("[prof] {} r{} {}", h, self.st.relieving, if self.st.quiet { "q" } else { "" });
    }
    if std::env::var("PROVABLE_DEBUG_BUDGET").is_ok() && self.st.budget < 300 {
      eprintln!("[simp] d{} {} facts {}", self.st.depth, c.facts.len(), self.lg.env.show(cx, e).chars().take(200).collect::<String>());
    }
    let env_obj = self.lg.obj();
    if cx.sort(e) != env_obj {
      return Ok(None);
    }
    match cx.node(e).clone() {
      Node::Var(_) | Node::Dummy(..) => {
        // an equation of the context
        for &(f, p) in c.facts.iter().rev() {
          if let Node::App(t, xs) = cx.node(f) {
            if *t == self.tid("eq") && xs[0] == e {
              return Ok(Some((xs[1], p)));
            }
          }
        }
        // a variable that does not hold is NIL
        let env = &self.lg.env;
        let he = pf::holds(env, cx, e)?;
        let nhe = pf::not(env, cx, he)?;
        if let Some(p) = c.find(nhe) {
          let q = env.use_thm(cx, "nhd_F", &[p], &[], None)?;
          return Ok(Some((cx.concl_rhs(q, env), q)));
        }
        Ok(None)
      }
      Node::App(t, args) => {
        if t == self.tid("IF") {
          return self.simp_if(cx, c, e, args[0], args[1], args[2]);
        }
        // a cited equation at the term as written (before a def in it opens)
        if !self.st.rules.is_empty() {
          if let Some((e2, p)) = self.cited_eq(cx, c, e, t)? {
            return self.then(cx, c, e2, p);
          }
        }
        // the arguments first
        let mut any = false;
        let mut subs = vec![];
        for &a in args.iter() {
          let r = self.simp(cx, c, a)?;
          any |= r.is_some();
          subs.push(r);
        }
        let (e1, p1) = if any {
          let (e1, p) = pf::cong_app(&self.lg.env, cx, c.g, t, &args, &subs)?;
          (e1, Some(p))
        } else {
          (e, None)
        };
        // then one step at the top, and simplify its result
        self.st.last_open = None;
        match self.root(cx, c, e1)? {
          Some((e2, p2)) => {
            let opened = self.st.last_open.take().map(|f| self.open_key(f));
            if let Some(f) = opened {
              *self.st.opened.entry(f).or_insert(0) += 1;
            }
            let r3 = self.simp(cx, c, e2);
            if let Some(f) = opened {
              *self.st.opened.get_mut(&f).unwrap() -= 1;
            }
            let r3 = r3?;
            let (e3, p3) = match r3 {
              Some((e3, p3)) => (e3, Some(p3)),
              None => (e2, None),
            };
            let p = pf::eqtrd(&self.lg.env, cx, p1, Some(p2))?;
            let p = pf::eqtrd(&self.lg.env, cx, p, p3)?.unwrap();
            Ok(Some((e3, p)))
          }
          None => Ok(p1.map(|p| (e1, p))),
        }
      }
    }
  }

  fn simp_if(&mut self, cx: &mut Ctx, c: &Context, e: E, a: E, b: E, d: E) -> KResult<Option<(E, P)>> {
    let env_g = c.g;
    // the test decided by the facts
    if let Some((pos, p)) = self.decided(cx, c, a)? {
      let lemma = if pos { "IF_hd" } else { "IF_nhd" };
      let q = self.lg.env.use_thm(cx, lemma, &[p], &[("b", b), ("c", d)], None)?;
      let to = if pos { b } else { d };
      return self.then(cx, c, to, q);
    }
    // the test simplified
    let ra = self.simp(cx, c, a)?;
    let a2 = ra.map_or(a, |r| r.0);
    let p0 = match ra {
      Some((_, pa)) => {
        let rb = pf::refl(&self.lg.env, cx, env_g, b)?;
        let rd = pf::refl(&self.lg.env, cx, env_g, d)?;
        Some(self.lg.env.use_thm(cx, "IFeqd", &[pa, rb, rd], &[], None)?)
      }
      None => None,
    };
    let e1 = if ra.is_some() { cx.app_n(&self.lg.env, "IF", &[a2, b, d])? } else { e };
    // a constant test: the built-in rules finish it
    if self.is(cx, a2, "T") || self.is(cx, a2, "NIL") {
      let (e2, p2) = self.root(cx, c, e1)?.ok_or_else(|| KernelError("internal: IF on a constant".into()))?;
      let p = pf::eqtrd(&self.lg.env, cx, p0, Some(p2))?.unwrap();
      return self.then(cx, c, e2, p);
    }
    if let Some((pos, p)) = self.decided(cx, c, a2)? {
      let lemma = if pos { "IF_hd" } else { "IF_nhd" };
      let q = self.lg.env.use_thm(cx, lemma, &[p], &[("b", b), ("c", d)], None)?;
      let to = if pos { b } else { d };
      let p = pf::eqtrd(&self.lg.env, cx, p0, Some(q))?.unwrap();
      return self.then(cx, c, to, p);
    }
    // (IF a b b) is b
    if b == d {
      let q = self.lg.env.use_thm(cx, "IF_same", &[], &[("a", a2), ("b", b)], None)?;
      let q = pf::a1i(&self.lg.env, cx, q, c.g)?;
      let p = pf::eqtrd(&self.lg.env, cx, p0, Some(q))?.unwrap();
      return self.then(cx, c, b, p);
    }
    // split: each branch with the test assumed
    let ht = pf::holds(&self.lg.env, cx, a2)?;
    let nht = pf::not(&self.lg.env, cx, ht)?;
    let ct = self.assume(cx, c, ht)?;
    let cf = self.assume(cx, c, nht)?;
    let rb = self.simp(cx, &ct, b)?;
    let rd = self.simp(cx, &cf, d)?;
    if rb.is_none() && rd.is_none() {
      return Ok(p0.map(|p| (e1, p)));
    }
    let (b2, pb) = match rb {
      Some(r) => r,
      None => (b, pf::refl(&self.lg.env, cx, ct.g, b)?),
    };
    let (d2, pd) = match rd {
      Some(r) => r,
      None => (d, pf::refl(&self.lg.env, cx, cf.g, d)?),
    };
    let pc = self.lg.env.use_thm(cx, "IF_cong", &[pb, pd], &[], None)?;
    let e2 = cx.app_n(&self.lg.env, "IF", &[a2, b2, d2])?;
    let mut p = pf::eqtrd(&self.lg.env, cx, p0, Some(pc))?.unwrap();
    let mut to = e2;
    // (IF a b b) is b
    if b2 == d2 {
      let q = self.lg.env.use_thm(cx, "IF_same", &[], &[("a", a2), ("b", b2)], None)?;
      let q = pf::a1i(&self.lg.env, cx, q, c.g)?;
      p = pf::eqtrd(&self.lg.env, cx, Some(p), Some(q))?.unwrap();
      to = b2;
    }
    Ok(Some((to, p)))
  }

  /// `e = to` by `p`, then simplify `to`.
  fn then(&mut self, cx: &mut Ctx, c: &Context, to: E, p: P) -> KResult<Option<(E, P)>> {
    match self.simp(cx, c, to)? {
      Some((t2, q)) => Ok(Some((t2, pf::eqtrd(&self.lg.env, cx, Some(p), Some(q))?.unwrap()))),
      None => Ok(Some((to, p))),
    }
  }

  /// `G -> e = rhs` by a built-in rule, its conditions met; or None.
  fn apply_shell(&mut self, cx: &mut Ctx, c: &Context, r: &Shell, e: E) -> KResult<Option<(E, P)>> {
    let env = &self.lg.env;
    let n = env.thms[r.id as usize].args.len();
    let mut subst = vec![None; n];
    if let Some(g) = r.g {
      subst[g as usize] = Some(c.g);
    }
    if !cx.match_tmpl(&r.lhs, e, &mut subst) || !subst.iter().all(Option::is_some) {
      return Ok(None);
    }
    let full: Vec<E> = subst.into_iter().map(Option::unwrap).collect();
    let mut hyps = vec![];
    for cond in &r.conds {
      let env = &self.lg.env;
      let p = match cond {
        Cond::Holds(pr, a) => {
          let a = cx.inst(env, a, &full, &[])?;
          if env.terms[*pr as usize].name == "ACL2_NUMBERP" {
            self.num_proof(cx, c, a)?
          } else {
            let pa = cx.app(env, *pr, &[a])?;
            c.holds_fact(env, cx, pa)?
          }
        }
        Cond::Bool(a) => {
          let a = cx.inst(env, a, &full, &[])?;
          self.bool_proof(cx, a)?
        }
      };
      match p {
        Some(p) => hyps.push(p),
        None => return Ok(None),
      }
    }
    let env = &self.lg.env;
    let to = cx.inst(env, &r.rhs, &full, &[])?;
    let th = &env.thms[r.id as usize];
    let name = th.name.clone();
    let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(full.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let q = env.use_thm(cx, &name, &hyps, &sub, None)?;
    let q = if r.g.is_some() { q } else { pf::a1i(env, cx, q, c.g)? };
    Ok(Some((to, q)))
  }

  /// `G -> (f .. (IF a x y) ..) = (IF a (f .. x ..) (f .. y ..))`, for the
  /// first argument that is an IF; or None.
  fn lift_if(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    let if_t = self.tid("IF");
    let Node::App(f, args) = cx.node(e).clone() else { return Ok(None) };
    let Some(k) = args.iter().position(|&a| matches!(cx.node(a), Node::App(t, _) if *t == if_t)) else { return Ok(None) };
    let Node::App(_, ix) = cx.node(args[k]).clone() else { unreachable!() };
    let (a, x, y) = (ix[0], ix[1], ix[2]);
    let env = &self.lg.env;
    let mut ax: Vec<E> = args.to_vec();
    ax[k] = x;
    let ex = cx.app(env, f, &ax)?;
    let mut ay: Vec<E> = args.to_vec();
    ay[k] = y;
    let ey = cx.app(env, f, &ay)?;
    let to = cx.app(env, if_t, &[a, ex, ey])?;
    let ha = pf::holds(env, cx, a)?;
    let nha = pf::not(env, cx, ha)?;
    let branch = |cx: &mut Ctx, h: E, pos: bool| -> KResult<P> {
      let ch = c.extend(env, cx, h)?;
      let ph = ch.find(h).unwrap();
      let (name, part) = if pos { ("IF_hd", x) } else { ("IF_nhd", y) };
      // the argument is its branch: e = (f .. part ..)
      let q1 = env.use_thm(cx, name, &[ph], &[("b", x), ("c", y)], None)?;
      let rw: HashMap<E, (E, P)> = [(args[k], (part, q1))].into();
      let (_, q2) = pf::congr(env, cx, ch.g, e, &rw)?.unwrap();
      // and so is the lifted IF: (IF a ex ey) = (f .. part ..)
      let q3 = env.use_thm(cx, name, &[ph], &[("b", ex), ("c", ey)], None)?;
      let q3 = env.use_thm(cx, "eqcomd", &[q3], &[], None)?;
      Ok(pf::eqtrd(env, cx, Some(q2), Some(q3))?.unwrap())
    };
    let pt = branch(cx, ha, true)?;
    let pf_ = branch(cx, nha, false)?;
    let q = env.use_thm(cx, "casesda", &[pt, pf_], &[], None)?;
    self.then(cx, c, to, q)
  }

  /// One rewrite at the top of `e` (its arguments are simplified).
  fn root(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    let Node::App(t, _) = cx.node(e).clone() else { return Ok(None) };
    // 1. built-in rules
    if let Some(rules) = self.st.shell.get(&t).cloned() {
      for r in rules {
        if let Some(q) = self.apply_shell(cx, c, &r, e)? {
          return Ok(Some(q));
        }
      }
    }
    // (CAR, CDR, CONSP of an IF: the IF lifted)
    {
      let n = self.lg.env.terms[t as usize].name.as_str();
      if n == "CAR" || n == "CDR" || n == "CONSP" {
        if let Some(r) = self.lift_if(cx, c, e)? {
          return Ok(Some(r));
        }
      }
    }
    let env = &self.lg.env;
    // 2. equations of the context
    for &(f, p) in c.facts.iter().rev() {
      if let Node::App(h, xs) = cx.node(f) {
        if *h == env.term_id("eq") && xs[0] == e {
          return Ok(Some((xs[1], p)));
        }
      }
    }
    // 3. cited equations, their conditions relieved
    if let Some(r) = self.cited_eq(cx, c, e, t)? {
      return Ok(Some(r));
    }
    let env = &self.lg.env;
    // beta: (\ x, b) @ a is b[x := a]
    if t == env.term_id("app") {
      let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
      if let Node::App(l, lx) = cx.node(xs[0]).clone() {
        // (not when the argument mentions the binder, as at a call of a
        // function parameter whose argument holds the function again,
        // `(f h (fold f z t))`: lam_beta needs them disjoint, and mm0-c
        // would reject the step)
        if l == env.term_id("lam") && !cx.mentions(xs[1], lx[0]) {
          let (to, sb) = pf::subst_eq(env, cx, lx[0], xs[1], lx[1])?;
          let q = env.use_thm(cx, "lam_betai", &[sb], &[], None)?;
          let q = pf::a1i(env, cx, q, c.g)?;
          return Ok(Some((to, q)));
        }
      }
    }
    // a constructor tag is a symbol, not a cons: (CONSP Q_tag) is NIL
    let tn = env.terms[t as usize].name.clone();
    if tn == "CONSP" {
      let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
      if self.tname(cx, xs[0]).starts_with("Q_") {
        let u = env.unfold(cx, xs[0], None)?;
        if self.tname(cx, u) == "INTERN_IN_PACKAGE_OF_SYMBOL" {
          let env = &self.lg.env;
          let (a, b) = (Self::arg(cx, u, 0), Self::arg(cx, u, 1));
          let sp = env.use_thm(cx, "SYMBOLP_INTERNe", &[], &[("a", a), ("b", b)], None)?;
          let sym = cx.app_n(env, "SYMBOLP", &[xs[0]])?;
          let tru = cx.app_n(env, "T", &[])?;
          let target = pf::eq(env, cx, sym, tru)?;
          let sp = env.conv(cx, target, sp);
          let q = env.use_thm(cx, "SYMBOLP_CONSPe", &[sp], &[], None)?;
          let q = pf::a1i(env, cx, q, c.g)?;
          return Ok(Some((cx.app_n(env, "NIL", &[])?, q)));
        }
      }
    }
    // a string literal is a string, not a cons: (STRINGP S_x) is T, (CONSP S_x) NIL
    if tn == "STRINGP" || tn == "CONSP" {
      let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
      if let Some(sp) = self.lit_stringp(cx, xs[0])? {
        let env = &self.lg.env;
        let (to, q) = if tn == "STRINGP" { ("T", sp) } else { ("NIL", env.use_thm(cx, "STRINGP_CONSPe", &[sp], &[], None)?) };
        let q = pf::a1i(env, cx, q, c.g)?;
        return Ok(Some((cx.app_n(env, to, &[])?, q)));
      }
    }
    // arithmetic: LT by linear arithmetic, EQUAL of sums by their normal forms, INTEGERP of integers
    if let Some(r) = self.arith(cx, c, e, &tn)? {
      return Ok(Some(r));
    }
    let env = &self.lg.env;
    // a call of a Bool def that is a fact is T
    if let Some(&bt) = self.st.bool_thms.get(&t) {
      if let Some(h) = c.holds_fact(env, cx, e)?.filter(|_| self.st.goal_simp) {
        let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
        let th = &env.thms[bt as usize];
        let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(xs.iter().copied()).collect();
        let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
        let b = env.use_thm(cx, &th.name.clone(), &[], &sub, None)?;
        let q = env.use_thm(cx, "hd_bool", &[b, h], &[], None)?;
        return Ok(Some((cx.app_n(env, "T", &[])?, q)));
      }
      // (and one whose negation is, NIL)
      let he = pf::holds(env, cx, e)?;
      let nhe = pf::not(env, cx, he)?;
      if let Some(h) = c.find(nhe).filter(|_| self.st.goal_simp) {
        let q = env.use_thm(cx, "nhd_F", &[h], &[], None)?;
        return Ok(Some((cx.app_n(env, "NIL", &[])?, q)));
      }
      // (and one a cited rule concludes, its conditions relieved, T: the rule
      // `p` as the rewrite `p = true`)
      let cited = self.rules_on() && self.st.rules.with_head(t).any(|r| r.eq.is_none());
      if self.st.goal_simp && cited {
        let rules: Vec<Rule> = self.st.rules.with_head(t).filter(|r| r.eq.is_none()).cloned().collect();
        for r in rules {
          let Some(sub) = match_partial(&self.lg.env, cx, r.thm, &r.concl, e, &self.st.law_hyps)? else { continue };
          if let Some((h, _)) = self.apply_rule_free(cx, c, &r, sub)? {
            let env = &self.lg.env;
            let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
            let th = &env.thms[bt as usize];
            let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(xs.iter().copied()).collect();
            let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
            let b = env.use_thm(cx, &th.name.clone(), &[], &sub, None)?;
            let q = env.use_thm(cx, "hd_bool", &[b, h], &[], None)?;
            return Ok(Some((cx.app_n(env, "T", &[])?, q)));
          }
        }
      }
    }
    // 4. definitions
    let forced = self.expanded(cx, e)?;
    let env = &self.lg.env;
    let name = env.terms[t as usize].name.clone();
    let is_def = env.terms[t as usize].def.is_some();
    if self.st.disabled.contains(&t) && !closed_term(cx, e) && !forced {
      return Ok(None);
    }
    if let Some(&def_thm) = self.st.rec_defs.get(&t) {
      if self.st.quiet {
        return Ok(None);
      }
      if let Some(r) = self.open_rec(cx, c, e, t, def_thm)? {
        return Ok(Some(r));
      }
      // a call that cannot open because an argument is an IF: the IF lifted
      // out, (f (IF a x y)) = (IF a (f x) (f y)), so that each branch may open
      // and drop what it does not use, as (cnt (bal l k r)) the heights
      return self.lift_if(cx, c, e);
    }
    if is_def && (OPENABLE.contains(&name.as_str()) || name.starts_with("c_") || name.starts_with("p_")) && !name.ends_with("_fn") && !(self.st.relieving == 0 && self.st.held.contains(&t)) {
      let u = env.unfold(cx, e, None)?;
      let eqe = pf::eq(env, cx, e, u)?;
      let target = pf::im(env, cx, c.g, eqe)?;
      let r = pf::refl(env, cx, c.g, u)?;
      let p = env.conv(cx, target, r);
      if name.starts_with("c_") {
        *self.st.open_counts.entry(t).or_insert(0) += 1;
        if self.st.wf.rec.on {
          self.st.wf.rec.unfolded.push(t);
        }
      }
      return Ok(Some((u, p)));
    }
    Ok(None)
  }

  /// A cited equation at `e` (head `t`), its conditions relieved.
  fn cited_eq(&mut self, cx: &mut Ctx, c: &Context, e: E, t: u32) -> KResult<Option<(E, P)>> {
    if !self.rules_on() {
      return Ok(None);
    }
    let rules: Vec<Rule> = self.st.rules.with_head(t).filter(|r| r.eq.is_some()).cloned().collect();
    for r in rules {
      let (lhs, rhs) = r.eq.clone().unwrap();
      let Some(sub) = match_partial(&self.lg.env, cx, r.thm, &lhs, e, &self.st.law_hyps)? else { continue };
      // (the loop-stopper: a permutative rule only where it makes the term
      // smaller; its sides are variants, so the pattern binds every variable)
      if r.perm {
        let Some(full) = sub.iter().copied().collect::<Option<Vec<E>>>() else { continue };
        let to = cx.inst(&self.lg.env, &rhs, &full, &[])?;
        if !crate::rules::term_lt(cx, to, e) {
          continue;
        }
      }
      if let Some((p, sub)) = self.apply_rule_free(cx, c, &r, sub)? {
        if self.st.recent_rules.len() >= 64 {
          self.st.recent_rules.remove(0);
        }
        self.st.recent_rules.push(r.name.clone());
        let env = &self.lg.env;
        let to = cx.inst(env, &rhs, &sub, &[])?;
        if self.st.recent_rewrites.len() >= 64 {
          self.st.recent_rewrites.remove(0);
        }
        self.st.recent_rewrites.push((r.name.clone(), e, to));
        let q = env.use_thm(cx, if r.neg { "NOT_e" } else { "holds_EQUAL" }, &[p], &[], None)?;
        let q = if r.flip { env.use_thm(cx, "eqcomd", &[q], &[], None)? } else { q };
        return Ok(Some((to, q)));
      }
    }
    Ok(None)
  }

  /// `a = T \/ a = NIL`, for a term whose head is Boolean: a recognizer or
  /// comparison of the base theory (its `<HEAD>_bool`), `EQUAL`, `T`, `NIL`,
  /// or a Bool def with its inferred lemma.
  fn bool_proof(&mut self, cx: &mut Ctx, a: E) -> KResult<Option<P>> {
    let Node::App(h, xs) = cx.node(a).clone() else { return Ok(None) };
    let env = &self.lg.env;
    let hn = env.terms[h as usize].name.clone();
    let name = match hn.as_str() {
      "EQUAL" => "bool_EQUAL".to_string(),
      "T" => "bool_T".to_string(),
      "NIL" => "bool_NIL".to_string(),
      _ => match self.st.bool_thms.get(&h) {
        Some(&id) => env.thms[id as usize].name.clone(),
        None if env.has_thm(&format!("{hn}_bool")) => format!("{hn}_bool"),
        None => return Ok(None),
      },
    };
    let th = &env.thms[env.thm_id(&name) as usize];
    if th.nfree() != xs.len() || !th.hyps.is_empty() {
      return Ok(None);
    }
    let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(xs.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    Ok(Some(env.use_thm(cx, &name, &[], &sub, None)?))
  }

  /// `(EQUAL (CONS a b) y)` with `y` known to be a cons whose `(CAR y)` or
  /// `(CDR y)` simplifies (as by a hypothesis `(= (CAR y) x)`): `y` as the
  /// cons of those, so that the sides can be compared. (The simplifier works
  /// bottom-up, so `(CONS (CAR y) (CDR y))` is gone by the time the equation
  /// is seen: `(CAR y)` was rewritten first.)
  fn equal_cons_eta(&mut self, cx: &mut Ctx, c: &Context, e: E, l: E, r: E) -> KResult<Option<(E, P)>> {
    let env = &self.lg.env;
    let cons = env.term_id("CONS");
    let is_cons = |cx: &Ctx, y: E| matches!(cx.node(y), Node::App(t, _) if *t == cons);
    let y = match (is_cons(cx, l), is_cons(cx, r)) {
      (true, false) => r,
      (false, true) => l,
      _ => return Ok(None),
    };
    let consp = cx.app_n(env, "CONSP", &[y])?;
    let Some(hl) = c.holds_fact(env, cx, consp)? else { return Ok(None) };
    let (car, cdr) = (cx.app_n(env, "CAR", &[y])?, cx.app_n(env, "CDR", &[y])?);
    let rc = self.simp(cx, c, car)?;
    let rd = self.simp(cx, c, cdr)?;
    if rc.is_none() && rd.is_none() {
      return Ok(None);
    }
    let env = &self.lg.env;
    let b0 = env.use_thm(cx, "CONSP_bool", &[], &[("a", y)], None)?;
    let bp = env.use_thm(cx, "hd_bool", &[b0, hl], &[], None)?;
    let ci = env.use_thm(cx, "CONS_CAR_CDRi", &[], &[("a", y)], None)?;
    let q = env.use_thm(cx, "syl", &[ci, bp], &[], None)?;
    // G -> y = (CONS (CAR y) (CDR y)) = (CONS car' cdr')
    let q = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
    let ey = cx.concl_rhs(q, env);
    let mut parts: HashMap<E, (E, P)> = HashMap::new();
    if let Some(x) = rc {
      parts.insert(car, x);
    }
    if let Some(x) = rd {
      parts.insert(cdr, x);
    }
    let Some((yc, q2)) = pf::congr(env, cx, c.g, ey, &parts)? else { return Ok(None) };
    let q3 = pf::eqtrd(env, cx, Some(q), Some(q2))?.unwrap();
    let rw: HashMap<E, (E, P)> = [(y, (yc, q3))].into();
    let Some((e1, p1)) = pf::congr(env, cx, c.g, e, &rw)? else { return Ok(None) };
    self.then(cx, c, e1, p1)
  }

  /// `(EQUAL x y)` closed by writing each known cons on one side, where the
  /// other side has a CONS, as the CONS of its parts (records, deeply):
  /// `(entry (ekey e) (evl e))` is `e`. Kept only when the equation closes.
  fn equal_by_eta(&mut self, cx: &mut Ctx, c: &Context, e: E, x: E, y: E) -> KResult<Option<(E, P)>> {
    if !self.st.goal_simp {
      return Ok(None);
    }
    let cons = self.tid("CONS");
    // (one map per side: a part rewritten everywhere would also rewrite it
    // inside the other side, `x = (CONS (CAR x) (CDR x))` there too, and the
    // simplifier undoes that and comes back here: H3)
    let (mut rx, mut ry): (HashMap<E, (E, P)>, HashMap<E, (E, P)>) = Default::default();
    let mut todo = vec![(x, y)];
    while let Some((a, b)) = todo.pop() {
      if a == b || rx.len() + ry.len() > 8 {
        continue;
      }
      let ca = matches!(cx.node(a), Node::App(t, _) if *t == cons);
      let cb = matches!(cx.node(b), Node::App(t, _) if *t == cons);
      match (ca, cb) {
        (true, true) => {
          let (Node::App(_, ax), Node::App(_, bx)) = (cx.node(a).clone(), cx.node(b).clone()) else { unreachable!() };
          todo.push((ax[0], bx[0]));
          todo.push((ax[1], bx[1]));
        }
        (true, false) => {
          if let Some(r) = self.deep_eta(cx, c, b, a, 0)? {
            ry.insert(b, r);
          }
        }
        (false, true) => {
          if let Some(r) = self.deep_eta(cx, c, a, b, 0)? {
            rx.insert(a, r);
          }
        }
        _ => {}
      }
    }
    if rx.is_empty() && ry.is_empty() {
      return Ok(None);
    }
    let env = &self.lg.env;
    let sx = pf::congr(env, cx, c.g, x, &rx)?;
    let sy = pf::congr(env, cx, c.g, y, &ry)?;
    if sx.is_none() && sy.is_none() {
      return Ok(None);
    }
    let Node::App(t, _) = cx.node(e).clone() else { return Ok(None) };
    let (e1, p1) = pf::cong_app(env, cx, c.g, t, &[x, y], &[sx, sy])?;
    match self.then(cx, c, e1, p1)? {
      Some((t, p)) if self.is(cx, t, "T") => Ok(Some((t, p))),
      _ => Ok(None),
    }
  }

  /// `G -> y = y'`, y' being y as the cons skeleton of `shape`: each part of
  /// y known to be a cons written as the CONS of its CAR and CDR.
  fn deep_eta(&mut self, cx: &mut Ctx, c: &Context, y: E, shape: E, depth: usize) -> KResult<Option<(E, P)>> {
    let env = &self.lg.env;
    let cons = env.term_id("CONS");
    let Node::App(t, sx) = cx.node(shape).clone() else { return Ok(None) };
    if t != cons || depth > 16 {
      return Ok(None);
    }
    let consp = cx.app_n(env, "CONSP", &[y])?;
    let Some(hl) = c.holds_fact(env, cx, consp)? else { return Ok(None) };
    let env = &self.lg.env;
    let b0 = env.use_thm(cx, "CONSP_bool", &[], &[("a", y)], None)?;
    let bp = env.use_thm(cx, "hd_bool", &[b0, hl], &[], None)?;
    let ci = env.use_thm(cx, "CONS_CAR_CDRi", &[], &[("a", y)], None)?;
    let q = env.use_thm(cx, "syl", &[ci, bp], &[], None)?;
    let q = env.use_thm(cx, "eqcomd", &[q], &[], None)?;
    let ey = cx.concl_rhs(q, env);
    let (car, cdr) = (cx.app_n(env, "CAR", &[y])?, cx.app_n(env, "CDR", &[y])?);
    let mut parts: HashMap<E, (E, P)> = HashMap::new();
    let sub = match self.deep_eta(cx, c, cdr, sx[1], depth + 1)? {
      Some(x) => Some(x),
      None => self.simp(cx, c, cdr)?,
    };
    if let Some(x) = sub {
      parts.insert(cdr, x);
    }
    let sub = match self.deep_eta(cx, c, car, sx[0], depth + 1)? {
      Some(x) => Some(x),
      None => self.simp(cx, c, car)?,
    };
    if let Some(x) = sub {
      parts.insert(car, x);
    }
    let env = &self.lg.env;
    match pf::congr(env, cx, c.g, ey, &parts)? {
      Some((yc, q2)) => Ok(Some((yc, pf::eqtrd(env, cx, Some(q), Some(q2))?.unwrap()))),
      None => Ok(Some((ey, q))),
    }
  }

  fn arith(&mut self, cx: &mut Ctx, c: &Context, e: E, tn: &str) -> KResult<Option<(E, P)>> {
    let Node::App(_, xs) = cx.node(e).clone() else { return Ok(None) };
    match tn {
      "LT" => match self.lt_decide(cx, c, e)? {
        Some((want, p)) => Ok(Some((cx.app_n(&self.lg.env, if want { "T" } else { "NIL" }, &[])?, p))),
        None => Ok(None),
      },
      "EQUAL" => {
        if let Some(p) = self.tags_differ(cx, c, xs[0], xs[1])? {
          return Ok(Some((cx.app_n(&self.lg.env, "NIL", &[])?, p)));
        }
        // two different values built of constructors, literals and numerals
        if xs[0] != xs[1] && is_value(&self.lg.env, cx, xs[0]) && is_value(&self.lg.env, cx, xs[1]) {
          if let Some(ne) = self.tag_ne(cx, xs[0], xs[1])? {
            let env = &self.lg.env;
            let q = env.use_mp(cx, "EQUAL_f", &[ne])?;
            let q = pf::a1i(env, cx, q, c.g)?;
            return Ok(Some((cx.app_n(env, "NIL", &[])?, q)));
          }
        }
        // a cons and a constructor tag (or NIL, T): a match on a built value
        // deciding its nullary cases (`(ev st (seq a b) f)` against `skip`)
        let cons_and_tag = |p: &Self, x: E, y: E| p.is(cx, x, "CONS") && matches!(cx.node(y), Node::App(h, ys) if ys.is_empty() && (is_const_name(&p.lg.env.terms[*h as usize].name) || ["NIL", "T"].contains(&p.lg.env.terms[*h as usize].name.as_str())));
        if cons_and_tag(self, xs[0], xs[1]) || cons_and_tag(self, xs[1], xs[0]) {
          if let Some(ne) = self.ground_ne(cx, xs[0], xs[1])? {
            let env = &self.lg.env;
            let q = env.use_mp(cx, "EQUAL_f", &[ne])?;
            let q = pf::a1i(env, cx, q, c.g)?;
            return Ok(Some((cx.app_n(env, "NIL", &[])?, q)));
          }
        }
        if let Some(r) = self.equal_cons_eta(cx, c, e, xs[0], xs[1])? {
          return Ok(Some(r));
        }
        if let Some(r) = self.equal_by_eta(cx, c, e, xs[0], xs[1])? {
          return Ok(Some(r));
        }
        let arith = |cx: &Ctx, y: E| matches!(cx.node(y), Node::App(h, _) if ["BINARY_PLUS", "UNARY_MINUS", "BINARY_STAR"].contains(&self.lg.env.terms[*h as usize].name.as_str()));
        if xs[0] == xs[1] {
          return Ok(None);
        }
        if !(arith(cx, xs[0]) || arith(cx, xs[1])) || !(Lin { env: &self.lg.env }).same_poly(cx, xs[0], xs[1]) {
          if let Some(r) = self.equal_by_bounds(cx, c, xs[0], xs[1])? {
            return Ok(Some(r));
          }
          if let Some(r) = self.equal_by_congruence(cx, c, e, xs[0], xs[1])? {
            return Ok(Some(r));
          }
          return self.unequal_by_order(cx, c, e, xs[0], xs[1]);
        }
        let Some(nx) = self.num_proof(cx, c, xs[0])? else { return Ok(None) };
        let Some(ny) = self.num_proof(cx, c, xs[1])? else { return Ok(None) };
        let lin = Lin { env: &self.lg.env };
        match lin.arith_equal(cx, c.g, xs[0], xs[1], nx, ny)? {
          Some(p) => Ok(Some((cx.app_n(&self.lg.env, "T", &[])?, p))),
          None => Ok(None),
        }
      }
      // (a sum's summands and a product's factors in order, wherever the
      // term occurs: `Lin::sort_chain`)
      "BINARY_STAR" => {
        if let Some(r) = self.star_numeral(cx, c, xs[0], xs[1])? {
          return Ok(Some(r));
        }
        let lin = Lin { env: &self.lg.env };
        match lin.sort_chain(cx, false, e)? {
          Some((to, p)) => Ok(Some((to, pf::a1i(&self.lg.env, cx, p, c.g)?))),
          None => Ok(None),
        }
      }
      "BINARY_PLUS" => {
        let lin = Lin { env: &self.lg.env };
        let r = match lin.sum_cancel(cx, e)? {
          Some(r) => Some(r),
          None => lin.sort_chain(cx, true, e)?,
        };
        match r {
          Some((to, p)) => Ok(Some((to, pf::a1i(&self.lg.env, cx, p, c.g)?))),
          None => Ok(None),
        }
      }
      "ACL2_COUNT" => self.count_nat(cx, c, xs[0]),
      "INTEGERP" => {
        let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: if self.rules_on() { &self.st.rules } else { &[] }, missed: Default::default(), laws: &self.st.law_hyps };
        let Some(p) = int_proof(&mut k, cx, c, xs[0], 0)? else { return Ok(None) };
        let env = &self.lg.env;
        let b = env.use_thm(cx, "INTEGERP_bool", &[], &[("a", xs[0])], None)?;
        let q = env.use_thm(cx, "hd_bool", &[b, p], &[], None)?;
        Ok(Some((cx.app_n(env, "T", &[])?, q)))
      }
      _ => Ok(None),
    }
  }

  /// `G -> (EQUAL a b) = NIL` for numbers with a < b or b < a: assuming them
  /// equal, the arithmetic facts contradict.
  fn unequal_by_order(&mut self, cx: &mut Ctx, c: &Context, e: E, a: E, b: E) -> KResult<Option<(E, P)>> {
    if self.num_proof(cx, c, a)?.is_none() || self.num_proof(cx, c, b)?.is_none() {
      return Ok(None);
    }
    let env = &self.lg.env;
    let ab = cx.app_n(env, "LT", &[a, b])?;
    let ba = cx.app_n(env, "LT", &[b, a])?;
    let ordered = matches!(self.lt_decide(cx, c, ab)?, Some((true, _))) || matches!(self.lt_decide(cx, c, ba)?, Some((true, _)));
    if !ordered {
      return Ok(None);
    }
    let env = &self.lg.env;
    let he = pf::holds(env, cx, e)?;
    let nhe = pf::not(env, cx, he)?;
    let mut ce = c.extend(env, cx, he)?;
    let q = env.use_thm(cx, "holds_EQUAL", &[ce.find(he).unwrap()], &[], None)?;
    let fq = consequent(cx, q);
    ce.facts.push((fq, q));
    let nil = cx.app_n(env, "NIL", &[])?;
    let tru = cx.app_n(env, "T", &[])?;
    let lin = Lin { env: &self.lg.env };
    let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: &[], missed: Default::default(), laws: &self.st.law_hyps };
    let Some(pnil) = lin.refute_ctx(cx, &ce, nil, &mut k)? else { return Ok(None) };
    // holds (IF e NIL T), by cases on e: NOT e
    let env = &self.lg.env;
    let fe = ce.find(he).unwrap();
    let e1 = env.use_thm(cx, "IF_hd", &[fe], &[("b", nil), ("c", tru)], None)?;
    let i1 = env.use_thm(cx, "holdseqd", &[e1], &[], None)?;
    let h1 = env.use_thm(cx, "mpbird", &[i1, pnil], &[], None)?;
    let fne = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", nhe)], None)?;
    let e2 = env.use_thm(cx, "IF_nhd", &[fne], &[("b", nil), ("c", tru)], None)?;
    let h2 = env.use_thm(cx, "holds_eqT", &[e2], &[], None)?;
    let et = env.use_thm(cx, "exp", &[h1], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[h2], &[], None)?;
    let r = env.use_thm(cx, "casesd", &[et, ef], &[], None)?;
    let ne = cx.app_n(env, "NOT", &[e])?;
    let hn = pf::holds(env, cx, ne)?;
    let target = pf::im(env, cx, c.g, hn)?;
    let r = env.conv(cx, target, r);
    let p = env.use_thm(cx, "NOT_e", &[r], &[], None)?;
    Ok(Some((nil, p)))
  }

  /// `(EQUAL x y)` for calls of one function whose arguments differ only in
  /// numbers the arithmetic shows equal, as `(take m l)` and `(take (- m n) l)`
  /// with `n` at most 0: `y`'s numbers rewritten to `x`'s (congruence, with
  /// linear arithmetic deciding the equalities), then `(EQUAL x x)`.
  fn equal_by_congruence(&mut self, cx: &mut Ctx, c: &Context, e: E, x: E, y: E) -> KResult<Option<(E, P)>> {
    if !self.st.goal_simp {
      return Ok(None);
    }
    let same_head = |cx: &Ctx, a: E, b: E| matches!((cx.node(a), cx.node(b)), (Node::App(f, xs), Node::App(g, ys)) if f == g && xs.len() == ys.len() && !xs.is_empty());
    if !same_head(cx, x, y) {
      return Ok(None);
    }
    // the differing subterms, pairs of numbers
    let mut pairs: Vec<(E, E)> = vec![];
    let mut todo = vec![(x, y)];
    while let Some((a, b)) = todo.pop() {
      if a == b {
        continue;
      }
      if pairs.len() >= 4 {
        return Ok(None);
      }
      let nums = self.num_proof(cx, c, a)?.is_some() && self.num_proof(cx, c, b)?.is_some();
      if nums {
        pairs.push((a, b));
        continue;
      }
      if !same_head(cx, a, b) {
        return Ok(None);
      }
      let (Node::App(_, xs), Node::App(_, ys)) = (cx.node(a).clone(), cx.node(b).clone()) else { unreachable!() };
      todo.extend(xs.iter().copied().zip(ys.iter().copied()));
    }
    if pairs.is_empty() {
      return Ok(None);
    }
    let mut rw: HashMap<E, (E, P)> = HashMap::new();
    for (a, b) in pairs {
      // G -> b = a
      let Some((_, q)) = self.equal_by_bounds(cx, c, b, a)? else { return Ok(None) };
      let env = &self.lg.env;
      let h = env.use_thm(cx, "holds_eqT", &[q], &[], None)?;
      let ba = env.use_thm(cx, "holds_EQUAL", &[h], &[], None)?;
      rw.insert(b, (a, ba));
    }
    // y with its numbers rewritten to x's is x
    let env = &self.lg.env;
    let Some((y2, py)) = pf::congr(env, cx, c.g, y, &rw)? else { return Ok(None) };
    if y2 != x {
      return Ok(None);
    }
    // (EQUAL x y) = (EQUAL x x), then EQUAL_id
    let to = cx.app_n(env, "EQUAL", &[x, x])?;
    let q = pf::cong_app(env, cx, c.g, self.tid("EQUAL"), &[x, y], &[None, Some((y2, py))])?.1;
    let _ = e;
    self.then(cx, c, to, q)
  }

  /// `G -> (EQUAL a b) = T` for numbers with `~(a < b)` and `~(b < a)` (trichotomy); or None.
  fn equal_by_bounds(&mut self, cx: &mut Ctx, c: &Context, a: E, b: E) -> KResult<Option<(E, P)>> {
    let Some(na) = self.num_proof(cx, c, a)? else { return Ok(None) };
    let Some(nb) = self.num_proof(cx, c, b)? else { return Ok(None) };
    let lin = Lin { env: &self.lg.env };
    let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: if self.rules_on() { &self.st.rules } else { &[] }, missed: Default::default(), laws: &self.st.law_hyps };
    let env = &self.lg.env;
    let mut hs = vec![];
    for (x, y) in [(a, b), (b, a)] {
      let lt = cx.app_n(env, "LT", &[x, y])?;
      let Some(p) = lin.prove_lt(cx, c, lt, false, &mut k, true)? else { return Ok(None) };
      let n = env.use_thm(cx, "NOT_holds", &[p], &[], None)?;
      hs.push(env.use_thm(cx, "NOT_hd", &[n], &[], None)?);
    }
    let e = crate::linear::trich_eq(env, cx, c.g, a, b, na, nb, hs[0], hs[1])?;
    let h = env.use_thm(cx, "eq_holds", &[e], &[], None)?;
    let bl = env.use_thm(cx, "bool_EQUAL", &[], &[("a", a), ("b", b)], None)?;
    let q = env.use_thm(cx, "hd_bool", &[bl, h], &[], None)?;
    Ok(Some((cx.app_n(env, "T", &[])?, q)))
  }

  /// `G -> e = T` (true) or `G -> e = NIL` (false) for e = (LT x y), by linear
  /// arithmetic; with a disequality among the facts, by cases on it.
  fn lt_decide(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(bool, P)>> {
    let key = self.arith_key(cx, c, e, 0);
    if self.st.arith_failed.contains(&key) {
      return Ok(None);
    }
    let r = self.lt_decide1(cx, c, e)?;
    if r.is_none() {
      self.st.arith_failed.insert(key);
    }
    Ok(r)
  }

  /// The key of an arithmetic question: its context's facts (as formulas) and goal.
  fn arith_key(&self, cx: &Ctx, c: &Context, e: E, kind: u8) -> (u64, Vec<E>, E, u8) {
    let mut fs: Vec<E> = c.facts.iter().map(|(f, _)| *f).collect();
    fs.sort();
    fs.dedup();
    // (at the top, with cited rules while relieving, without them)
    let rel = if self.st.relieving == 0 { 0 } else if self.rules_on() { 1 } else { 2 };
    (cx.id, fs, e, kind * 3 + rel)
  }

  fn lt_decide1(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(bool, P)>> {
    let mut missed = vec![];
    if let Some(r) = self.lt_decide2(cx, c, e, &mut missed)? {
      return Ok(Some(r));
    }
    // a type lemma's condition that is no fact (such as `(p_List_Nat (list 1 2 3))`):
    // by the closing step, rules off; then once more with it as a fact
    if self.st.relieving > 0 || missed.is_empty() {
      return Ok(None);
    }
    let mut c2 = c.clone();
    let saved = (std::mem::take(&mut self.st.rules), self.st.relieving);
    self.st.relieving = 1;
    for &h in missed.iter().take(4) {
      if let Ok(Ok(p)) = self.prove(cx, c, h) {
        let hf = pf::holds(&self.lg.env, cx, h)?;
        c2.facts.push((hf, p));
      }
    }
    (self.st.rules, self.st.relieving) = saved;
    if c2.facts.len() == c.facts.len() {
      return Ok(None);
    }
    self.lt_decide2(cx, &c2, e, &mut vec![])
  }

  fn lt_decide2(&mut self, cx: &mut Ctx, c: &Context, e: E, missed: &mut Vec<E>) -> KResult<Option<(bool, P)>> {
    let Node::App(_, xs) = cx.node(e).clone() else { return Ok(None) };
    let lin = Lin { env: &self.lg.env };
    let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: if self.rules_on() { &self.st.rules } else { &[] }, missed: Default::default(), laws: &self.st.law_hyps };
    for want in [true, false] {
      if let Some(p) = lin.prove_lt(cx, c, e, want, &mut k, true)? {
        return Ok(Some((want, p)));
      }
    }
    let env = &self.lg.env;
    let has_ne = c.facts.iter().any(|&(f, _)| match cx.node(f) {
      Node::App(h, xs) if *h == env.term_id("not") => matches!(cx.node(xs[0]), Node::App(h2, ys) if *h2 == env.term_id("holds") && matches!(cx.node(ys[0]), Node::App(h3, _) if *h3 == env.term_id("EQUAL"))),
      _ => false,
    });
    if has_ne {
      for want in [true, false] {
        let goal = if want { e } else { cx.app_n(env, "NOT", &[e])? };
        if let Some(pg) = lin.refute_ctx(cx, c, goal, &mut k)? {
          let p = if want {
            let b = env.use_thm(cx, "LT_bool", &[], &[("a", xs[0]), ("b", xs[1])], None)?;
            env.use_thm(cx, "hd_bool", &[b, pg], &[], None)?
          } else {
            env.use_thm(cx, "NOT_e", &[pg], &[], None)?
          };
          return Ok(Some((want, p)));
        }
      }
    }
    missed.extend(k.missed.into_inner());
    Ok(None)
  }

  /// `G -> (ACL2_COUNT t) = t` for a natural number t.
  fn count_nat(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<(E, P)>> {
    let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: &[], missed: Default::default(), laws: &self.st.law_hyps };
    let Some(pi) = int_proof(&mut k, cx, c, t, 0)? else { return Ok(None) };
    let nn = k.nonneg(cx, c, t)?;
    let pn = match nn {
      Some(p) => self.lg.env.use_thm(cx, "NOT_hd", &[p], &[], None)?,
      None => {
        let z = cx.app_n(&self.lg.env, "ZERO", &[])?;
        let lt = cx.app_n(&self.lg.env, "LT", &[t, z])?;
        let Some((false, p)) = self.lt_decide(cx, c, lt)? else { return Ok(None) };
        let n = self.lg.env.use_thm(cx, "NOT_holds", &[p], &[], None)?;
        self.lg.env.use_thm(cx, "NOT_hd", &[n], &[], None)?
      }
    };
    let env = &self.lg.env;
    let u = |cx: &mut Ctx, n: &str, hs: &[P], sub: &[(&str, E)]| env.use_thm(cx, n, hs, sub, None);
    let d = u(cx, "ACL2_COUNT_def", &[], &[("a", t)])?;
    let d = pf::a1i(env, cx, d, c.g)?;
    // IF (CONSP t) X Y = Y: an integer is no cons
    let rhs = cx.concl_rhs(d, env);
    let Node::App(_, i1) = cx.node(rhs).clone() else { return Ok(None) };
    let nc = u(cx, "ACL2_NUMBERP_CONSP", &[], &[("a", t)])?;
    let nc = pf::a1i(env, cx, nc, c.g)?;
    let ri = u(cx, "int_rat", &[pi], &[])?;
    let num = u(cx, "rat_num", &[ri], &[])?;
    let nc = u(cx, "IMPLIES_mp", &[nc, num], &[])?;
    let nc = u(cx, "NOT_hd", &[nc], &[])?;
    let e1 = u(cx, "IF_nhd", &[nc], &[("b", i1[1]), ("c", i1[2])])?;
    // IF (RATIONALP t) (IF (INTEGERP t) (INTEGER_ABS t) Z) W
    let Node::App(_, i2) = cx.node(i1[2]).clone() else { return Ok(None) };
    let e2 = u(cx, "IF_hd", &[ri], &[("b", i2[1]), ("c", i2[2])])?;
    let Node::App(_, i3) = cx.node(i2[1]).clone() else { return Ok(None) };
    let e3 = u(cx, "IF_hd", &[pi], &[("b", i3[1]), ("c", i3[2])])?;
    // INTEGER_ABS t = IF (INTEGERP t) (IF (LT t 0) (- t) t) 0 = t
    let abs = i3[1];
    let ua = env.unfold(cx, abs, None)?;
    let Node::App(_, i4) = cx.node(ua).clone() else { return Ok(None) };
    let e4 = u(cx, "IF_hd", &[pi], &[("b", i4[1]), ("c", i4[2])])?;
    let Node::App(_, i5) = cx.node(i4[1]).clone() else { return Ok(None) };
    let e5 = u(cx, "IF_nhd", &[pn], &[("b", i5[1]), ("c", i5[2])])?;
    let e45 = pf::eqtrd(env, cx, Some(e4), Some(e5))?.unwrap();
    let eqa = pf::eq(env, cx, abs, t)?;
    let target = pf::im(env, cx, c.g, eqa)?;
    let e45 = env.conv(cx, target, e45);
    let mut p = pf::eqtrd(env, cx, Some(d), Some(e1))?;
    for q in [e2, e3, e45] {
      p = pf::eqtrd(env, cx, p, Some(q))?;
    }
    Ok(Some((t, p.unwrap())))
  }

  /// Is `e` a positive numeral (ONE or (BINARY_PLUS ONE n))?
  fn numeral(&self, cx: &Ctx, e: E) -> bool {
    match cx.node(e) {
      Node::App(t, xs) if *t == self.tid("ONE") => xs.is_empty(),
      Node::App(t, xs) if *t == self.tid("BINARY_PLUS") => self.is(cx, xs[0], "ONE") && self.numeral(cx, xs[1]),
      _ => false,
    }
  }

  /// `G -> (* k x) = (+ (FIX x) (* n x))` for k = (+ 1 n), or `(FIX x)` for k = 1
  /// (also with the numeral second): multiplication by a constant as a sum.
  fn star_numeral(&mut self, cx: &mut Ctx, c: &Context, a: E, b: E) -> KResult<Option<(E, P)>> {
    let env = &self.lg.env;
    let g = c.g;
    // `G -> eq` from a closed theorem `holds (EQUAL l r)`
    let eqn = |cx: &mut Ctx, name: &str, sub: &[(&str, E)]| -> KResult<P> {
      let p = env.use_thm(cx, name, &[], sub, None)?;
      let p = pf::a1i(env, cx, p, g)?;
      env.use_thm(cx, "holds_EQUAL", &[p], &[], None)
    };
    let (k, x, pre) = if self.numeral(cx, a) {
      (a, b, None)
    } else if self.numeral(cx, b) {
      (b, a, Some(eqn(cx, "STAR_comm", &[("a", a), ("b", b)])?))
    } else {
      return Ok(None);
    };
    let (to, p) = if self.is(cx, k, "ONE") {
      let p = eqn(cx, "STAR_1", &[("a", x)])?;
      (cx.app_n(env, "FIX", &[x])?, p)
    } else {
      let Node::App(_, ks) = cx.node(k).clone() else { unreachable!() };
      let (one, n) = (ks[0], ks[1]);
      let p1 = eqn(cx, "STAR_comm", &[("a", k), ("b", x)])?;
      let p2 = eqn(cx, "STAR_PLUS", &[("a", x), ("b", one), ("c", n)])?;
      let p3 = eqn(cx, "STAR_comm", &[("a", x), ("b", one)])?;
      let p4 = eqn(cx, "STAR_1", &[("a", x)])?;
      let p34 = pf::eqtrd(env, cx, Some(p3), Some(p4))?.unwrap();
      let p5 = eqn(cx, "STAR_comm", &[("a", x), ("b", n)])?;
      let sum = env.use_thm(cx, "BINARY_PLUSeqd", &[p34, p5], &[], None)?;
      let p = pf::eqtrd(env, cx, Some(p1), Some(p2))?;
      let p = pf::eqtrd(env, cx, p, Some(sum))?.unwrap();
      let fx = cx.app_n(env, "FIX", &[x])?;
      let nx = cx.app_n(env, "BINARY_STAR", &[n, x])?;
      (cx.app_n(env, "BINARY_PLUS", &[fx, nx])?, p)
    };
    let p = pf::eqtrd(env, cx, pre, Some(p))?.unwrap();
    Ok(Some((to, p)))
  }

  /// The def whose nested openings an opening of `t` counts as: the first
  /// of its mutual group when the group was admitted by its members'
  /// measures (they call each other with no structure to stop at, so the
  /// limit is the group's), else `t`.
  fn open_key(&self, t: u32) -> u32 {
    match self.lg.st.groups.get(&t) {
      Some(g) if !self.lg.st.measured.contains_key(&t) => g[0],
      _ => t,
    }
  }

  /// The defs whose calls in `f`'s body its opening rule looks at: `f`'s
  /// group when admitted by its members' measures (see [`Prover::open_key`]).
  fn open_group(&self, f: u32) -> Vec<u32> {
    match self.lg.st.groups.get(&f) {
      Some(g) if !self.lg.st.measured.contains_key(&f) => g.clone(),
      _ => vec![f],
    }
  }

  /// Open a recursive def by its `_def` equation, when Provable Lisp's rule allows:
  /// every constructor test guarding one of its own calls must be decided.
  fn open_rec(&mut self, cx: &mut Ctx, c: &Context, e: E, t: u32, def_thm: u32) -> KResult<Option<(E, P)>> {
    let Node::App(_, args) = cx.node(e).clone() else { return Ok(None) };
    // nested openings of the same def on one path are limited (as in the JS),
    // except on values (an admitted def's evaluation ends)
    fn ground(cx: &Ctx, e: E) -> bool {
      match cx.node(e) {
        Node::App(_, xs) => xs.iter().all(|&a| ground(cx, a)),
        _ => false,
      }
    }
    // (or on a value built by a constructor, at the argument it recurses on:
    // the calls in its body are then on its parts)
    let built = self.lg.st.measured.get(&t).is_some_and(|&k| match cx.node(args[k]) {
      Node::App(h, _) => {
        let n = self.lg.env.terms[*h as usize].name.as_str();
        n == "CONS" || n == "NIL" || n.starts_with("Q_")
      }
      _ => false,
    });
    // (and at most 32 deep even so: under contradictory facts a test can be
    // decided the wrong way, and the evaluation need not end)
    let n = self.st.opened.get(&self.open_key(t)).copied().unwrap_or(0);
    let forced = self.expanded(cx, e)?;
    if n >= 32 || (n >= 3 && !built && !forced && !args.iter().all(|&a| ground(cx, a))) {
      return Ok(None);
    }
    let env = &self.lg.env;
    let thm = &env.thms[def_thm as usize];
    let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(args.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let q = env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
    let body = cx.concl_rhs(q, env);
    // a type predicate opens when its shape test is decided; a def, when every
    // constructor test guarding one of its calls is
    let pred = env.terms[t as usize].name.starts_with("p_");
    // (the predicate of a record of a type group, as `(Bind Expr)`, opens as a
    // non-recursive one does: it has one shape, and its calls are of the
    // group's other predicates, which open when their shape test is decided)
    let record = pred && self.lg.st.groups.contains_key(&t) && self.lg.st.pred_types.iter().any(|(ty, p)| *p == t && matches!(ty, crate::types::Ty::Con(n, _) if self.lg.prog.types.get(n).is_some_and(|d| d.ctors.len() == 1)));
    let blocked = if record { false } else if pred { self.top_undecided(cx, c, body)? } else { self.undecided_guard(cx, c, body, t)? };
    if std::env::var("PROVABLE_DEBUG_OPEN").is_ok() {
      let env = &self.lg.env;
      eprintln!("[open] blocked={blocked} {} => {}", env.show(cx, e), env.show(cx, body).chars().take(400).collect::<String>());
    }
    if blocked && !forced {
      return Ok(None);
    }
    if !forced && !built && !pred && !args.iter().all(|&a| ground(cx, a)) && self.st.leaf_top.as_ref().is_some_and(|x| x.0 == cx.id) && !self.calls_on_top(cx, c, e, body, t)? {
      if std::env::var("PROVABLE_DEBUG_OPEN").is_ok() {
        eprintln!("[open] kept closed (calls off the top clause): {}", self.lg.env.show(cx, e));
      }
      return Ok(None);
    }
    let q = pf::a1i(&self.lg.env, cx, q, c.g)?;
    self.st.last_open = Some(t);
    *self.st.open_counts.entry(t).or_insert(0) += 1;
    Ok(Some((body, q)))
  }

  /// In an induction step's leaf: may the call `e` of `f`, `body` its
  /// opened form, open? When it is no side of an induction hypothesis's
  /// equality, or the recursive calls of `f` in `body` (on the branches its
  /// tests leave) are on terms of the top clause there, at the argument `f`
  /// is measured on (every value argument, for a lexicographic order):
  /// ACL2's `all-args-occur-in-top-clausep`.
  fn calls_on_top(&mut self, cx: &mut Ctx, c: &Context, e: E, body: E, f: u32) -> KResult<bool> {
    let Some((id, top, sides)) = self.st.leaf_top.take() else { return Ok(true) };
    let measured = |p: &Self, xs: &[E]| -> Vec<E> {
      match p.lg.st.measured.get(&f) {
        Some(&k) => vec![xs[k]],
        None => xs[p.lg.st.nfun.get(&f).copied().unwrap_or(0)..].to_vec(),
      }
    };
    let mut stack = if sides.contains(&e) { vec![body] } else { vec![] };
    let mut ok = true;
    let mut res = Ok(());
    while let Some(y) = stack.pop() {
      let Node::App(t, xs) = cx.node(y).clone() else { continue };
      if t == self.tid("IF") {
        match self.test_value(cx, c, xs[0]) {
          Ok(Some(true)) => stack.push(xs[1]),
          Ok(Some(false)) => stack.push(xs[2]),
          Ok(None) => stack.extend([xs[0], xs[1], xs[2]]),
          Err(err) => {
            res = Err(err);
            break;
          }
        }
        continue;
      }
      if t == f && !measured(self, &xs).iter().all(|m| top.contains(m)) {
        ok = false;
        break;
      }
      stack.extend(xs.iter().copied());
    }
    self.st.leaf_top = Some((id, top, sides));
    res.map(|_| ok)
  }

  /// Is `e` one of the `:expand` terms, at the current case?
  fn expanded(&mut self, cx: &mut Ctx, e: E) -> KResult<bool> {
    for x in self.st.expand.clone() {
      let x = self.here(cx, x)?;
      // (its sums and products as the simplifier orders them)
      if x == e || (Lin { env: &self.lg.env }).arith_form(cx, x)? == e {
        return Ok(true);
      }
    }
    Ok(false)
  }

  /// Is the top test of `body` (an IF) undecided?
  fn top_undecided(&mut self, cx: &mut Ctx, c: &Context, body: E) -> KResult<bool> {
    let Node::App(t, xs) = cx.node(body).clone() else { return Ok(false) };
    if t != self.tid("IF") {
      return Ok(false);
    }
    Ok(self.test_value(cx, c, xs[0])?.is_none())
  }

  /// The value of a test: by the facts, or by simplifying it without opening recursive defs.
  fn test_value(&mut self, cx: &mut Ctx, c: &Context, test: E) -> KResult<Option<bool>> {
    // (a constant test, as `(and false ..)` leaves, is decided)
    if self.is(cx, test, "T") {
      return Ok(Some(true));
    }
    if self.is(cx, test, "NIL") {
      return Ok(Some(false));
    }
    if let Some((pos, _)) = self.decided(cx, c, test)? {
      return Ok(Some(pos));
    }
    let r = self.simp_quiet(cx, c, test)?;
    Ok(match r {
      Some(x) if self.is(cx, x, "T") => Some(true),
      Some(x) if self.is(cx, x, "NIL") => Some(false),
      Some(x) => self.decided(cx, c, x)?.map(|d| d.0),
      None => None,
    })
  }

  /// Does an undecided constructor test guard a call of `f` in `body`?
  fn undecided_guard(&mut self, cx: &mut Ctx, c: &Context, body: E, f: u32) -> KResult<bool> { self.undecided_guard_at(cx, c, body, f, true) }

  /// (`top`: the def's outermost test, which guards whatever its form.)
  fn undecided_guard_at(&mut self, cx: &mut Ctx, c: &Context, body: E, f: u32, top: bool) -> KResult<bool> {
    let fs = self.open_group(f);
    let calls = |cx: &Ctx, y: E| -> bool {
      fn go(cx: &Ctx, y: E, fs: &[u32]) -> bool { matches!(cx.node(y), Node::App(t, xs) if fs.contains(t) || xs.iter().any(|&a| go(cx, a, fs))) }
      go(cx, y, &fs)
    };
    let Node::App(t, xs) = cx.node(body).clone() else { return Ok(false) };
    if t != self.tid("IF") {
      return Ok(false);
    }
    let (test, b, d) = (xs[0], xs[1], xs[2]);
    let v = self.test_value(cx, c, test)?;
    match v {
      Some(true) => self.undecided_guard_at(cx, c, b, f, false),
      Some(false) => self.undecided_guard_at(cx, c, d, f, false),
      // (inside a match case, only constructor tests guard: an `if` there does not)
      None => {
        if !(top || self.shape_test(cx, test)) || !(calls(cx, b) || calls(cx, d)) {
          return Ok(false);
        }
        // (a call under a test decided against it is no call: `(drop n nil)`
        // opens, its calls being under `(consp nil)`)
        // (nor is a call that the test itself is about, as in `(match (f xs) ..)`
        // whose cases use the parts of `(f xs)`: the test does not guard
        // it, it is evaluated whatever the test says)
        let mut tested = vec![];
        fn calls_in(cx: &Ctx, y: E, fs: &[u32], out: &mut Vec<E>) {
          if let Node::App(t, xs) = cx.node(y) {
            if fs.contains(t) {
              out.push(y);
            }
            xs.iter().for_each(|&a| calls_in(cx, a, fs, out));
          }
        }
        calls_in(cx, test, &fs, &mut tested);
        Ok(self.live_call(cx, c, b, f, &tested)? || self.live_call(cx, c, d, f, &tested)?)
      }
    }
  }

  /// Does `y` contain a call of `f` that is not under a test decided against it?
  /// (`tested`: calls to leave out, those the guarding test is about.)
  fn live_call(&mut self, cx: &mut Ctx, c: &Context, y: E, f: u32, tested: &[E]) -> KResult<bool> {
    let Node::App(t, xs) = cx.node(y).clone() else { return Ok(false) };
    if tested.contains(&y) {
      return Ok(false);
    }
    if t == f || self.open_key(t) == self.open_key(f) {
      return Ok(true);
    }
    if t == self.tid("IF") {
      match self.test_value(cx, c, xs[0])? {
        Some(true) => return self.live_call(cx, c, xs[1], f, tested),
        Some(false) => return self.live_call(cx, c, xs[2], f, tested),
        None => {}
      }
    }
    for a in xs.iter() {
      if self.live_call(cx, c, *a, f, tested)? {
        return Ok(true);
      }
    }
    Ok(false)
  }

  /// What `e` is as a side of an equation ([`crate::rules::orient`]).
  fn side(&self, cx: &Ctx, e: E) -> Side {
    fn value(env: &crate::kernel::Env, cx: &Ctx, e: E) -> bool {
      let Node::App(h, xs) = cx.node(e) else { return false };
      let n = env.terms[*h as usize].name.as_str();
      match n {
        "CONS" | "BINARY_PLUS" | "UNARY_MINUS" => xs.iter().all(|&x| value(env, cx, x)),
        "ZERO" | "ONE" | "NIL" | "T" => xs.is_empty(),
        // (any constant: a tag, a literal, and a constant of the theory)
        _ => xs.is_empty(),
      }
    }
    match cx.node(e) {
      _ if value(&self.lg.env, cx, e) => Side::Value,
      Node::App(..) => Side::Term,
      _ => Side::Var,
    }
  }

  /// The direction a hypothesis `(= a b)` rewrites in, as an equation of the context.
  fn orient(&self, cx: &Ctx, a: E, b: E) -> Orient {
    if a == b {
      return Orient::Neither;
    }
    crate::rules::orient(self.side(cx, a), self.side(cx, b), pf::contains(cx, b, a), false)
  }

  /// Is `t` a constructor test: CONSP, a tag comparison, and their combinations?
  pub(crate) fn is_shape_test(&self, cx: &Ctx, t: E) -> bool { self.shape_test(cx, t) }

  fn shape_test(&self, cx: &Ctx, t: E) -> bool {
    let Node::App(h, xs) = cx.node(t) else { return false };
    match self.lg.env.terms[*h as usize].name.as_str() {
      "CONSP" | "T" | "NIL" => true,
      "NOT" => self.shape_test(cx, xs[0]),
      "IF" | "AND" | "OR" => xs.iter().all(|&a| self.shape_test(cx, a)),
      "EQUAL" => xs.iter().any(|&a| matches!(cx.node(a), Node::App(g, ys) if ys.is_empty() && (self.lg.env.terms[*g as usize].name.starts_with("Q_") || *g == self.tid("NIL")))),
      _ => false,
    }
  }

  /// The simplified form of `e` with no recursive def opened (proof dropped).
  fn simp_quiet(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<E>> {
    let saved = std::mem::replace(&mut self.st.quiet, true);
    let r = self.simp(cx, c, e);
    self.st.quiet = saved;
    Ok(r?.map(|x| x.0))
  }

  // -------------------------------------------------------------------------
  // closing

  /// `G -> holds goal`, by simplifying it to `T` or to a fact; or the stuck form.
  pub fn prove(&mut self, cx: &mut Ctx, c: &Context, goal: E) -> KResult<Result<P, E>> {
    // (NOT (NOT a)): a is proved, as it is when stated plainly (otherwise
    // a is assumed false and only a contradiction closes the case: its
    // inner tests are not split on, and an induction hypothesis does not
    // rewrite it)
    if let Node::App(t, xs) = cx.node(goal).clone() {
      if t == self.tid("NOT") {
        if let Node::App(t2, ys) = cx.node(xs[0]).clone() {
          if t2 == t {
            let before = (self.st.wf.clone(), self.st.stuck_at.clone(), self.st.last_stuck);
            return Ok(match self.prove(cx, c, ys[0])? {
              Ok(p) => {
                let env = &self.lg.env;
                let q = env.use_thm(cx, "NOT_of_hd", &[p], &[], None)?;
                Ok(env.use_thm(cx, "nhd_NOT", &[q], &[], None)?)
              }
              // (failing that, as it stands: a assumed false, its pushed
              // clauses with `(NOT a)` a hypothesis, which the other
              // hypotheses are rewritten against; the checkpoints, should
              // this fail too, are the plain statement's)
              Err(s) => {
                let after = (std::mem::replace(&mut self.st.wf, before.0), std::mem::replace(&mut self.st.stuck_at, before.1), std::mem::replace(&mut self.st.last_stuck, before.2));
                match self.prove1(cx, c, goal)? {
                  Ok(p) => Ok(p),
                  Err(_) => {
                    (self.st.wf, self.st.stuck_at, self.st.last_stuck) = after;
                    Err(s)
                  }
                }
              }
            });
          }
        }
      }
    }
    self.prove1(cx, c, goal)
  }

  /// [`Prover::prove`], of a goal as it stands.
  fn prove1(&mut self, cx: &mut Ctx, c: &Context, goal: E) -> KResult<Result<P, E>> {
    let hg = pf::holds(&self.lg.env, cx, goal)?;
    if let Some(p) = self.contradiction(cx, c, hg)? {
      return Ok(Ok(p));
    }
    // (a goal that is a fact as it stands)
    if let Some(p) = c.find(hg) {
      return Ok(Ok(p));
    }
    let saved = std::mem::replace(&mut self.st.goal_simp, true);
    let r = self.simp(cx, c, goal);
    self.st.goal_simp = saved;
    let r = r?;
    let (g2, p) = match r {
      Some((g2, p)) => (g2, Some(p)),
      None => (goal, None),
    };
    let env = &self.lg.env;
    if self.is(cx, g2, "T") {
      let p = match p {
        Some(p) => p,
        None => pf::refl(env, cx, c.g, goal)?,
      };
      return Ok(Ok(env.use_thm(cx, "holds_eqT", &[p], &[], None)?));
    }
    let hg = pf::holds(env, cx, g2)?;
    let found = match c.find(hg) {
      Some(f) => Some(f),
      None => self.by_rule(cx, c, g2)?,
    };
    let found = match found {
      Some(f) => Some(f),
      None => self.prove_stuck(cx, c, g2)?,
    };
    // By contradiction: the goal assumed false, the facts must contradict.
    // A hypothesis that the goal's negation decides (an inequality for the
    // arithmetic, the two sides of a disequality) is then used, as when the
    // statement is written by its contrapositive; in ACL2 every literal is
    // rewritten with the others' negations assumed. Once, at the stuck
    // goal, before it is pushed.
    let found = match found {
      Some(f) => Some(f),
      None if !self.st.refuting && self.st.relieving == 0 && !self.st.quiet && !c.absurd && matches!(cx.node(g2), Node::App(h, _) if *h != self.tid("IF") && *h != self.tid("NIL") && *h != self.tid("NOT")) => {
        let env = &self.lg.env;
        let n1 = cx.app_n(env, "NOT", &[g2])?;
        let n2 = cx.app_n(env, "NOT", &[n1])?;
        let saved = (self.st.stuck_at.clone(), self.st.last_stuck, std::mem::replace(&mut self.st.wf.on, false), self.st.split_count);
        self.st.refuting = true;
        let r = self.prove1(cx, c, n2);
        self.st.refuting = false;
        self.st.wf.on = saved.2;
        match r {
          Ok(Ok(q)) => {
            let env = &self.lg.env;
            let q = env.use_thm(cx, "NOT_hd", &[q], &[], None)?;
            Some(env.use_thm(cx, "NOT_nhd", &[q], &[], None)?)
          }
          // (stuck, or an error of the attempt, as its depth limit: the
          // goal is stuck as it was)
          Ok(Err(_)) | Err(_) => {
            (self.st.stuck_at, self.st.last_stuck, self.st.split_count) = (saved.0, saved.1, saved.3);
            None
          }
        }
      }
      None => None,
    };
    let found = match found {
      Some(f) => Some(f),
      None => self.wf_hook(cx, c, g2)?,
    };
    let found = match found {
      Some(f) => f,
      None => return Ok(Err(self.st.last_stuck.take().unwrap_or(g2))),
    };
    let env = &self.lg.env;
    Ok(Ok(match p {
      Some(p) => {
        let iff = env.use_thm(cx, "holdseqd", &[p], &[], None)?;
        env.use_thm(cx, "mpbird", &[iff, found], &[], None)?
      }
      None => found,
    }))
  }

  /// `G -> b` when the facts contradict: `holds NIL`, `~ holds T`, or both `holds a` and `~ holds a`.
  pub fn contradiction(&mut self, cx: &mut Ctx, c: &Context, b: E) -> KResult<Option<P>> {
    let env = &self.lg.env;
    let (holds_t, not_t) = (env.term_id("holds"), env.term_id("not"));
    let nil = cx.app_n(env, "NIL", &[])?;
    let tru = cx.app_n(env, "T", &[])?;
    let h_nil = pf::holds(env, cx, nil)?;
    let h_t = pf::holds(env, cx, tru)?;
    // (a, ~a) as proofs of G -> a and G -> ~a
    let mut pair: Option<(E, P, P)> = None;
    let t_nil = pf::eq(env, cx, tru, nil)?;
    if let Some(p) = c.find(t_nil) {
      // T = NIL, against T_ne_NIL
      let ne = env.use_thm(cx, "T_ne_NIL", &[], &[], None)?;
      let nt = pf::not(env, cx, t_nil)?;
      let ne = env.conv(cx, nt, ne);
      let ne = pf::a1i(env, cx, ne, c.g)?;
      pair = Some((t_nil, p, ne));
    } else if let Some(p) = c.find(h_nil) {
      // holds NIL is NIL != NIL
      let e = pf::eq(env, cx, nil, nil)?;
      let ne = pf::not(env, cx, e)?;
      let target = pf::im(env, cx, c.g, ne)?;
      let pn = env.conv(cx, target, p);
      let pe = env.use_thm(cx, "eqid", &[], &[("a", nil)], None)?;
      let pe = pf::a1i(env, cx, pe, c.g)?;
      pair = Some((e, pe, pn));
    } else {
      let nht = pf::not(env, cx, h_t)?;
      if let Some(p) = c.find(nht) {
        let tn = env.use_thm(cx, "T_ne_NIL", &[], &[], None)?;
        let pt = env.conv(cx, h_t, tn);
        let pt = pf::a1i(env, cx, pt, c.g)?;
        pair = Some((h_t, pt, p));
      } else {
        for &(f, p) in &c.facts {
          if let Node::App(h, xs) = cx.node(f) {
            if *h == not_t && matches!(cx.node(xs[0]), Node::App(h2, _) if *h2 == holds_t) {
              if let Some(q) = c.find(xs[0]) {
                pair = Some((xs[0], q, p));
                break;
              }
            }
          }
        }
      }
    }
    let Some((a, pa, pna)) = pair else { return Ok(None) };
    let abs = env.use_thm(cx, "absurd", &[], &[("a", a), ("b", b)], None)?;
    let abs = pf::a1i(env, cx, abs, c.g)?;
    let r = env.use_thm(cx, "mpd", &[pna, abs], &[], None)?;
    Ok(Some(env.use_thm(cx, "mpd", &[pa, r], &[], None)?))
  }

  /// A test to split on, from the facts: the first part of a disjunction
  /// `holds (IF a T b)`, or the hypothesis of an implication (or an undecided
  /// `if` test inside it), when it is undecided and the other part is not
  /// known true.
  fn fact_disjunction(&mut self, cx: &mut Ctx, c: &Context) -> KResult<Option<E>> {
    let (holds_t, if_t, imp_t) = (self.tid("holds"), self.tid("IF"), self.tid("IMPLIES"));
    let not_t = self.tid("not");
    for &(f, _) in c.facts.iter().rev() {
      let Node::App(h, xs) = cx.node(f).clone() else { continue };
      // (a negated conjunction, ~ holds (IF a b NIL), is the implication a -> ~b)
      if h == not_t {
        let Node::App(h2, zs) = cx.node(xs[0]).clone() else { continue };
        if h2 != holds_t {
          continue;
        }
        let Node::App(i, ys) = cx.node(zs[0]).clone() else { continue };
        if i == if_t && self.is(cx, ys[2], "NIL") && !self.is(cx, ys[1], "NIL") && self.decided(cx, c, ys[0])?.is_none() && !matches!(self.decided(cx, c, ys[1])?, Some((false, _))) {
          return Ok(Some(ys[0]));
        }
        continue;
      }
      if h != holds_t {
        continue;
      }
      let Node::App(i, ys) = cx.node(xs[0]).clone() else { continue };
      let undecided = |s: &mut Self, cx: &mut Ctx, y: E| -> KResult<bool> { Ok(s.decided(cx, c, y)?.is_none()) };
      // (the other part not known true: undecided, or false, when the split's
      // other branch is a contradiction)
      let not_true = |s: &mut Self, cx: &mut Ctx, y: E| -> KResult<bool> { Ok(!matches!(s.decided(cx, c, y)?, Some((true, _)))) };
      // (an implication, `IMPLIES a b` or `(IF a b T)`: split on its hypothesis)
      if (i == imp_t && ys.len() == 2) || (i == if_t && self.is(cx, ys[2], "T") && !self.is(cx, ys[1], "T") && !self.is(cx, ys[1], "NIL")) {
        if undecided(self, cx, ys[0])? && not_true(self, cx, ys[1])? {
          // (a hypothesis with an undecided `if` test inside, as an opened
          // `tl` leaves: that test, so the hypothesis can simplify)
          if let Some(t) = self.inner_test(cx, c, ys[0])? {
            return Ok(Some(t));
          }
          return Ok(Some(ys[0]));
        }
        continue;
      }
      if i != if_t || !self.is(cx, ys[1], "T") || self.is(cx, ys[2], "NIL") || self.is(cx, ys[2], "T") {
        continue;
      }
      if undecided(self, cx, ys[0])? && not_true(self, cx, ys[2])? {
        return Ok(Some(ys[0]));
      }
    }
    // an arithmetic fact with an undecided `if` inside, as
    // (= (+ 1 (if (< a b) b a)) 5): its test, so the arithmetic can use it
    let (eq_t, lt_t) = (self.tid("EQUAL"), self.tid("LT"));
    let facts: Vec<E> = c.facts.iter().rev().map(|&(f, _)| f).collect();
    for f in facts {
      let Node::App(h, xs) = cx.node(f).clone() else { continue };
      let a = if h == holds_t {
        xs[0]
      } else if h == not_t {
        match cx.node(xs[0]).clone() {
          Node::App(h2, zs) if h2 == holds_t => zs[0],
          _ => continue,
        }
      } else {
        continue;
      };
      if !matches!(cx.node(a), Node::App(t, _) if *t == eq_t || *t == lt_t) {
        continue;
      }
      if let Some(t) = self.inner_test(cx, c, a)? {
        return Ok(Some(t));
      }
    }
    Ok(None)
  }

  /// A disjunction or implication among the facts with its first part
  /// unknown: the goal by cases on that part (at most two deep). Some(result)
  /// when it split.
  fn split_on_facts(&mut self, cx: &mut Ctx, c: &Context, g: E) -> KResult<Option<Option<P>>> {
    if self.st.fact_splits >= 2 {
      return Ok(None);
    }
    let Some(a) = self.fact_disjunction(cx, c)? else { return Ok(None) };
    self.st.fact_splits += 1;
    let r = self.prove_split_on(cx, c, g, a);
    self.st.fact_splits -= 1;
    match r? {
      Ok(p) => Ok(Some(Some(p))),
      Err(s) => {
        self.st.last_stuck = Some(s);
        Ok(Some(None))
      }
    }
  }

  /// `G -> holds g` for a simplified goal that is not T: an `IF` branch by
  /// branch, or a context whose arithmetic facts contradict. None, with the
  /// failing branch in `last_stuck`.
  fn prove_stuck(&mut self, cx: &mut Ctx, c: &Context, g: E) -> KResult<Option<P>> {
    let key = self.arith_key(cx, c, g, 1);
    if !self.st.arith_failed.contains(&key) {
      let lin = Lin { env: &self.lg.env };
      let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: if self.rules_on() { &self.st.rules } else { &[] }, missed: Default::default(), laws: &self.st.law_hyps };
      if let Some(p) = lin.refute_ctx(cx, c, g, &mut k)? {
        return Ok(Some(p));
      }
      // conditions of rules (cited inequalities, type lemmas) that are no
      // facts: by the closing step, rules off; then once more with them as facts
      let missed = k.missed.into_inner();
      if self.st.relieving == 0 && !missed.is_empty() {
        let mut c2 = c.clone();
        let saved = (std::mem::take(&mut self.st.rules), self.st.relieving);
        self.st.relieving = 1;
        for &h in missed.iter().take(4) {
          if let Ok(Ok(p)) = self.prove(cx, c, h) {
            let hf = pf::holds(&self.lg.env, cx, h)?;
            c2.facts.push((hf, p));
          }
        }
        (self.st.rules, self.st.relieving) = saved;
        if c2.facts.len() > c.facts.len() {
          let lin = Lin { env: &self.lg.env };
          let mut k = Known { env: &self.lg.env, type_rules: &self.st.type_rules, rules: &self.st.rules, missed: Default::default(), laws: &self.st.law_hyps };
          if let Some(p) = lin.refute_ctx(cx, &c2, g, &mut k)? {
            return Ok(Some(p));
          }
        }
      }
      self.st.arith_failed.insert(key);
    }
    let Node::App(t, xs) = cx.node(g).clone() else {
      // (a variable: only the facts can decide it)
      if let Some(p) = self.split_on_facts(cx, c, g)? {
        return Ok(p);
      }
      self.st.stuck_at = Some((cx.id, g, c.clone()));
      return Ok(None);
    };
    {
      // an IF inside the goal: split on its test (step 3 of the closing step)
      if let Some(test) = self.inner_test(cx, c, g)? {
        if self.st.depth < 1500 {
          self.st.depth += 1;
          let r = self.prove_split_on(cx, c, g, test);
          self.st.depth -= 1;
          match r? {
            Ok(p) => return Ok(Some(p)),
            Err(s) => {
              self.st.last_stuck = Some(s);
              return Ok(None);
            }
          }
        }
      }
    }
    if t != self.tid("IF") {
      if let Some(p) = self.split_on_facts(cx, c, g)? {
        return Ok(p);
      }
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        let env = &self.lg.env;
        let fs: Vec<String> = c.facts.iter().map(|(f, _)| env.show(cx, *f)).filter(|s| s.len() < 4000).collect();
        eprintln!("[stuck] {}\n  facts:\n    {}", env.show(cx, g), fs.join("\n    "));
      }
      self.st.stuck_at = Some((cx.id, g, c.clone()));
      self.st.last_stuck = Some(g);
      return Ok(None);
    }
    let (a, b, d) = (xs[0], xs[1], xs[2]);
    let ha = pf::holds(&self.lg.env, cx, a)?;
    let nha = pf::not(&self.lg.env, cx, ha)?;
    if self.is(cx, d, "NIL") {
      // (IF a b NIL) is (AND a b): prove a, then b with a assumed
      let pa = match self.prove(cx, c, a)? {
        Ok(p) => p,
        Err(s) => {
          self.st.last_stuck = Some(s);
          return Ok(None);
        }
      };
      let pb = if self.is(cx, b, "T") {
        let env = &self.lg.env;
        let t = env.use_thm(cx, "holds_T", &[], &[], None)?;
        pf::a1i(env, cx, t, c.g)?
      } else {
        let ct = self.assume(cx, c, ha)?;
        let pb = match self.prove(cx, &ct, b)? {
          Ok(p) => p,
          Err(s) => {
            self.st.last_stuck = Some(s);
            return Ok(None);
          }
        };
        let env = &self.lg.env;
        let e = env.use_thm(cx, "exp", &[pb], &[], None)?;
        env.use_thm(cx, "mpd", &[pa, e], &[], None)?
      };
      let env = &self.lg.env;
      let both = env.use_thm(cx, "AND_i", &[pa, pb], &[], None)?;
      let h = pf::holds(env, cx, g)?;
      let target = pf::im(env, cx, c.g, h)?;
      return Ok(Some(env.conv(cx, target, both)));
    }
    let ct = self.assume(cx, c, ha)?;
    let pb = match self.prove(cx, &ct, b)? {
      Ok(p) => p,
      // (a negation `(NOT a)` that assuming `a` did not refute: the stuck
      // case is the negation itself, not `false` with `a` a hypothesis)
      Err(_) if self.is(cx, b, "NIL") && self.is(cx, d, "T") => {
        self.st.stuck_at = Some((cx.id, g, c.clone()));
        self.st.last_stuck = Some(g);
        return Ok(None);
      }
      Err(s) => {
        self.st.last_stuck = Some(s);
        return Ok(None);
      }
    };
    let cf = self.assume(cx, c, nha)?;
    let pd = match self.prove(cx, &cf, d)? {
      Ok(p) => p,
      Err(s) => {
        self.st.last_stuck = Some(s);
        return Ok(None);
      }
    };
    // (IF a b d) is b where a holds, d where it does not
    let env = &self.lg.env;
    let fa = ct.find(ha).unwrap();
    let ea = env.use_thm(cx, "IF_hd", &[fa], &[("b", b), ("c", d)], None)?;
    let ia = env.use_thm(cx, "holdseqd", &[ea], &[], None)?;
    let pt = env.use_thm(cx, "mpbird", &[ia, pb], &[], None)?;
    let fna = cf.find(nha).unwrap();
    let eb = env.use_thm(cx, "IF_nhd", &[fna], &[("b", b), ("c", d)], None)?;
    let ib = env.use_thm(cx, "holdseqd", &[eb], &[], None)?;
    let pfp = env.use_thm(cx, "mpbird", &[ib, pd], &[], None)?;
    let et = env.use_thm(cx, "exp", &[pt], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[pfp], &[], None)?;
    Ok(Some(env.use_thm(cx, "casesd", &[et, ef], &[], None)?))
  }
}

impl Prover<'_, '_> {
  /// A term of the proof at the current case: in an induction on `v`, with `v := x`.
  fn here(&mut self, cx: &mut Ctx, mut e: E) -> KResult<E> {
    for (v, x) in self.st.subst_var.clone() {
      e = pf::replace(&self.lg.env, cx, e, v, x, &mut HashMap::new())?;
    }
    Ok(e)
  }

  /// `G -> holds goal` for a goal of the proof: its hypotheses (an
  /// `IMPLIES` chain) assumed, then the cited instances as facts, the `cases`
  /// splits, and the closing step.
  pub fn prove_leaf(&mut self, cx: &mut Ctx, c: &Context, goal: E) -> KResult<Result<P, E>> {
    let mut splits = vec![];
    for t in self.st.splits.clone() {
      splits.push(self.here(cx, t)?);
    }
    self.prove_split(cx, c, goal, &splits)
  }

  /// A case of the proof: the hypotheses assumed, the instances as facts, then the closing step.
  fn prove_case(&mut self, cx: &mut Ctx, c: &Context, goal: E) -> KResult<Result<P, E>> { self.prove_case_hyps(cx, c, goal, &mut vec![]) }

  /// (`hyps`: the literals of the hypotheses assumed so far, each with the
  /// range of the facts its hypothesis's assumption added, and those of them
  /// the other conjuncts of a conjunction give alone.)
  fn prove_case_hyps(&mut self, cx: &mut Ctx, c: &Context, goal: E, hyps: &mut Vec<(E, usize, usize, Vec<E>)>) -> KResult<Result<P, E>> {
    if let Node::App(t, xs) = cx.node(goal).clone() {
      if t == self.tid("IMPLIES") {
        let (a, b) = (xs[0], xs[1]);
        let ha = pf::holds(&self.lg.env, cx, a)?;
        // (simplified before it is assumed: its own equations would rewrite it to T)
        let saved = std::mem::replace(&mut self.st.goal_simp, false);
        let sa = self.simp(cx, c, a);
        self.st.goal_simp = saved;
        let sa = sa?;
        let mut ct = self.assume(cx, c, ha)?;
        if let Some((a2, eqp)) = sa {
          let pa = ct.find(ha).unwrap();
          let env = &self.lg.env;
          let eqp = env.use_thm(cx, "anwl", &[eqp], &[("b", ha)], None)?;
          let iff = env.use_thm(cx, "holdseqd", &[eqp], &[], None)?;
          let p2 = env.use_thm(cx, "mpbid", &[iff, pa], &[], None)?;
          let h2 = pf::holds(env, cx, a2)?;
          self.add_fact(cx, &mut ct, h2, p2, 0)?;
        }
        // (a conjunction is a literal for each conjunct, as in ACL2's clause)
        let mut xs = vec![];
        self.conjuncts(cx, a, &mut xs);
        if xs.len() >= 2 && xs.len() <= 8 {
          let mut news = vec![];
          for &x in &xs {
            let hx = pf::holds(&self.lg.env, cx, x)?;
            let cj = self.assume(cx, c, hx)?;
            news.push(cj.facts[c.facts.len()..].iter().map(|&(f, _)| f).collect::<Vec<E>>());
          }
          for (j, &x) in xs.iter().enumerate() {
            let keep: Vec<E> = news.iter().enumerate().filter(|&(k, _)| k != j).flat_map(|(_, n)| n.iter().copied()).collect();
            hyps.push((x, c.facts.len(), ct.facts.len(), keep));
          }
        } else {
          hyps.push((a, c.facts.len(), ct.facts.len(), vec![]));
        }
        let pb = match self.prove_case_hyps(cx, &ct, b, hyps)? {
          Ok(p) => p,
          Err(e) => return Ok(Err(e)),
        };
        return Ok(Ok(self.implies_intro(cx, c, a, b, pb)?));
      }
    }
    let mut c2 = c.clone();
    self.rewrite_hyps(cx, &mut c2, hyps)?;
    // the pending facts (case tests, induction hypotheses), the instances,
    // then the pending facts again: the hypotheses' conditions may be about
    // the instances, and the instances about the tests
    self.add_pending(cx, &mut c2)?;
    // (contradictory pending facts close the case: nothing is simplified under them)
    let hg = pf::holds(&self.lg.env, cx, goal)?;
    if let Some(p) = self.contradiction(cx, &c2, hg)? {
      return Ok(Ok(p));
    }
    if std::env::var("PROVABLE_DEBUG_INST").is_ok() {
      eprintln!("[case] {} facts; goal {}", c2.facts.len(), self.lg.env.show(cx, goal).chars().take(300).collect::<String>());
    }
    // the instances (of theorems, and of the interface laws) as closed proofs
    let mut closed: Vec<(P, u32)> = vec![];
    'inst: for (thm, args, hps, guards) in self.st.insts.clone() {
      for g in guards {
        let g = self.here(cx, g)?;
        if matches!(self.decided(cx, &c2, g)?, Some((false, _))) {
          continue 'inst;
        }
      }
      let mut a2 = vec![];
      for a in args {
        a2.push(self.here(cx, a)?);
      }
      let th = &self.lg.env.thms[thm as usize];
      let name = th.name.clone();
      let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(a2.iter().copied()).collect();
      let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
      closed.push((self.lg.env.use_thm(cx, &name, &hps, &sub, None)?, thm));
    }
    for (lp, vars, args) in self.st.law_insts.clone() {
      let mut p = lp;
      for (&v, &a) in vars.iter().zip(&args) {
        let a = self.here(cx, a)?;
        let env = &self.lg.env;
        let body = match cx.node(cx.concl(p)) {
          Node::App(_, xs) => xs[1],
          _ => unreachable!(),
        };
        let (_, sb) = pf::subst_eq(env, cx, v, a, body)?;
        let e1 = env.use_thm(cx, "eale", &[sb], &[], None)?;
        p = env.use_thm(cx, "ax_mp", &[e1, p], &[], None)?;
      }
      closed.push((p, u32::MAX));
    }
    for (p, thm) in closed {
      // (an instance that simplified to false closes the case)
      if let Some(q) = self.contradiction(cx, &c2, hg)? {
        return Ok(Ok(q));
      }
      let hx = cx.concl(p);
      let x = match cx.node(hx) {
        Node::App(_, xs) => xs[0],
        _ => unreachable!(),
      };
      let p = pf::a1i(&self.lg.env, cx, p, c.g)?;
      // simplified before it is a fact, and without its own lemma as a rule
      // (which would rewrite it to T)
      let (saved, held) = (self.st.rules.clone(), self.st.held.clone());
      let own: Vec<Rule> = saved.iter().filter(|r| r.thm != thm).cloned().collect();
      self.set_rules(own);
      let gs = std::mem::replace(&mut self.st.goal_simp, false);
      let s = self.simp(cx, &c2, x);
      self.st.goal_simp = gs;
      self.set_rules(saved.to_vec());
      self.st.held = held;
      if std::env::var("PROVABLE_DEBUG_INST").is_ok() {
        let sx = s.as_ref().ok().and_then(|o| o.as_ref()).map(|(y, _)| *y).unwrap_or(x);
        eprintln!("[inst] {}\n   => {}", self.lg.env.show(cx, x), self.lg.env.show(cx, sx));
        if std::env::var("PROVABLE_DEBUG_INST").as_deref() == Ok("2") {
          for &(f, _) in &c2.facts {
            eprintln!("     | {}", self.lg.env.show(cx, f).chars().take(220).collect::<String>());
          }
        }
      }
      self.add_fact(cx, &mut c2, hx, p, 0)?;
      if let Some((a2, eqp)) = s? {
        let env = &self.lg.env;
        let iff = env.use_thm(cx, "holdseqd", &[eqp], &[], None)?;
        let p2 = env.use_thm(cx, "mpbid", &[iff, p], &[], None)?;
        let h2 = pf::holds(env, cx, a2)?;
        self.add_fact(cx, &mut c2, h2, p2, 0)?;
      }
    }
    self.add_pending(cx, &mut c2)?;
    self.prove(cx, &c2, goal)
  }

  /// The pending facts in their simplified forms.
  fn add_pending(&mut self, cx: &mut Ctx, c2: &mut Context) -> KResult<()> {
    for x in self.st.pending.clone() {
      let h = pf::holds(&self.lg.env, cx, x)?;
      if let Some(p) = c2.find(h) {
        let t0 = crate::clock::Instant::now();
        let b0 = self.st.budget;
        let n0 = c2.facts.len();
        self.add_simplified(cx, c2, x, p)?;
        // a test decided only now (it was about fixed parameters): the facts
        // about its subject simplify again, as after a split
        let new: Vec<E> = c2.facts[n0..].iter().filter_map(|&(f, _)| match cx.node(f) {
          Node::App(h, xs) if *h == self.tid("holds") => Some(xs[0]),
          _ => None,
        }).collect();
        for t in new {
          if matches!(cx.node(t), Node::App(h, _) if *h == self.tid("CONSP")) {
            let old = (*c2).clone();
            self.resimplify_with(cx, &old, c2, t)?;
          }
        }
        if std::env::var("PROVABLE_DEBUG_PENDING").is_ok() {
          eprintln!("[pending] {:?} {} steps: {}", t0.elapsed(), b0 - self.st.budget, self.lg.env.show(cx, x).chars().take(160).collect::<String>());
        }
      }
    }
    Ok(())
  }

  /// The calls of recursive defs in the facts of `c` whose opening the
  /// test `t` on the constructor of a call of a recursive def `h` may decide: a
  /// call `(g ..)` of a def whose body calls `h` (`g` is `h`, or calls it), on every
  /// variable of the subject (`(f st (plus a b))` for the subject `(f st a)`).
  fn guarded_calls(&self, cx: &Ctx, c: &Context, t: E) -> Vec<E> {
    fn tmpl_has(t: &crate::kernel::Tmpl, h: u32) -> bool {
      match t {
        crate::kernel::Tmpl::App(g, xs) => *g == h || xs.iter().any(|x| tmpl_has(x, h)),
        _ => false,
      }
    }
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
    // (the call whose constructor the test is about, a call of a recursive
    // def: `(f st a)` in `(CONSP (f st a))`, `(NOT (CONSP (f st a)))` or
    // `(EQUAL (CAR (f st a)) tag)`, as a match on its value tests it; the
    // tests a def's opening waits on, `undecided_guard`; not arithmetic)
    let (not_t, consp_t, equal_t, car_t, nil_t) = (self.tid("NOT"), self.tid("CONSP"), self.tid("EQUAL"), self.tid("CAR"), self.tid("NIL"));
    let constant = |cx: &Ctx, y: E| matches!(cx.node(y), Node::App(g, zs) if zs.is_empty() && (*g == nil_t || self.lg.env.terms[*g as usize].name.starts_with("Q_")));
    let mut y = t;
    while let Node::App(h, xs) = cx.node(y) {
      if *h != not_t || xs.len() != 1 {
        break;
      }
      y = xs[0];
    }
    let mut subject = match cx.node(y) {
      Node::App(h, xs) if *h == consp_t && xs.len() == 1 => Some(xs[0]),
      Node::App(h, xs) if *h == equal_t && xs.len() == 2 && constant(cx, xs[1]) => Some(xs[0]),
      Node::App(h, xs) if *h == equal_t && xs.len() == 2 && constant(cx, xs[0]) => Some(xs[1]),
      _ => None,
    };
    if let Some(z) = subject {
      if let Node::App(h, xs) = cx.node(z) {
        if *h == car_t && xs.len() == 1 {
          subject = Some(xs[0]);
        }
      }
    }
    let mut subs: Vec<(u32, Vec<E>, E)> = vec![];
    if let Some(y) = subject {
      if let Node::App(h, _) = cx.node(y) {
        if self.st.rec_defs.contains_key(h) {
          let mut vs = vec![];
          leaves(cx, y, &mut vs);
          if !vs.is_empty() {
            subs.push((*h, vs, y));
          }
        }
      }
    }
    if subs.is_empty() {
      return vec![];
    }
    let env = &self.lg.env;
    let calls_h = |g: u32, h: u32| g == h || self.st.rec_defs.get(&g).is_some_and(|&d| tmpl_has(&env.thms[d as usize].concl, h));
    let mut out: Vec<E> = vec![];
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<E> = c.facts.iter().map(|&(f, _)| f).collect();
    while let Some(e) = stack.pop() {
      if !seen.insert(e) {
        continue;
      }
      let Node::App(g, xs) = cx.node(e) else { continue };
      stack.extend(xs.iter().copied());
      if !self.st.rec_defs.contains_key(g) || out.contains(&e) {
        continue;
      }
      let mut vs = vec![];
      leaves(cx, e, &mut vs);
      if subs.iter().any(|(h, hv, y)| *y != e && calls_h(*g, *h) && hv.iter().all(|v| vs.contains(v))) {
        out.push(e);
      }
    }
    out
  }

  /// The calls of recursive defs in the facts of `c` whose opening waits on
  /// the shape of a proper field of an argument, the subject of the split
  /// `t` (`(CONSP (CDR x))`, the second cell of `x`): `ordered` matches on
  /// `(cons a (cons b t))`, so `(ordered x)`, assumed while `x` was only
  /// known a cons, opens once the split decides `(CDR x)`, though the fact
  /// does not contain the subject. Only shape tests, and only the fields the
  /// def's own shape tests look at (`field_tests`).
  fn field_calls(&self, cx: &Ctx, c: &Context, t: E) -> Vec<E> {
    let (car, cdr, not_t) = (self.tid("CAR"), self.tid("CDR"), self.tid("NOT"));
    let mut y = t;
    while let Node::App(h, xs) = cx.node(y) {
      if *h != not_t || xs.len() != 1 {
        break;
      }
      y = xs[0];
    }
    // (the subject: y of (CONSP y); not a tag's test, `(EQUAL (CAR y) tag)`,
    // whose subject `(CAR y)` has the record `y` for its parent, and every
    // call on a record would be taken)
    let subject = match cx.node(y) {
      Node::App(h, xs) if *h == self.tid("CONSP") && xs.len() == 1 => xs[0],
      _ => return vec![],
    };
    // (each proper ancestor z of the subject, with the path from z to it)
    let mut anc: Vec<(E, Vec<u32>)> = vec![];
    let (mut z, mut path) = (subject, vec![]);
    while let Node::App(h, xs) = cx.node(z) {
      if (*h != car && *h != cdr) || xs.len() != 1 {
        break;
      }
      path.push(*h);
      z = xs[0];
      anc.push((z, path.clone()));
    }
    if anc.is_empty() {
      return vec![];
    }
    let mut out: Vec<E> = vec![];
    let mut seen = std::collections::HashSet::new();
    let mut stack: Vec<E> = c.facts.iter().map(|&(f, _)| f).collect();
    while let Some(e) = stack.pop() {
      if !seen.insert(e) {
        continue;
      }
      let Node::App(g, xs) = cx.node(e) else { continue };
      stack.extend(xs.iter().copied());
      if out.contains(&e) {
        continue;
      }
      let Some(&d) = self.st.rec_defs.get(g) else { continue };
      let tests = self.field_tests(d);
      if anc.iter().any(|(z, p)| xs.iter().enumerate().any(|(i, x)| x == z && tests.contains(&(i, p.clone())))) {
        if std::env::var("PROVABLE_DEBUG_FIELD").is_ok() {
          eprintln!("[field] {} for {}", self.lg.env.show(cx, e), self.lg.env.show(cx, t));
        }
        out.push(e);
      }
    }
    out
  }

  /// The fields of its parameters whose shape the def (its theorem `d`)
  /// tests: `(i, path)`, the path innermost last, as `(1, [CDR])` for
  /// `(CONSP (CDR y))` with `y` its second parameter; not the parameters themselves.
  fn field_tests(&self, d: u32) -> Vec<(usize, Vec<u32>)> {
    use crate::kernel::Tmpl;
    let env = &self.lg.env;
    let (car, cdr, if_t) = (self.tid("CAR"), self.tid("CDR"), self.tid("IF"));
    let concl = &env.thms[d as usize].concl;
    let Tmpl::App(_, lr) = concl else { return vec![] };
    let (Some(Tmpl::App(_, args)), Some(body)) = (lr.first(), lr.get(1)) else { return vec![] };
    let pos = |v: u32| args.iter().position(|a| matches!(a, Tmpl::Var(w) if *w == v));
    // (a path from a parameter: (CDR (CAR y)) is (i, [CDR, CAR]))
    fn path(t: &Tmpl, car: u32, cdr: u32) -> Option<(u32, Vec<u32>)> {
      match t {
        Tmpl::Var(v) => Some((*v, vec![])),
        Tmpl::App(h, xs) if (*h == car || *h == cdr) && xs.len() == 1 => {
          let (v, mut p) = path(&xs[0], car, cdr)?;
          p.insert(0, *h);
          Some((v, p))
        }
        _ => None,
      }
    }
    fn tested(t: &Tmpl, car: u32, cdr: u32, out: &mut Vec<(u32, Vec<u32>)>) {
      if let Tmpl::App(_, xs) = t {
        for x in xs.iter() {
          if let Some((v, p)) = path(x, car, cdr) {
            if !p.is_empty() && !out.contains(&(v, p.clone())) {
              out.push((v, p));
            }
          } else {
            tested(x, car, cdr, out);
          }
        }
      }
    }
    fn walk(t: &Tmpl, if_t: u32, car: u32, cdr: u32, out: &mut Vec<(u32, Vec<u32>)>) {
      if let Tmpl::App(h, xs) = t {
        if *h == if_t && xs.len() == 3 {
          tested(&xs[0], car, cdr, out);
        }
        xs.iter().for_each(|x| walk(x, if_t, car, cdr, out));
      }
    }
    let mut raw = vec![];
    walk(body, if_t, car, cdr, &mut raw);
    raw.into_iter().filter_map(|(v, p)| Some((pos(v)?, p))).collect()
  }

  /// Each hypothesis but the last simplified again against the others, as
  /// ACL2 rewrites each literal of a clause against all the others: assumed
  /// in order, a hypothesis was simplified with only those before it (in
  /// `(and (<= (ht (bin a b)) n) (< (ht a) (ht b)))` the first keeps the
  /// `if` on the second's test). It is simplified in the context without
  /// the facts its own assumption added (which rewrite it to T), and the
  /// result added as a fact when it is new.
  fn rewrite_hyps(&mut self, cx: &mut Ctx, c: &mut Context, hyps: &[(E, usize, usize, Vec<E>)]) -> KResult<()> {
    if hyps.len() < 2 || c.absurd {
      return Ok(());
    }
    let n = c.facts.len();
    for (a, lo, hi, keep) in hyps {
      let (a, lo, hi) = (*a, *lo, (*hi).min(n));
      // (the last hypothesis, alone: simplified with all the others already)
      if (hi == n && keep.is_empty()) || self.type_literal(cx, a) {
        continue;
      }
      let ha = pf::holds(&self.lg.env, cx, a)?;
      let Some(p) = c.find(ha) else { continue };
      let mut c3 = c.clone();
      c3.facts.truncate(lo);
      c3.facts.extend(c.facts[lo..hi].iter().filter(|(f, _)| keep.contains(f)).copied());
      c3.facts.extend(c.facts[hi..n].iter().copied());
      // (c3 has c's hypothesis and fewer facts: no memo entry of c may answer for it)
      self.st.simp_gen += 1;
      let saved = std::mem::replace(&mut self.st.goal_simp, false);
      let r = self.simp(cx, &c3, a);
      self.st.goal_simp = saved;
      self.st.simp_gen += 1;
      if std::env::var("PROVABLE_DEBUG_HYPS").is_ok() {
        let sx = r.as_ref().ok().and_then(|o| o.as_ref()).map(|(y, _)| *y).unwrap_or(a);
        eprintln!("[hyps] {}\n   => {}", self.lg.env.show(cx, a), self.lg.env.show(cx, sx));
      }
      let Some((a2, eqp)) = r? else { continue };
      let env = &self.lg.env;
      let h2 = pf::holds(env, cx, a2)?;
      if c.find(h2).is_some() || self.is(cx, a2, "T") {
        continue;
      }
      let iff = env.use_thm(cx, "holdseqd", &[eqp], &[], None)?;
      let p2 = env.use_thm(cx, "mpbid", &[iff, p], &[], None)?;
      self.add_fact(cx, c, h2, p2, 0)?;
    }
    Ok(())
  }

  /// A literal of typing, `(INTEGERP x)`, `(NOT (LT x 0))`, `(p_List_Nat x)`
  /// and their conjunctions: not simplified again against the others (that
  /// would open a type predicate on a constructor a hypothesis gives, adding
  /// literals to the clause the waterfall pushes, and nothing to decide).
  fn type_literal(&self, cx: &Ctx, e: E) -> bool {
    let Node::App(t, xs) = cx.node(e) else { return false };
    let lt0 = |a: E| matches!(cx.node(a), Node::App(h, ys) if *h == self.tid("LT") && ys.len() == 2 && self.is(cx, ys[1], "ZERO"));
    match self.lg.env.terms[*t as usize].name.as_str() {
      "INTEGERP" | "BOOLEANP" | "STRINGP" | "ACL2_NUMBERP" | "natp" => true,
      "NOT" => lt0(xs[0]),
      "AND" => self.type_literal(cx, xs[0]) && self.type_literal(cx, xs[1]),
      "IF" if self.is(cx, xs[2], "NIL") => self.type_literal(cx, xs[0]) && self.type_literal(cx, xs[1]),
      "IF" if self.is(cx, xs[1], "NIL") && self.is(cx, xs[2], "T") => lt0(xs[0]),
      _ => xs.len() == 1 && self.lg.st.pred_types.iter().any(|(_, q)| q == t),
    }
  }

  /// The conjuncts of `a`: `(AND x y)` and `(IF x y NIL)`, flattened.
  fn conjuncts(&self, cx: &Ctx, a: E, out: &mut Vec<E>) {
    let (and_t, if_t) = (self.tid("AND"), self.tid("IF"));
    match cx.node(a) {
      Node::App(h, xs) if *h == and_t && xs.len() == 2 => {
        let (x, y) = (xs[0], xs[1]);
        self.conjuncts(cx, x, out);
        self.conjuncts(cx, y, out);
      }
      Node::App(h, xs) if *h == if_t && xs.len() == 3 && self.is(cx, xs[2], "NIL") && !self.is(cx, xs[1], "NIL") => {
        let (x, y) = (xs[0], xs[1]);
        self.conjuncts(cx, x, out);
        self.conjuncts(cx, y, out);
      }
      _ => out.push(a),
    }
  }

  /// After splitting on `t`: the facts of `old` that contain `t`, simplified
  /// again in `c2`. And to a fixpoint: a constructor test that this decides
  /// (a fact `holds a` or `~ holds a` it adds, a `(CONSP y)` or a tag's
  /// equation) is a split in its turn, for the facts about it. (Only those:
  /// they open calls. Every decided test taken so costs more steps than it
  /// wins, `cnt-bal` of the spec ran out of them.) As it stood a fact that needed two steps, the split deciding
  /// a test that opens a call in another fact, stayed stale, and the case
  /// proved or not by the order of the hypotheses.
  fn resimplify_with(&mut self, cx: &mut Ctx, old: &Context, c2: &mut Context, t: E) -> KResult<()> {
    let from = c2.facts.len();
    self.resimplify_pass(cx, old, c2, t)?;
    self.settle(cx, c2, from, vec![t])
  }

  /// The facts of `c2` from index `from` on are new. Each that decides a
  /// constructor test (not one of `done`) is taken as a split, the older
  /// facts about its subject simplified again; and so for the facts that
  /// adds, a few rounds.
  ///
  /// (Tried and not taken, 2026-12-01: the same at every assumption
  /// ([`Prover::assume`]), where an `if` fact's test is decided without a
  /// split, kept or only looked at for a contradiction. It proves statements
  /// as `(implies (and (< (ln ys) 1) (if (= xs nil) true (not (= ys nil))))
  /// (= xs nil))`, and loses proofs of the spec and the lessons to the step
  /// budget, `cnt-bal`, `compile-append`.)
  fn settle(&mut self, cx: &mut Ctx, c2: &mut Context, mut from: usize, mut done: Vec<E>) -> KResult<()> {
    /// How many times the facts added are themselves taken as splits.
    const ROUNDS: usize = 3;
    if self.st.settling {
      return Ok(());
    }
    let (holds_t, not_t) = (self.tid("holds"), self.tid("not"));
    for _ in 0..ROUNDS {
      if c2.absurd {
        break;
      }
      let mut tests = vec![];
      for &(f, _) in &c2.facts[from.min(c2.facts.len())..] {
        let Node::App(h, xs) = cx.node(f) else { continue };
        let a = match cx.node(xs[0]) {
          _ if *h == holds_t => xs[0],
          Node::App(h2, ys) if *h == not_t && *h2 == holds_t => ys[0],
          _ => continue,
        };
        if matches!(cx.node(a), Node::App(_, zs) if !zs.is_empty()) && !done.contains(&a) && self.shape_test(cx, a) {
          tests.push(a);
          done.push(a);
        }
      }
      from = c2.facts.len();
      if tests.is_empty() {
        break;
      }
      let snap = c2.clone();
      self.st.settling = true;
      let r = tests.into_iter().try_for_each(|a| self.resimplify_pass(cx, &snap, c2, a));
      self.st.settling = false;
      r?;
    }
    Ok(())
  }

  fn resimplify_pass(&mut self, cx: &mut Ctx, old: &Context, c2: &mut Context, t: E) -> KResult<()> {
    let env = &self.lg.env;
    let (holds_t, not_t) = (env.term_id("holds"), env.term_id("not"));
    // the test and its subjects (as y of (CONSP y)): facts about them may simplify now
    let mut subj = vec![t];
    if let Node::App(_, ys) = cx.node(t) {
      subj.extend(ys.iter().copied().filter(|&y| matches!(cx.node(y), Node::Var(_) | Node::Dummy(..)) || matches!(cx.node(y), Node::App(_, zs) if !zs.is_empty())));
    }
    // (and facts about a call the test guards the opening of: a split on
    // `(CONSP (f st a))` decides `(f st (plus a b))`, whose def matches on
    // `(f st a)`, though the call does not contain the subject; without this
    // a fact `(CONSP (f st (plus a b)))`, assumed before the split, stays and
    // the field `(CAR (f st (plus a b)))` simplifies under the split against it)
    let mut guarded = self.guarded_calls(cx, old, t);
    guarded.extend(self.field_calls(cx, old, t));
    let about = |cx: &Ctx, a: E| a != t && (subj.iter().any(|&y| pf::contains(cx, a, y)) || guarded.iter().any(|&g| pf::contains(cx, a, g)));
    let mut todo = vec![];
    for &(f, _) in &old.facts {
      let Node::App(h, xs) = cx.node(f).clone() else { continue };
      if h == holds_t && about(cx, xs[0]) {
        todo.push((xs[0], true));
      } else if h == not_t {
        if let Node::App(h2, ys) = cx.node(xs[0]).clone() {
          if h2 == holds_t && about(cx, ys[0]) {
            todo.push((ys[0], false));
          }
        }
      }
    }
    for (a, pos) in todo {
      let env = &self.lg.env;
      let x = if pos { a } else { cx.app_n(env, "NOT", &[a])? };
      let hx = pf::holds(env, cx, x)?;
      let p = match c2.find(hx) {
        Some(p) => p,
        None if !pos => {
          let ha = pf::holds(env, cx, a)?;
          let na = pf::not(env, cx, ha)?;
          let Some(q) = c2.find(na) else { continue };
          env.use_thm(cx, "nhd_NOT", &[q], &[], None)?
        }
        None => continue,
      };
      // (T4: an equation `holds (EQUAL a b)` is also simplified without the
      // context's equations `a = ..`, `b = ..` it gave, which rewrite it to T:
      // so that in `(= (ht l) (+ 2 (ht r)))`, l now a node, `ht` opens for the
      // arithmetic, as it does in an inequality)
      if let Node::App(h2, ab) = cx.node(x).clone() {
        if pos && h2 == self.tid("EQUAL") {
          let eq_t = self.tid("eq");
          // (every context equation rewriting either side: the fact's own,
          // and those of its earlier forms)
          let own = |cx: &Ctx, f: E| matches!(cx.node(f), Node::App(h, ys) if *h == eq_t && (ys[0] == ab[0] || ys[0] == ab[1]));
          // (an equation of arithmetic, one side a sum or a negation, as
          // `(= (ht l) (+ 2 (ht r)))`, and neither a variable nor a field
          // `(CAR (CDR x))` of one, whose equation substitutes for it)
          let (car, cdr) = (self.tid("CAR"), self.tid("CDR"));
          let field = |cx: &Ctx, mut y: E| loop {
            match cx.node(y) {
              Node::Var(_) | Node::Dummy(..) => break true,
              Node::App(h, zs) if *h == car || *h == cdr => y = zs[0],
              _ => break false,
            }
          };
          let (plus, minus) = (self.tid("BINARY_PLUS"), self.tid("UNARY_MINUS"));
          let sum = |cx: &Ctx, y: E| matches!(cx.node(y), Node::App(h, _) if *h == plus || *h == minus);
          let numeric = !ab.iter().any(|&y| field(cx, y)) && ab.iter().any(|&y| sum(cx, y));
          if numeric && c2.facts.iter().any(|&(f, _)| own(cx, f)) {
            // (as before, then the equation simplified without them as well)
            self.add_simplified(cx, c2, x, p)?;
            let mut c3 = c2.clone();
            c3.facts.retain(|&(f, _)| !own(cx, f));
            // (c3 has c2's hypothesis and fewer facts: no memo entry of c2 may answer for it)
            self.st.simp_gen += 1;
            let saved = std::mem::replace(&mut self.st.goal_simp, false);
            let r = self.simp(cx, &c3, x);
            self.st.goal_simp = saved;
            self.st.simp_gen += 1;
            if let Some((a2, eqp)) = r? {
              let env = &self.lg.env;
              let iff = env.use_thm(cx, "holdseqd", &[eqp], &[], None)?;
              let p2 = env.use_thm(cx, "mpbid", &[iff, p], &[], None)?;
              let h3 = pf::holds(env, cx, a2)?;
              if self.is(cx, a2, "EQUAL") {
                // (no equation of the context from it: the arithmetic reads it
                // as it is, `linear::facts_of`)
                if c2.find(h3).is_none() {
                  c2.facts.push((h3, p2));
                }
              } else {
                self.add_fact(cx, c2, h3, p2, 0)?;
              }
            }
            continue;
          }
        }
      }
      self.add_simplified(cx, c2, x, p)?;
    }
    Ok(())
  }

  /// The fact `f` (`p: G -> f`), and what follows from it directly (as [`Prover::assume`]).
  /// (A fact already there, unsaturated, as the typing walk's, is saturated now.)
  pub(crate) fn add_fact_saturated(&mut self, cx: &mut Ctx, c: &mut Context, f: E, p: P) -> KResult<()> {
    if c.find(f).is_none() {
      return self.add_fact(cx, c, f, p, 0);
    }
    self.saturate(cx, c, f, p, 1)
  }

  /// With `p: G -> holds a`, also the fact `holds a'` for a' the simplified a.
  pub(crate) fn add_simplified(&mut self, cx: &mut Ctx, c: &mut Context, a: E, p: P) -> KResult<()> {
    let saved = std::mem::replace(&mut self.st.goal_simp, false);
    let r = self.simp(cx, c, a);
    self.st.goal_simp = saved;
    if let Some((a2, eqp)) = r? {
      let env = &self.lg.env;
      let iff = env.use_thm(cx, "holdseqd", &[eqp], &[], None)?;
      let p2 = env.use_thm(cx, "mpbid", &[iff, p], &[], None)?;
      let h2 = pf::holds(env, cx, a2)?;
      self.add_fact(cx, c, h2, p2, 0)?;
    }
    Ok(())
  }

  /// `G -> holds (IMPLIES a b)` from `pb: G /\ holds a -> holds b`.
  pub(crate) fn implies_intro(&mut self, cx: &mut Ctx, c: &Context, a: E, b: E, pb: P) -> KResult<P> {
    let env = &self.lg.env;
    let (tru, nil) = (cx.app_n(env, "T", &[])?, cx.app_n(env, "NIL", &[])?);
    let x = cx.app_n(env, "IF", &[b, tru, nil])?;
    let ha = pf::holds(env, cx, a)?;
    let nha = pf::not(env, cx, ha)?;
    // where a holds: (IF a X T) = X = T
    let ga = pf::an(env, cx, c.g, ha)?;
    let fa = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", ha)], None)?;
    let e1 = env.use_thm(cx, "IF_hd", &[pb], &[("b", tru), ("c", nil)], None)?;
    let e2 = env.use_thm(cx, "IF_hd", &[fa], &[("b", x), ("c", tru)], None)?;
    let e = pf::eqtrd(env, cx, Some(e2), Some(e1))?.unwrap();
    let h1 = env.use_thm(cx, "holds_eqT", &[e], &[], None)?;
    let _ = ga;
    // where it does not: (IF a X T) = T
    let fna = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", nha)], None)?;
    let e3 = env.use_thm(cx, "IF_nhd", &[fna], &[("b", x), ("c", tru)], None)?;
    let h2 = env.use_thm(cx, "holds_eqT", &[e3], &[], None)?;
    let et = env.use_thm(cx, "exp", &[h1], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[h2], &[], None)?;
    let r = env.use_thm(cx, "casesd", &[et, ef], &[], None)?;
    let imp = cx.app_n(env, "IMPLIES", &[a, b])?;
    let h = pf::holds(env, cx, imp)?;
    let target = pf::im(env, cx, c.g, h)?;
    Ok(env.conv(cx, target, r))
  }

  /// The test of an IF inside `g` (not at its top) that the facts do not decide.
  fn inner_test(&mut self, cx: &mut Ctx, c: &Context, g: E) -> KResult<Option<E>> {
    fn find(cx: &Ctx, e: E, if_t: u32, out: &mut Vec<E>) {
      if let Node::App(t, xs) = cx.node(e) {
        for &a in xs.iter() {
          find(cx, a, if_t, out);
        }
        if *t == if_t && !out.contains(&xs[0]) {
          out.push(xs[0]);
        }
      }
    }
    let mut tests = vec![];
    let if_t = self.tid("IF");
    if let Node::App(t, xs) = cx.node(g).clone() {
      // (of an IF, only inside its test: its branches are cases already)
      let n = if t == if_t { 1 } else { xs.len() };
      for &a in xs[..n].iter() {
        find(cx, a, if_t, &mut tests);
      }
    }
    for t in tests {
      if self.decided(cx, c, t)?.is_none() {
        return Ok(Some(t));
      }
    }
    Ok(None)
  }

  /// `G -> holds goal` by cases on `holds t`.
  fn prove_split_on(&mut self, cx: &mut Ctx, c: &Context, goal: E, t: E) -> KResult<Result<P, E>> {
    self.st.split_count += 1;
    if std::env::var("PROVABLE_DEBUG_SPLIT").is_ok() {
      eprintln!("[split] d{} f{} {} | goal size {}", self.st.depth, c.facts.len(), self.lg.env.show(cx, t).chars().take(120).collect::<String>(), self.lg.env.show(cx, goal).len());
    }
    let ht = pf::holds(&self.lg.env, cx, t)?;
    let nht = pf::not(&self.lg.env, cx, ht)?;
    let mut ct = self.assume(cx, c, ht)?;
    self.resimplify_with(cx, c, &mut ct, t)?;
    // (the test itself simplified too, as an nfix in (< (nfix a) 1) under Nat a,
    // so that arithmetic sees it)
    if let Some(p) = ct.find(ht) {
      self.add_simplified(cx, &mut ct, t, p)?;
    }
    let pt = match self.prove(cx, &ct, goal)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    let mut cf = self.assume(cx, c, nht)?;
    self.resimplify_with(cx, c, &mut cf, t)?;
    if let Some(q) = cf.find(nht) {
      let nt = cx.app_n(&self.lg.env, "NOT", &[t])?;
      let p = self.lg.env.use_thm(cx, "nhd_NOT", &[q], &[], None)?;
      self.add_simplified(cx, &mut cf, nt, p)?;
    }
    let pfp = match self.prove(cx, &cf, goal)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    let env = &self.lg.env;
    let et = env.use_thm(cx, "exp", &[pt], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[pfp], &[], None)?;
    Ok(Ok(env.use_thm(cx, "casesd", &[et, ef], &[], None)?))
  }

  /// `G -> holds goal`, splitting on each term of `splits` in turn.
  fn prove_split(&mut self, cx: &mut Ctx, c: &Context, goal: E, splits: &[E]) -> KResult<Result<P, E>> {
    let Some((&t, rest)) = splits.split_first() else { return self.prove_case(cx, c, goal) };
    let ht = pf::holds(&self.lg.env, cx, t)?;
    let nht = pf::not(&self.lg.env, cx, ht)?;
    let ct = self.assume(cx, c, ht)?;
    let pt = match self.prove_split(cx, &ct, goal, rest)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    let cf = self.assume(cx, c, nht)?;
    let pfp = match self.prove_split(cx, &cf, goal, rest)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    let env = &self.lg.env;
    let et = env.use_thm(cx, "exp", &[pt], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[pfp], &[], None)?;
    Ok(Ok(env.use_thm(cx, "casesd", &[et, ef], &[], None)?))
  }

  // -------------------------------------------------------------------------
  // induction

  /// `holds p` by induction on the variable `v`, following the recursive def
  /// `f` (an MM0 term) whose measured argument `k` is `v` in the call `args`:
  /// `count_ind` with the case split of `f`'s defining equation, and in each
  /// case the induction hypotheses at the case's recursive calls, as
  /// hypotheses of the goal. Err with the stuck goal of a case.
  pub fn induct(&mut self, cx: &mut Ctx, p: E, v: E, f: u32, args: &[E], k: usize) -> KResult<Result<P, E>> {
    let obj = self.lg.obj();
    let def_thm = *self.st.rec_defs.get(&f).ok_or_else(|| KernelError("induction on a def that is not recursive".into()))?;
    let x = cx.dummy(obj);
    let y = cx.dummy(obj);
    // the other arguments that change in the recursive calls (an accumulator, a
    // counter) are generalized: P(x) = A. T1 .. Tn (holds p[v := x, u_i := T_i]),
    // with the case's generic value S_i for u_i
    let gens = self.generalized(cx, def_thm, f, args, v, k)?;
    let mut gs = vec![];
    for &(i, u) in &gens {
      gs.push(Gen { i: Some(i), u, s: cx.dummy(obj), t: cx.dummy(obj) });
    }
    // a variable a cited (ih ..) changes is generalized too; the case's
    // induction hypotheses are then the cited ones
    let cites = self.st.ih_cites.clone();
    let changing = cites.iter().any(|(c, _)| c.iter().zip(&self.st.ih_vars).any(|(a, w)| a != w && *w != v));
    if changing {
      for (j, &w) in self.st.ih_vars.clone().iter().enumerate() {
        if w != v && cites.iter().any(|(c, _)| c[j] != w) && !gs.iter().any(|g| g.u == w) {
          gs.push(Gen { i: None, u: w, s: cx.dummy(obj), t: cx.dummy(obj) });
        }
      }
    }
    let env = &self.lg.env;
    let mut pg = p;
    let mut pt = p;
    for g in &gs {
      pg = pf::replace(env, cx, pg, g.u, g.s, &mut HashMap::new())?;
      pt = pf::replace(env, cx, pt, g.u, g.t, &mut HashMap::new())?;
    }
    let px = pf::replace(env, cx, pg, v, x, &mut HashMap::new())?;
    let ptx = pf::replace(env, cx, pt, v, x, &mut HashMap::new())?;
    // F(t) = A. T1 .. Tn holds pT[v := t]
    let f_of = |cx: &mut Ctx, body: E| -> KResult<E> {
      let mut w = pf::holds(env, cx, body)?;
      for g in gs.iter().rev() {
        w = cx.app_n(env, "al", &[g.t, w])?;
      }
      Ok(w)
    };
    let fx = f_of(cx, ptx)?;
    let (ha, hy) = if gs.is_empty() {
      let (_, sa) = pf::subst_eq(env, cx, x, v, px)?;
      let (_, sy) = pf::subst_eq(env, cx, x, y, px)?;
      (env.use_thm(cx, "holdseqd", &[sa], &[], None)?, env.use_thm(cx, "holdseqd", &[sy], &[], None)?)
    } else {
      (pf::subst_eq(env, cx, x, v, fx)?.1, pf::subst_eq(env, cx, x, y, fx)?.1)
    };
    // IH: A. y (count y < count x -> F(y))
    let cy = cx.app_n(env, "ACL2_COUNT", &[y])?;
    let cxx = cx.app_n(env, "ACL2_COUNT", &[x])?;
    let lt = cx.app_n(env, "LT", &[cy, cxx])?;
    let ly = pf::holds(env, cx, lt)?;
    let pty = pf::replace(env, cx, ptx, x, y, &mut HashMap::new())?;
    let fy = f_of(cx, pty)?;
    let imy = pf::im(env, cx, ly, fy)?;
    let ih = cx.app_n(env, "al", &[y, imy])?;
    let c0 = Context::of(env, cx, ih)?;
    // the defining equation of f at the call, with v := x and u_i := S_i
    let mut args_x = vec![];
    for (i, &a) in args.iter().enumerate() {
      match gs.iter().find(|g| g.i == Some(i)) {
        Some(g) => args_x.push(g.s),
        None => args_x.push(pf::replace(&self.lg.env, cx, a, v, x, &mut HashMap::new())?),
      }
    }
    let thm = &self.lg.env.thms[def_thm as usize];
    let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(args_x.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let eqn = self.lg.env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
    let body = cx.concl_rhs(eqn, &self.lg.env);
    let st = IndState { x, y, ly, fy, ih, f, k, px, gens: gs.clone(), cites: if changing { cites } else { vec![] }, v, lex: None, group: None };
    let mut subst = vec![(v, x)];
    subst.extend(gs.iter().map(|g| (g.u, g.s)));
    let id = cx.id;
    self.st.renames.extend(subst.iter().map(|&(a, b)| (id, b, a)));
    self.st.renames.extend(gs.iter().map(|g| (id, g.t, g.u)));
    let saved = std::mem::replace(&mut self.st.subst_var, subst);
    self.wf_induction_begin(cx, body, f);
    let hh = self.ind_split(cx, &c0, body, &st);
    self.wf_induction_end(matches!(hh, Ok(Ok(_))));
    self.st.subst_var = saved;
    let mut hh = match hh? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    hh = self.gen_case(cx, hh, &gs)?;
    let res = self.lg.env.use_thm(cx, "count_ind", &[ha, hy, hh], &[], None)?;
    Ok(Ok(self.gen_inst(cx, res, &gs)?))
  }

  /// `IH -> A. T1 .. Tn holds pT[x]` from a case's `IH -> holds pG[x]`
  /// over the generic values `S1 .. Sn` of the generalized variables.
  fn gen_case(&self, cx: &mut Ctx, mut hh: P, gs: &[Gen]) -> KResult<P> {
    if gs.is_empty() {
      return Ok(hh);
    }
    let env = &self.lg.env;
    // IH -> A. S1 .. Sn holds pG[x], then the binders renamed to T1 .. Tn
    for g in gs.iter().rev() {
      hh = env.use_thm(cx, "iald", &[hh], &[("x", g.s)], None)?;
    }
    let q = consequent(cx, hh);
    let mut imp = env.use_thm(cx, "id", &[], &[("a", q)], None)?;
    for g in gs {
      let cur = consequent(cx, imp);
      let inner = match cx.node(cur) {
        Node::App(_, xs) => xs[1],
        _ => unreachable!(),
      };
      let (_, s1) = pf::subst_eq(env, cx, g.s, g.t, inner)?;
      let e1 = env.use_thm(cx, "eale", &[s1], &[], None)?;
      imp = env.use_thm(cx, "rsyl", &[imp, e1], &[], None)?;
    }
    for g in gs.iter().rev() {
      imp = env.use_thm(cx, "iald", &[imp], &[("x", g.t)], None)?;
    }
    env.use_thm(cx, "syl", &[imp, hh], &[], None)
  }

  /// `holds p` from `A. T1 .. Tn holds pT` (the generalized variables' binders at themselves).
  fn gen_inst(&self, cx: &mut Ctx, mut res: P, gs: &[Gen]) -> KResult<P> {
    let env = &self.lg.env;
    for g in gs {
      let cur = cx.concl(res);
      let inner = match cx.node(cur) {
        Node::App(_, xs) => xs[1],
        _ => unreachable!(),
      };
      let (_, s1) = pf::subst_eq(env, cx, g.t, g.u, inner)?;
      let e1 = env.use_thm(cx, "eale", &[s1], &[], None)?;
      res = env.use_thm(cx, "ax_mp", &[e1, res], &[], None)?;
    }
    Ok(res)
  }

  /// The argument positions of each def of a mutual group that its calls
  /// change: a call's argument there is not a variable of the caller (or,
  /// in a def's call of itself, not the same parameter). ACL2's flag
  /// induction substitutes all of a call's arguments; these are the ones a
  /// group induction generalizes.
  fn group_changing(&self, defs: &[u32]) -> KResult<std::collections::HashSet<(u32, usize)>> {
    let mut out = std::collections::HashSet::new();
    for &d in defs {
      let Some(&def_thm) = self.st.rec_defs.get(&d) else { continue };
      let env = &self.lg.env;
      let thm = &env.thms[def_thm as usize];
      let n = thm.nfree();
      let vars: Vec<VarInfo> = thm.var_names[..n].iter().enumerate().map(|(i, nm)| VarInfo { name: nm.clone(), sort: thm.args[i].sort, bound: false }).collect();
      let mut cx2 = Ctx::new(env, vars);
      let formals: Vec<E> = (0..n).map(|i| cx2.var(i)).collect();
      let sub: Vec<(&str, E)> = thm.var_names.iter().map(|s| s.as_str()).zip(formals.iter().copied()).collect();
      let eqn = env.use_thm(&mut cx2, &thm.name.clone(), &[], &sub, None)?;
      let body = cx2.concl_rhs(eqn, env);
      let mut calls = vec![];
      fn collect(cx: &Ctx, e: E, fs: &[u32], out: &mut Vec<(u32, Vec<E>)>) {
        if let Node::App(t, xs) = cx.node(e) {
          if fs.contains(t) {
            out.push((*t, xs.to_vec()));
          }
          for &a in xs.iter() {
            collect(cx, a, fs, out);
          }
        }
      }
      collect(&cx2, body, defs, &mut calls);
      for (g, cargs) in calls {
        for (i, &a) in cargs.iter().enumerate() {
          let same = if g == d { a == formals[i] } else { formals.contains(&a) };
          if !same {
            out.insert((g, i));
          }
        }
      }
    }
    Ok(out)
  }

  /// Induction following `f` at `args` (by its measured argument, or its
  /// lexicographic order).
  pub fn induct_def(&mut self, cx: &mut Ctx, p: E, f: u32, args: &[E]) -> KResult<Result<P, E>> {
    if let Some(&k) = self.lg.st.measured.get(&f) {
      return self.induct(cx, p, args[k], f, args, k);
    }
    if self.lg.st.lex.contains_key(&f) || self.lg.st.explicit.contains_key(&f) {
      return self.induct_lex(cx, p, f, args);
    }
    Err(KernelError("induction on a def that is not recursive".into()))
  }

  /// `holds p` by induction following `f`, admitted by a lexicographic
  /// measure or its own `:measure`, at `args` (distinct variables):
  /// `meas_ind` on the tuple `x` of the arguments, with `p` at `CAR x`,
  /// `CAR (CDR x)` ..; the induction hypotheses at the recursive calls of each
  /// case (the decrease by the order, or by the measure's obligation theorems).
  pub fn induct_lex(&mut self, cx: &mut Ctx, p: E, f: u32, args: &[E]) -> KResult<Result<P, E>> {
    let obj = self.lg.obj();
    let explicit = self.lg.st.explicit.get(&f).cloned();
    let order = self.lg.st.lex.get(&f).cloned().unwrap_or_default();
    // (the function arguments stay; the induction is on the values)
    let nf = self.lg.st.nfun.get(&f).copied().unwrap_or(0);
    let (funs, args) = args.split_at(nf);
    let n = args.len();
    for (i, &a) in args.iter().enumerate() {
      if !matches!(cx.node(a), Node::Var(_)) || args[..i].contains(&a) {
        return Err(KernelError("induction following a def by a lexicographic order: its arguments must be distinct variables".into()));
      }
    }
    let def_thm = *self.st.rec_defs.get(&f).ok_or_else(|| KernelError("induction on a def that is not recursive".into()))?;
    let x = cx.dummy(obj);
    let y = cx.dummy(obj);
    let w = cx.dummy(obj);
    let projs: Vec<E> = (0..n).map(|i| self.lg.proj(cx, x, i, n)).collect::<KResult<_>>()?;
    let env = &self.lg.env;
    let mut px = p;
    for i in 0..n {
      px = pf::replace(env, cx, px, args[i], projs[i], &mut HashMap::new())?;
    }
    let pws: Vec<E> = (0..n).map(|i| self.lg.proj(cx, w, i, n)).collect::<KResult<_>>()?;
    let (mw, thms) = match &explicit {
      Some(meas @ crate::logic::Measure::Expr { thms, .. }) => (self.lg.meas_body(cx, meas, w, n)?, Some(thms.clone())),
      _ => (self.lg.lex_term(cx, &order, &pws)?, None),
    };
    let env = &self.lg.env;
    let m = cx.app_n(env, "lam", &[w, mw])?;
    // m @ x = M(projs), an ordinal
    let (_, sx) = pf::subst_eq(env, cx, w, x, mw)?;
    let beta_x = env.use_thm(cx, "lam_betai", &[sx], &[], None)?;
    let mx = cx.concl_rhs(beta_x, env);
    let ordm = self.lg.ordinal_pf(cx, mx)?;
    let env = &self.lg.env;
    let e1 = env.use_mp(cx, "E0_ORDINALPeq", &[beta_x])?;
    let e2 = env.use_mp(cx, "holdseq", &[e1])?;
    let hm = env.use_thm(cx, "mpbir", &[e2, ordm], &[], None)?;
    // x = (args) -> (holds px <-> holds p), and x = y -> ..
    let a = self.lg.tuple(cx, args)?;
    let env = &self.lg.env;
    let (to, sa) = pf::subst_eq(env, cx, x, a, px)?;
    let ga = cx.app_n(env, "eq", &[x, a])?;
    let sa = match pf::proj_simp(env, cx, ga, to)? {
      Some((to2, sp)) => {
        if to2 != p {
          return Err(KernelError("internal: the induction goal does not come back from its tuple".into()));
        }
        pf::eqtrd(env, cx, Some(sa), Some(sp))?.unwrap()
      }
      None => sa,
    };
    let ha = env.use_thm(cx, "holdseqd", &[sa], &[], None)?;
    let (_, sy) = pf::subst_eq(env, cx, x, y, px)?;
    let hy = env.use_thm(cx, "holdseqd", &[sy], &[], None)?;
    // IH: A. y (m @ y < m @ x -> holds px[y])
    let my = cx.app_n(env, "app", &[m, y])?;
    let mxx = cx.app_n(env, "app", &[m, x])?;
    let lt = cx.app_n(env, "E0_ORD_LT", &[my, mxx])?;
    let ly = pf::holds(env, cx, lt)?;
    let pty = pf::replace(env, cx, px, x, y, &mut HashMap::new())?;
    let fy = pf::holds(env, cx, pty)?;
    let imy = pf::im(env, cx, ly, fy)?;
    let ih = cx.app_n(env, "al", &[y, imy])?;
    let c0 = Context::of(env, cx, ih)?;
    let thm = &self.lg.env.thms[def_thm as usize];
    let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(funs.iter().chain(projs.iter()).copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let eqn = self.lg.env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
    let body = cx.concl_rhs(eqn, &self.lg.env);
    let lx = LexInd { order, thms, projs: projs.clone(), w, mw, beta_x };
    let st = IndState { x, y, ly, fy, ih, f, k: 0, px, gens: vec![], cites: vec![], v: x, lex: Some(lx), group: None };
    let subst: Vec<(E, E)> = args.iter().copied().zip(projs.iter().copied()).collect();
    let id = cx.id;
    self.st.renames.extend(subst.iter().map(|&(a, b)| (id, b, a)));
    let saved = std::mem::replace(&mut self.st.subst_var, subst);
    self.wf_induction_begin(cx, body, f);
    let hh = self.ind_split(cx, &c0, body, &st);
    self.wf_induction_end(matches!(hh, Ok(Ok(_))));
    self.st.subst_var = saved;
    let hh = match hh? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    Ok(Ok(self.lg.env.use_thm(cx, "meas_ind", &[hm, ha, hy, hh], &[], None)?))
  }

  /// The theorems `holds p_i` of a mutual group (ADR 0004), proved together
  /// by one induction that follows the group (ACL2's flag induction): each
  /// `p_i` is about a call `(f_i args_i)` of a def of one mutual group whose
  /// measured argument is a variable `v_i`. With `Q(x)` the conjunction of
  /// the `p_i[v_i := x]`, `count_ind` on `x`: in each case of each `f_i`'s
  /// defining equation at `x`, a call `(g .. a ..)` of a def of the group
  /// gives the induction hypotheses `p_j[v_j := a]` of the theorems about
  /// `g`, `a` its measured argument (smaller than `x`). The other variables
  /// are the same in the hypotheses (no generalization). Then each `p_i` is
  /// `Q(v_i)`'s conjunct. Err with the stuck goal of a case.
  ///
  /// `states`: for a `(mutual (defthm ..) ..)` group, each theorem's hints,
  /// in force while its cases are proved (empty for the prover's own lemmas).
  pub fn induct_group(&mut self, cx: &mut Ctx, members: &[(E, u32, Vec<E>)], states: &[crate::waterfall::MemberState]) -> KResult<Result<Vec<P>, E>> {
    let obj = self.lg.obj();
    let Some(defs) = self.lg.st.groups.get(&members[0].1).cloned() else { return Err(KernelError("a group induction on a def that is not of a mutual group".into())) };
    let mut vs = vec![];
    for (_, f, args) in members {
      if !defs.contains(f) {
        return Err(KernelError("a group induction on defs of different groups".into()));
      }
      // (a group admitted by its members' own measures has no structural induction yet)
      let Some(&k) = self.lg.st.measured.get(f) else { return Err(KernelError("a group induction on a group admitted by its members' measures is not implemented yet".into())) };
      if !matches!(cx.node(args[k]), Node::Var(_)) {
        return Err(KernelError("a group induction: a theorem's call does not have a variable at the argument its def recurses on".into()));
      }
      vs.push(args[k]);
    }
    let x = cx.dummy(obj);
    let y = cx.dummy(obj);
    // the variables the group's calls change, generalized in each theorem
    // where its call has them (a variable, not the one recursed on, not in
    // another argument): its conjunct is A. T1 .. Tn holds p_i[u_j := T_j],
    // the case's goal at generic values S_j, each call's hypothesis at the
    // call's arguments (ACL2's flag induction substitutes them all)
    let changing = self.group_changing(&defs)?;
    let eligible = |cx: &Ctx, args: &[E], i: usize, u: E| -> bool {
      matches!(cx.node(u), Node::Var(_)) && !vs.contains(&u) && !args.iter().enumerate().any(|(j, &a)| j != i && pf::contains(cx, a, u))
    };
    let mut gvars: Vec<E> = vec![];
    for (i, (_, f, args)) in members.iter().enumerate() {
      for (p, &u) in args.iter().enumerate() {
        if changing.contains(&(*f, p)) && eligible(cx, args, p, u) && !gvars.contains(&u) && u != vs[i] {
          gvars.push(u);
        }
      }
    }
    let mut gens: Vec<Vec<Gen>> = vec![];
    for (_, _, args) in members.iter() {
      let mut gs: Vec<Gen> = vec![];
      for (p, &u) in args.iter().enumerate() {
        if gvars.contains(&u) && eligible(cx, args, p, u) && !gs.iter().any(|g| g.u == u) {
          gs.push(Gen { i: Some(p), u, s: cx.dummy(obj), t: cx.dummy(obj) });
        }
      }
      gens.push(gs);
    }
    let env = &self.lg.env;
    // p_i over S (the goal) and over T (the conjunct), at x
    let mut pxs = vec![];
    let mut ptxs = vec![];
    for (i, (p, _, _)) in members.iter().enumerate() {
      let (mut pg, mut pt) = (*p, *p);
      for g in &gens[i] {
        pg = pf::replace(env, cx, pg, g.u, g.s, &mut HashMap::new())?;
        pt = pf::replace(env, cx, pt, g.u, g.t, &mut HashMap::new())?;
      }
      pxs.push(pf::replace(env, cx, pg, vs[i], x, &mut HashMap::new())?);
      ptxs.push(pf::replace(env, cx, pt, vs[i], x, &mut HashMap::new())?);
    }
    // F_i(t) = A. T1 .. Tn holds pT_i[t]; Q(t) = F_0(t) /\ (F_1(t) /\ ..)
    let f_of = |cx: &mut Ctx, i: usize, body: E| -> KResult<E> {
      let mut w = pf::holds(env, cx, body)?;
      for g in gens[i].iter().rev() {
        w = cx.app_n(env, "al", &[g.t, w])?;
      }
      Ok(w)
    };
    let q_of = |cx: &mut Ctx, ps: &[E]| -> KResult<E> {
      let n = ps.len();
      let mut w = f_of(cx, n - 1, ps[n - 1])?;
      for (i, &p) in ps[..n - 1].iter().enumerate().rev() {
        let h = f_of(cx, i, p)?;
        w = cx.app_n(env, "an", &[h, w])?;
      }
      Ok(w)
    };
    let qx = q_of(cx, &ptxs)?;
    let pys: Vec<E> = ptxs.iter().map(|&p| pf::replace(env, cx, p, x, y, &mut HashMap::new())).collect::<KResult<_>>()?;
    let qy = q_of(cx, &pys)?;
    let (_, hy) = pf::subst_eq(env, cx, x, y, qx)?;
    let cy = cx.app_n(env, "ACL2_COUNT", &[y])?;
    let cxx = cx.app_n(env, "ACL2_COUNT", &[x])?;
    let lt = cx.app_n(env, "LT", &[cy, cxx])?;
    let ly = pf::holds(env, cx, lt)?;
    let imy = pf::im(env, cx, ly, qy)?;
    let ih = cx.app_n(env, "al", &[y, imy])?;
    let c0 = Context::of(env, cx, ih)?;
    let gi = std::rc::Rc::new(GroupInd { defs: defs.clone(), thms: members.iter().map(|m| m.1).collect(), gens: gens.clone() });
    // the cases of every theorem, numbered as one induction
    let mut bodies = vec![];
    for (i, (_, f, args)) in members.iter().enumerate() {
      let def_thm = *self.st.rec_defs.get(f).ok_or_else(|| KernelError("induction on a def that is not recursive".into()))?;
      let mut args_x: Vec<E> = args.iter().map(|&a| pf::replace(&self.lg.env, cx, a, vs[i], x, &mut HashMap::new())).collect::<KResult<_>>()?;
      for g in &gens[i] {
        args_x[g.i.unwrap()] = g.s;
      }
      let thm = &self.lg.env.thms[def_thm as usize];
      let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(args_x.iter().copied()).collect();
      let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
      let eqn = self.lg.env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
      bodies.push(cx.concl_rhs(eqn, &self.lg.env));
    }
    self.wf_group_induction_begin(cx, &bodies, &defs);
    let mut hs = vec![];
    let mut stuck = None;
    for (i, (_, f, _)) in members.iter().enumerate() {
      let st = IndState { x, y, ly, fy: qy, ih, f: *f, k: self.lg.st.measured[f], px: pxs[i], gens: gens[i].clone(), cites: vec![], v: vs[i], lex: None, group: Some(gi.clone()) };
      let id = cx.id;
      self.st.renames.push((id, x, vs[i]));
      for g in &gens[i] {
        self.st.renames.push((id, g.s, g.u));
        self.st.renames.push((id, g.t, g.u));
      }
      if let Some(ms) = states.get(i) {
        self.wf_member_begin(ms);
      }
      self.st.wf.member = Some(i);
      let mut subst = vec![(vs[i], x)];
      subst.extend(gens[i].iter().map(|g| (g.u, g.s)));
      let saved = std::mem::replace(&mut self.st.subst_var, subst);
      let r = self.ind_split(cx, &c0, bodies[i], &st);
      self.st.subst_var = saved;
      let r = match r {
        Ok(Ok(p)) => self.gen_case(cx, p, &gens[i]).map(Ok),
        r => r,
      };
      match r {
        Ok(Ok(p)) => hs.push(p),
        Ok(Err(e)) => {
          self.st.wf.group_failed = Some(i);
          stuck = Some(Ok(Err(e)));
          break;
        }
        Err(e) => {
          self.st.wf.group_failed = Some(i);
          stuck = Some(Err(e));
          break;
        }
      }
    }
    self.st.wf.member = None;
    self.wf_induction_end(stuck.is_none());
    if let Some(s) = stuck {
      return s;
    }
    // IH -> Q(x)
    let env = &self.lg.env;
    let mut h = *hs.last().unwrap();
    for &p in hs[..hs.len() - 1].iter().rev() {
      h = env.use_thm(cx, "iand", &[p, h], &[], None)?;
    }
    let mut out = vec![];
    for i in 0..members.len() {
      let (_, ha) = pf::subst_eq(env, cx, x, vs[i], qx)?;
      let res = env.use_thm(cx, "count_ind", &[ha, hy, h], &[], None)?;
      // the conjunct of p_i (at v_i, it is p_i)
      let mut q = res;
      let n = members.len();
      for _ in 0..i {
        let Node::App(_, ab) = cx.node(cx.concl(q)).clone() else { unreachable!() };
        let e1 = env.use_thm(cx, "anr", &[], &[("a", ab[0]), ("b", ab[1])], None)?;
        q = env.use_thm(cx, "ax_mp", &[e1, q], &[], None)?;
      }
      if i + 1 < n {
        let Node::App(_, ab) = cx.node(cx.concl(q)).clone() else { unreachable!() };
        let e1 = env.use_thm(cx, "anl", &[], &[("a", ab[0]), ("b", ab[1])], None)?;
        q = env.use_thm(cx, "ax_mp", &[e1, q], &[], None)?;
      }
      out.push(self.gen_inst(cx, q, &gens[i])?);
    }
    Ok(Ok(out))
  }

  /// The theorems `holds p_i` proved in `cx` (by `induct_group`), each as a
  /// theorem `name_i` over its own variables `vars_i` (by name, a subset of
  /// `cx`'s): one theorem `gname`, `holds (AND p_0 (AND p_1 ..))` over all of
  /// `cx`'s variables, instantiated per member, its conjunct taken.
  pub(crate) fn split_theorems(&mut self, gname: &str, cx: &mut Ctx, pfs: &[P], members: &[(String, Vec<VarInfo>)]) -> KResult<Vec<u32>> {
    let env = &self.lg.env;
    let tru = cx.app_n(env, "tru", &[])?;
    let mut h = pf::a1i(env, cx, *pfs.last().unwrap(), tru)?;
    for &p in pfs[..pfs.len() - 1].iter().rev() {
      let q = pf::a1i(env, cx, p, tru)?;
      h = env.use_thm(cx, "AND_i", &[q, h], &[], None)?;
    }
    let h = env.use_thm(cx, "trud", &[h], &[], None)?;
    let gid = self.lg.env.add_thm(gname, cx, h, true)?;
    let names: Vec<(String, bool, u8)> = cx.vars.iter().map(|v| (v.name.clone(), v.bound, v.sort)).collect();
    let n = members.len();
    let mut out = vec![];
    for (i, (name, vars)) in members.iter().enumerate() {
      let env = &self.lg.env;
      let mut c2 = Ctx::new(env, vars.clone());
      let mut sub = vec![];
      for (nm, bound, sort) in &names {
        let e = match c2.var_named(nm) {
          Some(v) => v,
          // (a bound variable, the binder of function terms, takes a dummy)
          None if *bound => c2.dummy(*sort),
          None => c2.app_n(env, "NIL", &[])?,
        };
        sub.push((nm.as_str(), e));
      }
      let q = env.use_thm(&mut c2, &env.thms[gid as usize].name.clone(), &[], &sub, None)?;
      let tru = c2.app_n(env, "tru", &[])?;
      let mut q = pf::a1i(env, &mut c2, q, tru)?;
      for _ in 0..i {
        q = env.use_thm(&mut c2, "AND_r", &[q], &[], None)?;
      }
      if i + 1 < n {
        q = env.use_thm(&mut c2, "AND_l", &[q], &[], None)?;
      }
      let q = env.use_thm(&mut c2, "trud", &[q], &[], None)?;
      out.push(self.lg.env.add_thm(name, &mut c2, q, false)?);
    }
    Ok(out)
  }

  /// The induction hypothesis at a recursive call `f cargs` in an induction
  /// by a lexicographic measure: `G -> holds p[cargs]`, if the measure decreases.
  fn lex_ih(&mut self, cx: &mut Ctx, c: &Context, st: &IndState, lx: &LexInd, cargs: &[E]) -> KResult<Option<P>> {
    let t = self.lg.tuple(cx, cargs)?;
    let env = &self.lg.env;
    let (_, s) = pf::subst_eq(env, cx, lx.w, t, lx.mw)?;
    let bt = env.use_thm(cx, "lam_betai", &[s], &[], None)?;
    let bt_rhs = cx.concl_rhs(bt, env);
    let bt = pf::a1i(env, cx, bt, c.g)?;
    let (to, h1) = match pf::proj_simp(env, cx, c.g, bt_rhs)? {
      Some((to, sp)) => (to, pf::eqtrd(env, cx, Some(bt), Some(sp))?.unwrap()),
      None => (bt_rhs, bt),
    };
    let h2 = pf::a1i(env, cx, lx.beta_x, c.g)?;
    let ord = match &lx.thms {
      Some(thms) => {
        let Some(lt) = self.lg.obligation_lt(cx, c, thms, st.x, to)? else { return Ok(None) };
        self.lg.env.use_thm(cx, "ord_lt_count", &[h1, h2, lt], &[], None)?
      }
      None => {
        let Some(lt) = self.lg.lex_lt(cx, c, &lx.order, cargs, &lx.projs)? else { return Ok(None) };
        self.lg.env.use_thm(cx, "ord_lt_m", &[h1, h2, lt], &[], None)?
      }
    };
    let env = &self.lg.env;
    let imy = pf::im(env, cx, st.ly, st.fy)?;
    let (_, s) = pf::subst_eq(env, cx, st.y, t, imy)?;
    let e1 = env.use_thm(cx, "eale", &[s], &[], None)?;
    let hp = c.find(st.ih).ok_or_else(|| KernelError("internal: IH not in context".into()))?;
    let r = env.use_thm(cx, "rsyl", &[hp, e1], &[], None)?;
    let ihp = env.use_thm(cx, "mpd", &[ord, r], &[], None)?;
    // holds p[CAR (CONS a ..) ..] to holds p[a ..]
    let q = match cx.node(consequent(cx, ihp)) {
      Node::App(_, xs) => xs[0],
      _ => unreachable!(),
    };
    Ok(Some(match pf::proj_simp(env, cx, c.g, q)? {
      Some((_, sp)) => {
        let hb = env.use_thm(cx, "holdseqd", &[sp], &[], None)?;
        env.use_thm(cx, "mpbid", &[hb, ihp], &[], None)?
      }
      None => ihp,
    }))
  }

  /// The arguments to generalize in an induction following f at `args`: a
  /// variable (not v, not in another argument) whose position changes in
  /// some recursive call of f.
  fn generalized(&mut self, cx: &mut Ctx, def_thm: u32, f: u32, args: &[E], v: E, k: usize) -> KResult<Vec<(usize, E)>> {
    let env = &self.lg.env;
    let thm = &env.thms[def_thm as usize];
    let n = thm.nfree();
    let vars: Vec<VarInfo> = thm.var_names[..n].iter().enumerate().map(|(i, nm)| VarInfo { name: nm.clone(), sort: thm.args[i].sort, bound: false }).collect();
    // the equation over fresh variables: which positions change in its calls
    let mut cx2 = Ctx::new(env, vars);
    let formals: Vec<E> = (0..n).map(|i| cx2.var(i)).collect();
    let sub: Vec<(&str, E)> = thm.var_names.iter().map(|s| s.as_str()).zip(formals.iter().copied()).collect();
    let eqn = env.use_thm(&mut cx2, &thm.name.clone(), &[], &sub, None)?;
    let body = cx2.concl_rhs(eqn, env);
    let mut calls = vec![];
    fn collect(cx: &Ctx, e: E, f: u32, out: &mut Vec<Vec<E>>) {
      if let Node::App(t, xs) = cx.node(e) {
        if *t == f {
          out.push(xs.to_vec());
        }
        for &a in xs.iter() {
          collect(cx, a, f, out);
        }
      }
    }
    collect(&cx2, body, f, &mut calls);
    let mut out = vec![];
    for (i, &u) in args.iter().enumerate() {
      if i == k || u == v || !matches!(cx.node(u), Node::Var(_)) || out.iter().any(|&(_, w)| w == u) {
        continue;
      }
      if args.iter().enumerate().any(|(j, &a)| j != i && pf::contains(cx, a, u)) {
        continue;
      }
      if calls.iter().all(|c| c[i] == formals[i]) {
        continue;
      }
      out.push((i, u));
    }
    Ok(out)
  }

  /// `G -> holds p[x]` in the part `b` of the defining equation: split on its
  /// tests that govern recursive calls, then prove the case with the induction
  /// hypotheses at its calls.
  fn ind_split(&mut self, cx: &mut Ctx, c: &Context, b: E, st: &IndState) -> KResult<Result<P, E>> {
    let f = st.f;
    let fs: Vec<u32> = match &st.group {
      Some(g) => g.defs.clone(),
      None => vec![f],
    };
    let has_call = |cx: &Ctx, e: E| -> bool {
      fn go(cx: &Ctx, e: E, fs: &[u32]) -> bool { matches!(cx.node(e), Node::App(t, xs) if fs.contains(t) || xs.iter().any(|&a| go(cx, a, fs))) }
      go(cx, e, &fs)
    };
    if let Node::App(t, xs) = cx.node(b).clone() {
      // (a constructor test holding recursive calls splits too, as in ACL2's
      // induction scheme, its calls giving hypotheses in both cases: an
      // evaluator's `(match (ev st c1 n) (none ..) ((some st1) (ev st1 c2 n)))`.
      // Another test with calls, as `(and (f a) (f b))`, does not: its false
      // case would have the first call's hypothesis only)
      if t == self.tid("IF") && (!has_call(cx, xs[0]) || self.shape_test(cx, xs[0])) && (has_call(cx, xs[1]) || has_call(cx, xs[2])) {
        let ntc = self.st.ind_test_calls.len();
        if has_call(cx, xs[0]) {
          self.st.ind_test_calls.push(xs[0]);
        }
        let r = self.ind_split_if(cx, c, &xs, st);
        self.st.ind_test_calls.truncate(ntc);
        return r;
      }
    }
    self.ind_case(cx, c, b, st)
  }

  /// [`Prover::ind_split`] at `IF xs[0] xs[1] xs[2]`: each branch under its test.
  fn ind_split_if(&mut self, cx: &mut Ctx, c: &Context, xs: &[E], st: &IndState) -> KResult<Result<P, E>> {
    {
      {
        let ht = pf::holds(&self.lg.env, cx, xs[0])?;
        let nht = pf::not(&self.lg.env, cx, ht)?;
        // (the tests simplified again once the goal's hypotheses are assumed)
        let n0 = self.st.pending.len();
        let ct = self.assume(cx, c, ht)?;
        self.st.pending.push(xs[0]);
        let pt = self.ind_split(cx, &ct, xs[1], st);
        self.st.pending.truncate(n0);
        let pt = match pt? {
          Ok(p) => p,
          Err(e) => return Ok(Err(e)),
        };
        let mut cf = self.assume(cx, c, nht)?;
        let env = &self.lg.env;
        let nt = cx.app_n(env, "NOT", &[xs[0]])?;
        let hn = pf::holds(env, cx, nt)?;
        if cf.find(hn).is_none() {
          let q = env.use_thm(cx, "nhd_NOT", &[cf.find(nht).unwrap()], &[], None)?;
          cf.facts.push((hn, q));
        }
        self.st.pending.push(nt);
        let pfp = self.ind_split(cx, &cf, xs[2], st);
        self.st.pending.truncate(n0);
        let pfp = match pfp? {
          Ok(p) => p,
          Err(e) => return Ok(Err(e)),
        };
        let env = &self.lg.env;
        let et = env.use_thm(cx, "exp", &[pt], &[], None)?;
        let ef = env.use_thm(cx, "exp", &[pfp], &[], None)?;
        Ok(Ok(env.use_thm(cx, "casesd", &[et, ef], &[], None)?))
      }
    }
  }

  /// A case of [`Prover::ind_split`]: the recursive calls in `b` (and in the
  /// tests split on above it), each giving an induction hypothesis.
  fn ind_case(&mut self, cx: &mut Ctx, c: &Context, b: E, st: &IndState) -> KResult<Result<P, E>> {
    // (the tests' calls are this induction's: one the case's proof starts,
    // in its own context, does not see them)
    let tcs = std::mem::take(&mut self.st.ind_test_calls);
    let r = self.ind_case_in(cx, c, b, st, &tcs);
    self.st.ind_test_calls = tcs;
    r
  }

  fn ind_case_in(&mut self, cx: &mut Ctx, c: &Context, b: E, st: &IndState, tcs: &[E]) -> KResult<Result<P, E>> {
    let f = st.f;
    let fs: Vec<u32> = match &st.group {
      Some(g) => g.defs.clone(),
      None => vec![f],
    };
    self.wf_case_begin();
    let mut calls = vec![];
    for &t in tcs {
      collect(cx, t, &fs, &mut calls);
    }
    fn collect(cx: &Ctx, e: E, fs: &[u32], out: &mut Vec<E>) {
      if let Node::App(t, xs) = cx.node(e) {
        if fs.contains(t) && !out.contains(&e) {
          out.push(e);
        }
        for &a in xs.iter() {
          collect(cx, a, fs, out);
        }
      }
    }
    collect(cx, b, &fs, &mut calls);
    let mut ihs = vec![];
    if let Some(lx) = &st.lex {
      for call in calls.clone() {
        let Node::App(_, cargs) = cx.node(call).clone() else { unreachable!() };
        let nf = self.lg.st.nfun.get(&st.f).copied().unwrap_or(0);
        if let Some(p) = self.lex_ih(cx, c, st, lx, &cargs[nf..])? {
          ihs.push(p);
        }
      }
    }
    // each IH: the argument at v, and the values of the generalized binders
    // (in a group induction, with the theorem it is of)
    let mut sources: Vec<(E, Vec<E>)> = vec![];
    let mut conj: Vec<Option<usize>> = vec![];
    if let Some(gi) = &st.group {
      for call in calls {
        let Node::App(g, cargs) = cx.node(call).clone() else { unreachable!() };
        let Some(&kg) = self.lg.st.measured.get(&g) else { continue };
        for (j, &fj) in gi.thms.iter().enumerate() {
          if fj == g {
            // (the theorem's generalized variables at the call's arguments)
            sources.push((cargs[kg], gi.gens[j].iter().map(|g| g.i.map_or(g.s, |i| cargs[i])).collect()));
            conj.push(Some(j));
          }
        }
      }
    } else if st.lex.is_some() {
    } else if st.cites.is_empty() {
      for call in calls {
        let Node::App(_, cargs) = cx.node(call).clone() else { unreachable!() };
        let vals = st.gens.iter().map(|g| g.i.map_or(g.s, |i| cargs[i])).collect();
        sources.push((cargs[st.k], vals));
      }
    } else if !calls.is_empty() {
      let vpos = self.st.ih_vars.iter().position(|w| *w == st.v);
      'cite: for (cite, guards) in st.cites.clone() {
        let Some(vp) = vpos else { continue };
        for g in guards {
          let g = self.here(cx, g)?;
          if matches!(self.decided(cx, c, g)?, Some((false, _))) {
            continue 'cite;
          }
        }
        let a = self.here(cx, cite[vp])?;
        let mut vals = vec![];
        for g in &st.gens {
          let j = self.st.ih_vars.iter().position(|w| *w == g.u).unwrap();
          vals.push(self.here(cx, cite[j])?);
        }
        sources.push((a, vals));
      }
    }
    conj.resize(sources.len(), None);
    for ((a, vals), cj) in sources.into_iter().zip(conj) {
      let lt = match accessor_chain(&self.lg.env, cx, a, st.x) {
        Some(chain) => {
          let env = &self.lg.env;
          let consp = cx.app_n(env, "CONSP", &[st.x])?;
          let Some(gpf) = c.holds_fact(env, cx, consp)? else { continue };
          let (first, rest) = chain.split_first().unwrap();
          let mut lt = env.use_thm(cx, if *first == "CAR" { "lt_CAR" } else { "lt_CDR" }, &[gpf], &[], None)?;
          for r in rest {
            lt = env.use_thm(cx, if *r == "CAR" { "lt_CAR_trans" } else { "lt_CDR_trans" }, &[lt], &[], None)?;
          }
          lt
        }
        None => {
          // (a Nat counting down): count a < count x by the closing step, rules off
          let env = &self.lg.env;
          let ca = cx.app_n(env, "ACL2_COUNT", &[a])?;
          let cxx = cx.app_n(env, "ACL2_COUNT", &[st.x])?;
          let g = cx.app_n(env, "LT", &[ca, cxx])?;
          let saved = (std::mem::take(&mut self.st.rules), self.st.relieving);
          self.st.relieving = 1;
          let r = self.prove(cx, c, g);
          (self.st.rules, self.st.relieving) = saved;
          match r? {
            Ok(p) => p,
            Err(s) => {
              if std::env::var("PROVABLE_DEBUG").is_ok() {
                eprintln!("[ih lt] {} stuck at {}", self.lg.env.show(cx, g), self.lg.env.show(cx, s));
              }
              continue;
            }
          }
        }
      };
      let env = &self.lg.env;
      let imy = pf::im(env, cx, st.ly, st.fy)?;
      let (_, s) = pf::subst_eq(env, cx, st.y, a, imy)?;
      let e1 = env.use_thm(cx, "eale", &[s], &[], None)?;
      let hp = c.find(st.ih).ok_or_else(|| KernelError("internal: IH not in context".into()))?;
      let r = env.use_thm(cx, "rsyl", &[hp, e1], &[], None)?;
      let mut ihp = env.use_thm(cx, "mpd", &[lt, r], &[], None)?;
      // (a group induction: the conjunct of the theorem about the call's def)
      if let (Some(j), Some(gi)) = (cj, &st.group) {
        ihp = gi.conjunct(env, cx, ihp, j)?;
      }
      // the generalized binders at the call's arguments (in a group
      // induction, those of the theorem about the call's def)
      let gens: &[Gen] = match (cj, &st.group) {
        (Some(j), Some(gi)) => &gi.gens[j],
        _ => &st.gens,
      };
      for (gk, g) in gens.iter().enumerate() {
        let cur = consequent(cx, ihp);
        let inner = match cx.node(cur) {
          Node::App(_, xs) => xs[1],
          _ => unreachable!(),
        };
        let (_, s1) = pf::subst_eq(env, cx, g.t, vals[gk], inner)?;
        let e1 = env.use_thm(cx, "eale", &[s1], &[], None)?;
        ihp = env.use_thm(cx, "rsyl", &[ihp, e1], &[], None)?;
      }
      ihs.push(ihp);
    }
    // the induction hypotheses as facts of the case; their simplified forms
    // once the goal's hypotheses are assumed
    let mut c2 = c.clone();
    let n0 = self.st.pending.len();
    for &ihp in &ihs {
      let h = consequent(cx, ihp);
      self.add_fact(cx, &mut c2, h, ihp, 0)?;
      if let Node::App(_, xs) = cx.node(h) {
        self.st.pending.push(xs[0]);
      }
    }
    if std::env::var("PROVABLE_DEBUG_INST").is_ok() {
      let ps: Vec<String> = self.st.pending.iter().map(|&p| self.lg.env.show(cx, p).chars().take(100).collect()).collect();
      eprintln!("[leaf] {} ihs; pending {:?}", ihs.len(), ps);
    }
    // (a type lemma proved by the typing walk closes its cases by the walk: typing.rs, M2)
    if let Some(r) = crate::typing::leaf_hook(self, cx, &c2, st.f, st.px) {
      self.st.pending.truncate(n0);
      return r;
    }
    // the top clause, for the opening rule in the leaf (see `leaf_top`)
    let mut top = std::collections::HashSet::new();
    fn subterms(cx: &Ctx, e: E, out: &mut std::collections::HashSet<E>) {
      if out.insert(e) {
        if let Node::App(_, xs) = cx.node(e) {
          xs.iter().for_each(|&a| subterms(cx, a, out));
        }
      }
    }
    for &e in self.st.pending.iter().chain([st.px, b].iter()) {
      subterms(cx, e, &mut top);
    }
    // the sides of the induction hypotheses' equalities (under their implications and conjunctions)
    let mut sides = std::collections::HashSet::new();
    let (imp, and, if_, eq, nil) = (self.tid("IMPLIES"), self.tid("AND"), self.tid("IF"), self.tid("EQUAL"), self.tid("NIL"));
    let mut stack: Vec<E> = self.st.pending[n0..].to_vec();
    while let Some(h) = stack.pop() {
      let Node::App(t, xs) = cx.node(h).clone() else { continue };
      if t == imp {
        stack.push(xs[1]);
      } else if t == and {
        stack.extend(xs.iter().copied());
      } else if t == if_ && matches!(cx.node(xs[2]), Node::App(u, _) if *u == nil) {
        stack.extend([xs[0], xs[1]]);
      } else if t == eq {
        sides.extend([xs[0], xs[1]]);
      }
    }
    let saved_top = self.st.leaf_top.replace((cx.id, top, sides));
    self.st.simp_gen += 1;
    let rec = self.rec_on() && self.st.wf.frames.last().is_some_and(|f| f.label.is_some());
    if rec {
      let hs: Vec<E> = ihs.iter().map(|&p| consequent(cx, p)).collect();
      self.rec_case(cx, &c2, st.px, &hs);
    }
    let r = self.prove_leaf(cx, &c2, st.px);
    if rec {
      if let Ok(Ok(p)) = &r {
        self.rec_case_end(cx, *p);
      }
    }
    self.st.leaf_top = saved_top;
    self.st.simp_gen += 1;
    if std::env::var("PROVABLE_DEBUG_INST").is_ok() {
      eprintln!("[leaf] done {:?}", r.as_ref().map(|x| x.is_ok()));
    }
    self.st.pending.truncate(n0);
    r
  }
}

/// The defs a def calls (in its body and its measure), other than itself
/// and the defs of its mutual group.
pub fn callees(d: &crate::elab::Def) -> Vec<crate::syntax::Sym> {
  let mut calls = vec![];
  for b in d.body.iter().chain(d.measure.iter()) {
    crate::elab::walk(b, &mut |x| {
      if let crate::elab::ExprK::Call { name: n, .. } = &x.k {
        if *n != d.name && !d.group.contains(n) && !calls.contains(n) {
          calls.push(n.clone());
        }
      }
    });
  }
  calls
}

/// An admission error that is a failure to show termination (not a missing feature).
pub fn is_termination_failure(msg: &str) -> bool { msg.contains("does not shrink") || msg.contains("does not decrease") || msg.contains("measure obligation") }

/// The fact `f` of a proof `G -> f`.
fn consequent(cx: &Ctx, p: P) -> E {
  match cx.node(cx.concl(p)) {
    Node::App(_, xs) if xs.len() == 2 => xs[1],
    _ => cx.concl(p),
  }
}

#[derive(Clone)]
struct Gen {
  /// The argument position in the def followed (None: generalized for an (ih ..) citation).
  i: Option<usize>,
  u: E,
  s: E,
  t: E,
}

struct IndState {
  gens: Vec<Gen>,
  /// The cited (ih ..)'s, when they change other variables: the case's hypotheses instead of its calls'.
  cites: Vec<(Vec<E>, Vec<E>)>,
  v: E,
  x: E,
  y: E,
  ly: E,
  fy: E,
  ih: E,
  f: u32,
  k: usize,
  px: E,
  /// An induction on the argument tuple `x` by a lexicographic measure.
  lex: Option<LexInd>,
  /// A group induction (`Prover::induct_group`): `fy` is the conjunction of
  /// the theorems at `y`, and the calls of every def of the group give
  /// induction hypotheses.
  group: Option<std::rc::Rc<GroupInd>>,
}

/// The theorems of a group induction, and the defs of the group.
struct GroupInd {
  /// Every def of the mutual group (MM0 terms).
  defs: Vec<u32>,
  /// Each theorem's def (whose calls give its hypotheses).
  thms: Vec<u32>,
  /// Each theorem's generalized variables (its conjunct is `A. T1 .. Tn holds p[..]`).
  gens: Vec<Vec<Gen>>,
}

impl GroupInd {
  /// `G -> holds p_j[x := a]` from `G -> Q(a)`: conjunct `j` of `n`.
  fn conjunct(&self, env: &crate::kernel::Env, cx: &mut Ctx, mut q: P, j: usize) -> KResult<P> {
    let n = self.thms.len();
    for _ in 0..j {
      q = env.use_thm(cx, "anrd", &[q], &[], None)?;
    }
    if j + 1 < n {
      q = env.use_thm(cx, "anld", &[q], &[], None)?;
    }
    Ok(q)
  }
}

struct LexInd {
  order: Vec<usize>,
  /// For a def's own `:measure`: its obligation theorems (else the order is lexicographic).
  thms: Option<Vec<u32>>,
  /// `CAR x`, `CAR (CDR x)` ..: the arguments.
  projs: Vec<E>,
  /// The measure's bound variable and body `M(w)`, and `m @ x = M(projs)`.
  w: E,
  mw: E,
  beta_x: P,
}

/// The CAR/CDR names taking `base` to `e`, innermost first; None if `e` is not such a chain.
fn accessor_chain(env: &crate::kernel::Env, cx: &Ctx, e: E, base: E) -> Option<Vec<&'static str>> {
  let (car, cdr) = (env.term_id("CAR"), env.term_id("CDR"));
  let mut out = vec![];
  let mut cur = e;
  while cur != base {
    let Node::App(t, args) = cx.node(cur) else { return None };
    out.push(if *t == car {
      "CAR"
    } else if *t == cdr {
      "CDR"
    } else {
      return None;
    });
    cur = args[0];
  }
  if out.is_empty() {
    return None;
  }
  out.reverse();
  Some(out)
}

impl Ctx {
  /// The right side of a proof's conclusion `G -> a = b` or `a = b`.
  pub fn concl_rhs(&self, p: P, env: &crate::kernel::Env) -> E {
    let mut e = self.concl(p);
    if let Node::App(t, xs) = self.node(e) {
      if *t == env.term_id("im") {
        e = xs[1];
      }
    }
    match self.node(e) {
      Node::App(_, xs) => xs[1],
      _ => e,
    }
  }
}

// ---------------------------------------------------------------------------
// distinct ground values (constructor tags), as the JS `diff`

/// Is `e` a value built of conses, constants (tags, literals, `NIL`, `T`)
/// and numerals, with one constant at least (numerals alone are arithmetic's)?
fn is_value(env: &crate::kernel::Env, cx: &Ctx, e: E) -> bool {
  fn walk(env: &crate::kernel::Env, cx: &Ctx, e: E, k: &mut bool) -> bool {
    let Node::App(t, xs) = cx.node(e) else { return false };
    let n = env.terms[*t as usize].name.as_str();
    match n {
      "CONS" => xs.iter().all(|&a| walk(env, cx, a, k)),
      "ZERO" | "ONE" => true,
      "BINARY_PLUS" => xs.iter().all(|&a| walk(env, cx, a, k)),
      "NIL" | "T" => {
        *k = true;
        true
      }
      _ if xs.is_empty() && is_const_name(n) => {
        *k = true;
        true
      }
      _ => false,
    }
  }
  let mut k = false;
  walk(env, cx, e, &mut k) && k
}

/// A constant the logic builds as a named definition: a constructor tag
/// (`Q_..`) or a string literal (`S_..`).
fn is_const_name(n: &str) -> bool { n.starts_with("Q_") || crate::logic::is_lit_name(n) }

impl Prover<'_, '_> {
  fn tname<'e>(&'e self, cx: &Ctx, e: E) -> &'e str {
    match cx.node(e) {
      Node::App(h, _) => self.lg.env.terms[*h as usize].name.as_str(),
      _ => "",
    }
  }

  fn arg(cx: &Ctx, e: E, i: usize) -> E {
    match cx.node(e) {
      Node::App(_, xs) => xs[i],
      _ => e,
    }
  }

  /// The value of a unary numeral.
  fn nat_of(&self, cx: &Ctx, e: E) -> Option<u64> {
    match self.tname(cx, e) {
      "ZERO" => Some(0),
      "ONE" => Some(1),
      "BINARY_PLUS" if self.tname(cx, Self::arg(cx, e, 0)) == "ONE" => self.nat_of(cx, Self::arg(cx, e, 1)).map(|k| k + 1),
      _ => None,
    }
  }

  /// `INTEGERP x = T` and `LT x 0 = NIL` for a numeral.
  fn nat_facts(&self, cx: &mut Ctx, x: E) -> KResult<(P, P)> {
    let env = &self.lg.env;
    match self.tname(cx, x) {
      "ZERO" => Ok((env.use_thm(cx, "INTEGERP_0e", &[], &[], None)?, env.use_thm(cx, "LT_0_0e", &[], &[], None)?)),
      "ONE" => Ok((env.use_thm(cx, "INTEGERP_1e", &[], &[], None)?, env.use_thm(cx, "LT_ONE_0", &[], &[], None)?)),
      _ => {
        let (i, n) = self.nat_facts(cx, Self::arg(cx, x, 1))?;
        let env = &self.lg.env;
        Ok((env.use_thm(cx, "INTEGERP_succe", &[i], &[], None)?, env.use_thm(cx, "nat_succ", &[i, n], &[], None)?))
      }
    }
  }

  /// `LT x y = T` or `= NIL`, for numerals.
  fn lt_num(&self, cx: &mut Ctx, x: E, y: E) -> KResult<P> {
    let env = &self.lg.env;
    if x == y {
      return env.use_thm(cx, "LT_self", &[], &[("a", x)], None);
    }
    let zero = cx.app_n(env, "ZERO", &[])?;
    let (nx, ny) = (self.tname(cx, x).to_string(), self.tname(cx, y).to_string());
    if nx == "ZERO" {
      if ny == "ONE" {
        return env.use_thm(cx, "LT_0_ONEe", &[], &[], None);
      }
      let (i, n) = self.nat_facts(cx, Self::arg(cx, y, 1))?;
      return self.lg.env.use_thm(cx, "LT_0_succ", &[i, n], &[], None);
    }
    if ny == "ZERO" {
      return Ok(self.nat_facts(cx, x)?.1);
    }
    let (a, b) = if nx == "ONE" {
      let y1 = Self::arg(cx, y, 1);
      (env.use_thm(cx, "LT_one_succ", &[], &[("b", y1)], None)?, self.lt_num(cx, zero, y1)?)
    } else if ny == "ONE" {
      let x1 = Self::arg(cx, x, 1);
      (env.use_thm(cx, "LT_succ_one", &[], &[("a", x1)], None)?, self.lt_num(cx, x1, zero)?)
    } else {
      let (x1, y1) = (Self::arg(cx, x, 1), Self::arg(cx, y, 1));
      (env.use_thm(cx, "LT_succ_cancel", &[], &[("a", x1), ("b", y1)], None)?, self.lt_num(cx, x1, y1)?)
    };
    self.lg.env.use_mp(cx, "eqtr", &[a, b])
  }

  /// `a != b` for different numerals.
  fn ne_num(&self, cx: &mut Ctx, a: E, b: E) -> KResult<P> {
    let (m, n) = (self.nat_of(cx, a).unwrap(), self.nat_of(cx, b).unwrap());
    let (x, y) = if m < n { (a, b) } else { (b, a) };
    let lt = self.lt_num(cx, x, y)?;
    let p = self.lg.env.use_thm(cx, "ne_of_lt", &[lt], &[], None)?;
    if m < n { Ok(p) } else { self.lg.env.use_mp(cx, "necom", &[p]) }
  }

  /// `CHAR_CODE (CODE_CHAR n) = n` for a numeral below 256: the theorem
  /// `chc_<n>`, proved once per program (a numeral's facts take a step per unit).
  fn char_code(&mut self, cx: &mut Ctx, n: E) -> KResult<Option<P>> {
    let Some(k) = self.nat_of(cx, n).filter(|&k| k < 256) else { return Ok(None) };
    let name = format!("chc_{k}");
    if !self.lg.env.has_thm(&name) {
      let mut c0 = Ctx::new(&self.lg.env, vec![]);
      let n0 = self.lg.num(&mut c0, &num_bigint::BigInt::from(k))?;
      let Some(p) = self.char_code_proof(&mut c0, n0)? else { return Ok(None) };
      self.lg.env.add_thm(&name, &mut c0, p, false)?;
    }
    Ok(Some(self.lg.env.use_thm(cx, &name, &[], &[], None)?))
  }

  fn char_code_proof(&mut self, cx: &mut Ctx, n: E) -> KResult<Option<P>> {
    let (i, nn) = self.nat_facts(cx, n)?;
    // n < 256, the base theory's 256 being (B0 .. (B0 1)): n is below the
    // numeral 256 (counting down), which is (B0 .. (B0 1)) (`num_256`)
    self.num_256()?;
    let m = self.lg.num(cx, &num_bigint::BigInt::from(256))?;
    let lt = self.lt_num(cx, n, m)?;
    let env = &self.lg.env;
    let u = env.use_thm(cx, "num_256", &[], &[], None)?;
    let idn = env.use_thm(cx, "eqid", &[], &[("a", n)], None)?;
    let e = env.use_mp(cx, "LTeq", &[idn, u])?;
    let e = env.use_thm(cx, "eqcomi", &[e], &[], None)?;
    let p = env.use_mp(cx, "eqtr", &[e, lt])?;
    Ok(Some(env.use_thm(cx, "CHAR_CODE_CODE_CHARe", &[i, nn, p], &[], None)?))
  }

  /// The theorem `num_256`: the numeral 256 is the base theory's
  /// `(B0 (B0 (B0 (B0 (B0 (B0 (B0 (B0 1))))))))`, proved once per program:
  /// `(B0 x)` is `(+ x x)`, and a sum of numerals is a numeral by associativity.
  fn num_256(&mut self) -> KResult<()> {
    if self.lg.env.has_thm("num_256") {
      return Ok(());
    }
    let mut c0 = Ctx::new(&self.lg.env, vec![]);
    let cx = &mut c0;
    let lg = &*self.lg;
    let env = &lg.env;
    let one = cx.app_n(env, "ONE", &[])?;
    // `(+ 'm 'n) = 'm+n`, for m, n >= 1
    let sum = |cx: &mut Ctx, m: u64, n: u64| -> KResult<P> {
      let un = lg.num(cx, &num_bigint::BigInt::from(n))?;
      let s1 = cx.app_n(env, "BINARY_PLUS", &[one, un])?;
      let mut p = env.use_thm(cx, "eqid", &[], &[("a", s1)], None)?;
      for j in 2..=m {
        // (+ (+ 1 'j-1) 'n) = (+ 1 (+ 'j-1 'n)) = (+ 1 'j-1+n)
        let uj = lg.num(cx, &num_bigint::BigInt::from(j - 1))?;
        let a = env.use_thm(cx, "PLUS_assoce", &[], &[("a", one), ("b", uj), ("c", un)], None)?;
        let id1 = env.use_thm(cx, "eqid", &[], &[("a", one)], None)?;
        let b = env.use_mp(cx, "BINARY_PLUSeq", &[id1, p])?;
        p = env.use_mp(cx, "eqtr", &[a, b])?;
      }
      Ok(p)
    };
    // the tree (+ (+ ..) (+ ..)) of 2^j ones, which is (B0 .. (B0 1)) by
    // definition, is the numeral 2^j
    let mut bin = one;
    let mut p = env.use_thm(cx, "eqid", &[], &[("a", one)], None)?;
    for j in 0..8 {
      let h = 1u64 << j;
      let q = env.use_mp(cx, "BINARY_PLUSeq", &[p, p])?;
      let s = sum(cx, h, h)?;
      p = env.use_mp(cx, "eqtr", &[q, s])?;
      bin = cx.app_n(env, "B0", &[bin])?;
    }
    let p = env.use_thm(cx, "eqcomi", &[p], &[], None)?;
    let m = lg.num(cx, &num_bigint::BigInt::from(256))?;
    let target = pf::eq(env, cx, m, bin)?;
    let p = env.conv(cx, target, p);
    self.lg.env.add_thm("num_256", &mut c0, p, false)?;
    Ok(())
  }

  /// `STRINGP x = T` for a string literal `x` (its definition `S_..`, the `STR` of its characters).
  fn lit_stringp(&mut self, cx: &mut Ctx, x: E) -> KResult<Option<P>> {
    let Node::App(t, xs) = cx.node(x).clone() else { return Ok(None) };
    if !xs.is_empty() || !crate::logic::is_lit_name(&self.lg.env.terms[t as usize].name) {
      return Ok(None);
    }
    let env = &self.lg.env;
    let u = env.unfold(cx, x, None)?;
    let p = env.use_thm(cx, "STRINGP_STRe", &[], &[("a", Self::arg(cx, u, 0))], None)?;
    let sp = cx.app_n(env, "STRINGP", &[x])?;
    let tru = cx.app_n(env, "T", &[])?;
    let target = pf::eq(env, cx, sp, tru)?;
    Ok(Some(env.conv(cx, target, p)))
  }

  /// `holds (CHARACTER_LISTP l)` for a list of characters.
  fn char_list(&self, cx: &mut Ctx, l: E) -> KResult<Option<P>> {
    let env = &self.lg.env;
    match self.tname(cx, l) {
      "NIL" => Ok(Some(env.use_thm(cx, "CHARACTER_LISTP_NIL", &[], &[], None)?)),
      "CONS" if self.tname(cx, Self::arg(cx, l, 0)) == "CODE_CHAR" => {
        let n = Self::arg(cx, Self::arg(cx, l, 0), 0);
        let Some(r) = self.char_list(cx, Self::arg(cx, l, 1))? else { return Ok(None) };
        Ok(Some(self.lg.env.use_thm(cx, "CHARACTER_LISTP_CODE_CHAR", &[r], &[("n", n)], None)?))
      }
      _ => Ok(None),
    }
  }

  /// `a != b` for ground values the logic builds differently (constructor
  /// tags: symbols with different names; their strings, characters and
  /// numerals); None when it cannot tell.
  pub(crate) fn ground_ne(&mut self, cx: &mut Ctx, a: E, b: E) -> KResult<Option<P>> {
    if a == b {
      return Ok(None);
    }
    let (na, nb) = (self.tname(cx, a).to_string(), self.tname(cx, b).to_string());
    // a tag: its definition, the interned symbol
    for (x, n, first) in [(a, &na, true), (b, &nb, false)] {
      if n.starts_with("Q_") || crate::logic::is_lit_name(n) {
        let env = &self.lg.env;
        let u = env.unfold(cx, x, None)?;
        let (a2, b2) = if first { (u, b) } else { (a, u) };
        let Some(p) = self.ground_ne(cx, a2, b2)? else { return Ok(None) };
        let env = &self.lg.env;
        let target = cx.app_n(env, "ne", &[a, b])?;
        return Ok(Some(env.conv(cx, target, p)));
      }
    }
    if self.nat_of(cx, a).is_some() && self.nat_of(cx, b).is_some() {
      return Ok(Some(self.ne_num(cx, a, b)?));
    }
    match (na.as_str(), nb.as_str()) {
      ("INTERN_IN_PACKAGE_OF_SYMBOL", "INTERN_IN_PACKAGE_OF_SYMBOL") => {
        let (x, w, y, v) = (Self::arg(cx, a, 0), Self::arg(cx, a, 1), Self::arg(cx, b, 0), Self::arg(cx, b, 1));
        let wit = |n: &str| match n {
          "W_ACL2" => Some("SYMBOLP_W_ACL2"),
          "W_KEYWORD" => Some("SYMBOLP_W_KEYWORD"),
          "W_LISP" => Some("SYMBOLP_W_LISP"),
          _ => None,
        };
        let (Some(pw), Some(pv)) = (wit(self.tname(cx, w)), wit(self.tname(cx, v))) else { return Ok(None) };
        if self.tname(cx, x) != "STR" || self.tname(cx, y) != "STR" {
          return Ok(None);
        }
        let Some(d) = self.ground_ne(cx, x, y)? else { return Ok(None) };
        let env = &self.lg.env;
        let tru = cx.app_n(env, "tru", &[])?;
        let strp = |cx: &mut Ctx, z: E| -> KResult<P> {
          let s = env.use_thm(cx, "STRINGP_STRe", &[], &[("a", Self::arg(cx, z, 0))], None)?;
          let s = pf::a1i(env, cx, s, tru)?;
          let s = env.use_thm(cx, "holds_eqT", &[s], &[], None)?;
          env.use_thm(cx, "trud", &[s], &[], None)
        };
        let (sx, sy) = (strp(cx, x)?, strp(cx, y)?);
        let (hw, hv) = (env.use_thm(cx, pw, &[], &[], None)?, env.use_thm(cx, pv, &[], &[], None)?);
        Ok(Some(env.use_thm(cx, "sym_ne", &[sx, sy, hw, hv, d], &[], None)?))
      }
      ("STR", "STR") => {
        let (x, y) = (Self::arg(cx, a, 0), Self::arg(cx, b, 0));
        let Some(d) = self.ground_ne(cx, x, y)? else { return Ok(None) };
        let (Some(cx1), Some(cy1)) = (self.char_list(cx, x)?, self.char_list(cx, y)?) else { return Ok(None) };
        Ok(Some(self.lg.env.use_thm(cx, "str_ne", &[cx1, cy1, d], &[], None)?))
      }
      ("CODE_CHAR", "CODE_CHAR") => {
        let (m, n) = (Self::arg(cx, a, 0), Self::arg(cx, b, 0));
        if !matches!((self.nat_of(cx, m), self.nat_of(cx, n)), (Some(i), Some(j)) if i < 256 && j < 256) {
          return Ok(None);
        }
        let (Some(cm), Some(cn)) = (self.char_code(cx, m)?, self.char_code(cx, n)?) else { return Ok(None) };
        let d = self.ne_num(cx, m, n)?;
        Ok(Some(self.lg.env.use_thm(cx, "code_char_ne2", &[cm, cn, d], &[], None)?))
      }
      // a string and a symbol (a tag, NIL, T) or a cons
      ("STR", "INTERN_IN_PACKAGE_OF_SYMBOL" | "NIL" | "T" | "CONS") | ("INTERN_IN_PACKAGE_OF_SYMBOL" | "NIL" | "T" | "CONS", "STR") => {
        let (s, o, on) = if na == "STR" { (a, b, nb.as_str()) } else { (b, a, na.as_str()) };
        let env = &self.lg.env;
        let sp = env.use_thm(cx, "STRINGP_STRe", &[], &[("a", Self::arg(cx, s, 0))], None)?;
        let other = match on {
          "CONS" => {
            let h = env.use_thm(cx, "CONSP_CONSe", &[], &[("a", Self::arg(cx, o, 0)), ("b", Self::arg(cx, o, 1))], None)?;
            env.use_thm(cx, "CONSP_STRINGPe", &[h], &[], None)?
          }
          _ => {
            let h = match on {
              "NIL" => env.use_thm(cx, "SYMBOLP_NILe", &[], &[], None)?,
              "T" => env.use_thm(cx, "SYMBOLP_Te", &[], &[], None)?,
              _ => env.use_thm(cx, "SYMBOLP_INTERNe", &[], &[("a", Self::arg(cx, o, 0)), ("b", Self::arg(cx, o, 1))], None)?,
            };
            env.use_thm(cx, "SYMBOLP_STRINGPe", &[h], &[], None)?
          }
        };
        let p = env.use_thm(cx, "ne_STRINGP", &[sp, other], &[], None)?;
        if na == "STR" { Ok(Some(p)) } else { Ok(Some(env.use_mp(cx, "necom", &[p])?)) }
      }
      ("CONS", "CONS") => {
        let (a1, b1, a2, b2) = (Self::arg(cx, a, 0), Self::arg(cx, a, 1), Self::arg(cx, b, 0), Self::arg(cx, b, 1));
        // (each part as a pair of tags or literals, by their theorem proved once)
        if let Some(d) = self.tag_ne(cx, a1, a2)? {
          return Ok(Some(self.lg.env.use_thm(cx, "CONS_ne1", &[d], &[("b", b1), ("d", b2)], None)?));
        }
        let Some(d) = self.tag_ne(cx, b1, b2)? else { return Ok(None) };
        Ok(Some(self.lg.env.use_thm(cx, "CONS_ne2", &[d], &[("a", a1), ("c", a2)], None)?))
      }
      // a cons and a symbol (a tag, T)
      ("CONS", "INTERN_IN_PACKAGE_OF_SYMBOL" | "T") | ("INTERN_IN_PACKAGE_OF_SYMBOL" | "T", "CONS") => {
        let (c, o, on) = if na == "CONS" { (a, b, nb.as_str()) } else { (b, a, na.as_str()) };
        let env = &self.lg.env;
        let h1 = env.use_thm(cx, "CONSP_CONSe", &[], &[("a", Self::arg(cx, c, 0)), ("b", Self::arg(cx, c, 1))], None)?;
        let hs = match on {
          "T" => env.use_thm(cx, "SYMBOLP_Te", &[], &[], None)?,
          _ => env.use_thm(cx, "SYMBOLP_INTERNe", &[], &[("a", Self::arg(cx, o, 0)), ("b", Self::arg(cx, o, 1))], None)?,
        };
        let h2 = env.use_thm(cx, "SYMBOLP_CONSPe", &[hs], &[], None)?;
        let p = env.use_thm(cx, "ne_CONSP", &[h1, h2], &[], None)?;
        if na == "CONS" { Ok(Some(p)) } else { Ok(Some(env.use_mp(cx, "necom", &[p])?)) }
      }
      ("CONS", "NIL") | ("NIL", "CONS") => {
        let c = if na == "CONS" { a } else { b };
        let env = &self.lg.env;
        let h1 = env.use_thm(cx, "CONSP_CONSe", &[], &[("a", Self::arg(cx, c, 0)), ("b", Self::arg(cx, c, 1))], None)?;
        let h2 = env.use_thm(cx, "CONSP_NIL", &[], &[], None)?;
        let p = env.use_thm(cx, "ne_CONSP", &[h1, h2], &[], None)?;
        if na == "CONS" { Ok(Some(p)) } else { Ok(Some(env.use_mp(cx, "necom", &[p])?)) }
      }
      _ => Ok(None),
    }
  }

  /// `a != b` for two different constructor tags, by the theorem that they
  /// differ, proved once (`ground_ne` proves it again each time).
  pub(crate) fn tag_ne(&mut self, cx: &mut Ctx, a: E, b: E) -> KResult<Option<P>> {
    let (Node::App(ta, xa), Node::App(tb, xb)) = (cx.node(a).clone(), cx.node(b).clone()) else { return Ok(None) };
    let tag = |t: u32| is_const_name(&self.lg.env.terms[t as usize].name);
    if !xa.is_empty() || !xb.is_empty() || ta == tb || !tag(ta) || !tag(tb) {
      return self.ground_ne(cx, a, b);
    }
    let name = format!("{}_ne_{}", self.lg.env.terms[ta as usize].name, self.lg.env.terms[tb as usize].name);
    if !self.lg.env.has_thm(&name) {
      let mut c0 = Ctx::new(&self.lg.env, vec![]);
      let (a0, b0) = (c0.app(&self.lg.env, ta, &[])?, c0.app(&self.lg.env, tb, &[])?);
      let Some(p) = self.ground_ne(&mut c0, a0, b0)? else { return Ok(None) };
      self.lg.env.add_thm(&name, &mut c0, p, false)?;
    }
    Ok(Some(self.lg.env.use_thm(cx, &name, &[], &[], None)?))
  }

  /// `G -> EQUAL a b = NIL` for two different constructor tags (the theorem
  /// that they differ proved once).
  fn tags_differ(&mut self, cx: &mut Ctx, c: &Context, a: E, b: E) -> KResult<Option<P>> {
    let (Node::App(ta, xa), Node::App(tb, xb)) = (cx.node(a).clone(), cx.node(b).clone()) else { return Ok(None) };
    if !xa.is_empty() || !xb.is_empty() || ta == tb {
      return Ok(None);
    }
    let tag = |t: u32| is_const_name(&self.lg.env.terms[t as usize].name);
    if !tag(ta) || !tag(tb) {
      return Ok(None);
    }
    let name = format!("{}_ne_{}", self.lg.env.terms[ta as usize].name, self.lg.env.terms[tb as usize].name);
    if !self.lg.env.has_thm(&name) {
      let mut c0 = Ctx::new(&self.lg.env, vec![]);
      let (a0, b0) = (c0.app(&self.lg.env, ta, &[])?, c0.app(&self.lg.env, tb, &[])?);
      let Some(p) = self.ground_ne(&mut c0, a0, b0)? else { return Ok(None) };
      self.lg.env.add_thm(&name, &mut c0, p, false)?;
    }
    let env = &self.lg.env;
    let ne = env.use_thm(cx, &name, &[], &[], None)?;
    let q = env.use_mp(cx, "EQUAL_f", &[ne])?;
    Ok(Some(pf::a1i(env, cx, q, c.g)?))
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

  /// Prove `name` (no proof steps: the closing step alone), as a theorem checked by mm0-c.
  fn closes(src: &str, names: &[&str]) {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(src.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    for name in names {
      let p = prog.props[*name].clone();
      // the statement: (IMPLIES (type hypotheses) body)
      let obj = lg.obj();
      let vars: Vec<VarInfo> = p.params.iter().map(|q| VarInfo { name: mangle(&q.name), sort: obj, bound: false }).collect();
      let mut cx = Ctx::new(&lg.env, vars);
      let sc: Vec<_> = p.params.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(i))).collect();
      let mut calls = vec![];
      crate::elab::walk(&p.body, &mut |x| {
        if let crate::elab::ExprK::Call { name, .. } = &x.k {
          calls.push(name.clone());
        }
      });
      for c in calls {
        lg.admit(&c).unwrap();
      }
      let mut hyps = vec![];
      for (i, q) in p.params.iter().enumerate() {
        let v = cx.var(i);
        if let Some(h) = lg.type_hyp(&mut cx, &q.ty, v).unwrap() {
          hyps.push(h);
        }
      }
      let body = lg.term(&mut cx, &p.body, &sc, &[]).unwrap();
      let mut goal = body;
      for &h in hyps.iter().rev() {
        goal = cx.app_n(&lg.env, "IMPLIES", &[h, goal]).unwrap();
      }
      let tru = cx.app_n(&lg.env, "tru", &[]).unwrap();
      let tru_p = lg.env.use_thm(&mut cx, "id", &[], &[("a", tru)], None).unwrap();
      let c = Context { g: tru, facts: vec![(tru, tru_p)], absurd: false };
      let mut pr = Prover::new(&mut lg);
      let r = pr.prove(&mut cx, &c, goal).unwrap();
      let pf = match r {
        Ok(p) => p,
        Err(stuck) => panic!("{name} stuck at {}", lg.env.show(&cx, stuck)),
      };
      let p = lg.env.use_thm(&mut cx, "trud", &[pf], &[], None).unwrap();
      lg.env.add_thm(&format!("t_{}", mangle(name)), &mut cx, p, false).unwrap();
    }
    let dir = std::env::temp_dir().join(format!("provable-prover-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
  }

  /// Prove `name` by induction on its first variable, following its first call of `def`.
  fn by_induction(src: &str, cases: &[(&str, &str, usize)]) {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(src.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    for &(name, def, var) in cases {
      let p = prog.props[name].clone();
      let obj = lg.obj();
      let vars: Vec<VarInfo> = p.params.iter().map(|q| VarInfo { name: mangle(&q.name), sort: obj, bound: false }).collect();
      let mut cx = Ctx::new(&lg.env, vars);
      let sc: Vec<_> = p.params.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(i))).collect();
      let mut calls = vec![];
      crate::elab::walk(&p.body, &mut |x| {
        if let crate::elab::ExprK::Call { name, .. } = &x.k {
          calls.push(name.clone());
        }
      });
      for c in calls {
        lg.admit(&c).unwrap();
      }
      let mut hyps = vec![];
      for (i, q) in p.params.iter().enumerate() {
        let v = cx.var(i);
        if let Some(h) = lg.type_hyp(&mut cx, &q.ty, v).unwrap() {
          hyps.push(h);
        }
      }
      let body = lg.term(&mut cx, &p.body, &sc, &[]).unwrap();
      let mut goal = body;
      for &h in hyps.iter().rev() {
        goal = cx.app_n(&lg.env, "IMPLIES", &[h, goal]).unwrap();
      }
      let f = lg.st.defs[def].term;
      // the first call of def in the goal, and the position of the variable in it
      let v = cx.var(var);
      fn find(cx: &Ctx, e: E, f: u32, v: E) -> Option<E> {
        match cx.node(e) {
          Node::App(t, xs) => if *t == f && xs.contains(&v) { Some(e) } else { xs.iter().find_map(|&a| find(cx, a, f, v)) },
          _ => None,
        }
      }
      let call = find(&cx, goal, f, v).expect("a call");
      let Node::App(_, args) = cx.node(call).clone() else { unreachable!() };
      let k = args.iter().position(|&a| a == v).expect("the variable in the call");
      let mut pr = Prover::new(&mut lg);
      let r = pr.induct(&mut cx, goal, v, f, &args, k).unwrap();
      let p = match r {
        Ok(p) => p,
        Err(stuck) => panic!("{name} stuck at {}", lg.env.show(&cx, stuck)),
      };
      lg.env.add_thm(&format!("t_{}", mangle(name)), &mut cx, p, false).unwrap();
    }
    let dir = std::env::temp_dir().join(format!("provable-ind-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
  }

  #[test]
  fn induction_proves() {
    by_induction(
      "(defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
       (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
       (defthm app-nil-right ((xs (List Nat))) (= (app xs nil) xs))
       (defthm app-assoc ((xs (List Nat)) (ys (List Nat)) (zs (List Nat))) (= (app (app xs ys) zs) (app xs (app ys zs))))
       (defthm ln-app ((xs (List Nat)) (ys (List Nat))) (= (ln (app xs ys)) (+ (ln xs) (ln ys))))",
      &[("app-nil-right", "app", 0), ("app-assoc", "app", 0), ("ln-app", "app", 0)],
    );
  }

  #[test]
  fn closing_step_proves_by_unfolding() {
    closes(
      "(defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
       (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
       (defthm app-nil ((ys (List Nat))) (= (app nil ys) ys))
       (defthm app-cons ((h Nat) (t (List Nat)) (ys (List Nat))) (= (app (cons h t) ys) (cons h (app t ys))))
       (defthm ln-cons ((h Nat) (t (List Nat))) (= (ln (cons h t)) (+ 1 (ln t))))
       (defthm hyp-fact ((xs (List Nat)) (b Bool)) (implies b b))",
      &["app-nil", "app-cons", "ln-cons", "hyp-fact"],
    );
  }
}
