//! The rule base (ADR 0003 decision 3, plan section 3.3).
//!
//! - A [`Rule`] is made from a proved theorem by [`rule_of`]: an equation
//!   rewrites its left side to its right side, except that `(= x term)`, `x` a
//!   variable or a value ([`is_value`]: a constant, as `zero` or `(list 1)`),
//!   rewrites the term to `x` (ACL2 refuses a rule that rewrites a constant;
//!   one would rewrite every occurrence of it, and loop with the term's own
//!   evaluation back to it); `(not P)` rewrites `P` to `NIL`; any
//!   other conclusion proves that term. Two classes: `:rewrite`, the global
//!   rules below, and `:type-prescription`, the type lemmas of defs
//!   (`(IMPLIES (p1 x1) .. (p (f x1 ..)))`, proved by the typing walk,
//!   `typing.rs`, M2). The latter are the same `Rule`s, kept apart in
//!   `Prover::type_rules`: always tried, while relieving a condition too, and
//!   not disabled with their def (ACL2's `(disable f)` leaves
//!   `(:type-prescription f)` enabled).
//! - The [`RuleBase`] holds the global rules (every proved `defthm` that is not
//!   `:rule-classes nil`). The enabled set is per theorem: the names disabled
//!   by the `in-theory` events before it (`ThmSpec::disabled`), changed by its
//!   `:in-theory` hint (`hints::apply_theory`).
//! - A `:linear` rule ([`linear_rule_of`]) is an inequality the arithmetic
//!   uses as a fact at the goal's terms that match its triggers (ACL2's
//!   `:rule-classes :linear`); it rewrites nothing.
//! - A [`RuleSet`] is the rules one proof uses, indexed by the head symbol of
//!   the left side (or of the conclusion, for a rule that is no equation).
//! - A *permutative* rule (its sides are the same term up to a renaming of the
//!   variables, as commutativity) would loop; it applies only when it makes the
//!   term smaller in the fixed total order [`term_lt`] (ACL2's loop-stopper and
//!   `term-order`).
//! - [`nonrec_defs_in_lhs`]: the non-recursive defs a rule's left side calls
//!   below its head. They open before the rule is tried there, so the rule may
//!   never fire (ACL2's "[Non-rec]" warning, W002); the old proof layer holds
//!   them closed instead (`Prover::set_rules`).

use crate::kernel::{Ctx, Env, Node, Tmpl, E};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};

/// A theorem `holds (IMPLIES h1 .. (IMPLIES hn c))` as a rule: when `c` is
/// `(EQUAL l r)`, it rewrites `l` to `r`; when `c` is `(NOT p)`, `p` to `NIL`;
/// otherwise it proves a test `c`.
#[derive(Clone, Debug)]
pub struct Rule {
  pub thm: u32,
  pub hyps: Vec<Tmpl>,
  pub concl: Tmpl,
  /// The rewrite `l = r`, for an equation.
  pub eq: Option<(Tmpl, Tmpl)>,
  /// The property it came from (for reports).
  pub name: String,
  /// `l` and `r` are variants (the same up to renaming the variables): the
  /// rewrite applies only when it makes the term smaller ([`term_lt`]).
  pub perm: bool,
  /// The theorem is `(= x term)` with `x` a variable: `eq` is `term = x`, the
  /// theorem's equation turned round (a term rewrites to a variable, never a
  /// variable into a term).
  pub flip: bool,
  /// The theorem is `(not P)`: `eq` is `P = NIL` (ACL2 rewrites `P` to false).
  pub neg: bool,
  /// Per hypothesis: it is the type of a variable ([`is_type_hyp`]), which
  /// the type lemmas relieve, without the cited rules (no backchaining, R2).
  pub type_hyps: Vec<bool>,
  /// A `:linear` rule ([`linear_rule_of`]): no rewrite (it is not indexed),
  /// but a fact of the arithmetic at each atom matching one of `triggers`.
  pub linear: bool,
  /// The terms of a `:linear` rule's inequality that mention every variable.
  pub triggers: Vec<Tmpl>,
}

impl Rule {
  /// The pattern the rule matches: the left side of an equation, else the conclusion.
  pub fn key(&self) -> &Tmpl { self.eq.as_ref().map_or(&self.concl, |e| &e.0) }
}

fn tmpl_vars(t: &Tmpl, out: &mut Vec<u32>) {
  match t {
    Tmpl::Var(i) => {
      if !out.contains(i) {
        out.push(*i)
      }
    }
    Tmpl::Dummy(..) => {}
    Tmpl::App(_, xs) => xs.iter().for_each(|x| tmpl_vars(x, out)),
  }
}

/// The rule of theorem `thm`, or None if it is not of that form or a
/// variable is bound neither by its pattern nor by a hypothesis (R3: a
/// variable only a hypothesis mentions is bound when the rule is applied, by
/// matching that hypothesis against the context's facts).
pub fn rule_of(env: &Env, thm: u32, name: &str) -> Option<Rule> { rule_parts(env, thm, name).filter(|(_, free)| free.is_empty()).map(|(r, _)| r) }

/// The variables of theorem `thm` (by name) that neither its rule's pattern
/// nor a hypothesis (other than the variable's type) can bind, when its
/// conclusion has a rule's form: the reason it is no rule (W003).
pub fn unbound_vars(env: &Env, thm: u32) -> Vec<String> {
  let th = &env.thms[thm as usize];
  rule_parts(env, thm, "").map_or(vec![], |(_, free)| free.into_iter().map(|i| th.var_names[i as usize].clone()).collect())
}

/// The hypotheses and conclusion of theorem `thm`, `holds (IMPLIES h1 .. c)`.
fn hyps_concl(env: &Env, thm: u32) -> Option<(Vec<Tmpl>, Tmpl)> {
  let th = &env.thms[thm as usize];
  let Tmpl::App(h, xs) = &th.concl else { return None };
  if *h != env.term_id("holds") {
    return None;
  }
  let imp = env.term_id("IMPLIES");
  let mut hyps = vec![];
  let mut c = xs[0].clone();
  while let Tmpl::App(t, ys) = &c {
    if *t != imp {
      break;
    }
    hyps.push(ys[0].clone());
    let next = ys[1].clone();
    c = next;
  }
  Some((hyps, c))
}

/// The two variables (by name) a theorem `(= x y)` equates. Such a theorem
/// is no rule: it would rewrite a variable (ACL2 refuses it), and proving
/// `(= x y)` true would fire on every equation (W003).
pub fn equated_vars(env: &Env, thm: u32) -> Option<[String; 2]> {
  let (_, c) = hyps_concl(env, thm)?;
  match &c {
    Tmpl::App(t, ys) if *t == env.term_id("EQUAL") => match (&ys[0], &ys[1]) {
      (Tmpl::Var(a), Tmpl::Var(b)) => {
        let names = &env.thms[thm as usize].var_names;
        Some([names[*a as usize].clone(), names[*b as usize].clone()])
      }
      _ => None,
    },
    _ => None,
  }
}

/// Whether `t` is a value: built of conses, numerals and constants (`NIL`,
/// `T`, constructor tags, string literals) only, ACL2's quoted constants.
pub fn is_value(env: &Env, t: &Tmpl) -> bool {
  let Tmpl::App(h, xs) = t else { return false };
  let n = env.terms[*h as usize].name.as_str();
  match n {
    "CONS" | "BINARY_PLUS" | "UNARY_MINUS" => xs.iter().all(|x| is_value(env, x)),
    "ZERO" | "ONE" | "NIL" | "T" => xs.is_empty(),
    _ => xs.is_empty() && (n.starts_with("Q_") || crate::logic::is_lit_name(n)),
  }
}

/// Whether theorem `thm`'s conclusion equates two values, or is a value: no
/// rule, since it could only rewrite a constant (W003).
pub fn constant_concl(env: &Env, thm: u32) -> bool {
  let Some((_, c)) = hyps_concl(env, thm) else { return false };
  match &c {
    Tmpl::App(t, ys) if *t == env.term_id("EQUAL") => is_value(env, &ys[0]) && is_value(env, &ys[1]),
    _ => is_value(env, &c),
  }
}

/// What a side of an equation is, for [`orient`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
  /// A value ([`is_value`]): never rewritten.
  Value,
  Var,
  Term,
}

/// The direction an equation `(= a b)` rewrites in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Orient {
  /// a to b, as written.
  Forward,
  /// b to a.
  Backward,
  /// It rewrites nothing.
  Neither,
}

/// The one place an equation `(= a b)` is given its direction: a theorem's,
/// as a rule (`rule`), and a hypothesis's, as an equation of the context.
/// `a_in_b`: b contains a and is not a.
///
/// - Nothing rewrites a value, so `(= c t)` rewrites t to c.
/// - `(= t (f t))` rewrites `(f t)` to its part t: the other way round it
///   would apply to its own result (H3).
/// - A rule's left side is matched, so it is no variable: `(= x (f x))`
///   rewrites `(f x)` to x, and `(= x y)` is no rule (H22). A hypothesis
///   `(= x t)` substitutes t for x.
/// - Otherwise left to right, as written.
pub fn orient(a: Side, b: Side, a_in_b: bool, rule: bool) -> Orient {
  use Side::*;
  match (a, b) {
    // (a rule between values rewrites nothing; as a hypothesis the two are
    // compared part by part, for the contradiction)
    (Value, Value) if rule => Orient::Neither,
    (Value, Value) => Orient::Forward,
    (Var, Var) if rule => Orient::Neither,
    (Var, Value) if rule => Orient::Neither,
    // (as a rule its left side is the value, and the variable is reported unbound)
    (Value, Var) if rule => Orient::Forward,
    (Value, _) => Orient::Backward,
    _ if a_in_b => Orient::Backward,
    (Var, Term) if rule => Orient::Backward,
    _ => Orient::Forward,
  }
}

/// [`Side`] of a rule's template.
fn side_of(env: &Env, t: &Tmpl) -> Side {
  match t {
    _ if is_value(env, t) => Side::Value,
    Tmpl::App(..) => Side::Term,
    _ => Side::Var,
  }
}

fn tmpl_contains(t: &Tmpl, x: &Tmpl) -> bool { t == x || matches!(t, Tmpl::App(_, ys) if ys.iter().any(|y| tmpl_contains(y, x))) }

/// The rule of `thm` and the variables its pattern leaves unbound.
fn rule_parts(env: &Env, thm: u32, name: &str) -> Option<(Rule, Vec<u32>)> {
  let th = &env.thms[thm as usize];
  let (hyps, c) = hyps_concl(env, thm)?;
  if equated_vars(env, thm).is_some() {
    return None;
  }
  if constant_concl(env, thm) {
    return None;
  }
  let (eq, flip, neg) = match &c {
    Tmpl::App(t, ys) if *t == env.term_id("EQUAL") => {
      let a_in_b = ys[0] != ys[1] && tmpl_contains(&ys[1], &ys[0]);
      match orient(side_of(env, &ys[0]), side_of(env, &ys[1]), a_in_b, true) {
        Orient::Forward => (Some((ys[0].clone(), ys[1].clone())), false, false),
        Orient::Backward => (Some((ys[1].clone(), ys[0].clone())), true, false),
        Orient::Neither => (None, false, false),
      }
    }
    Tmpl::App(t, ys) if *t == env.term_id("NOT") && matches!(ys[0], Tmpl::App(..)) && !is_value(env, &ys[0]) => (Some((ys[0].clone(), Tmpl::App(env.term_id("NIL"), vec![].into()))), false, true),
    _ => (None, false, false),
  };
  let key = eq.as_ref().map_or(&c, |e| &e.0);
  if !matches!(key, Tmpl::App(..)) {
    return None;
  }
  let mut vs = vec![];
  tmpl_vars(key, &mut vs);
  let type_hyps: Vec<bool> = hyps.iter().map(|h| is_type_hyp(env, h)).collect();
  // (a variable a hypothesis mentions is bound by matching it against the
  // facts, R3; one only its type mentions, or only the right side, is not)
  let mut hvs = vec![];
  hyps.iter().zip(&type_hyps).filter(|(_, ty)| !**ty).for_each(|(h, _)| tmpl_vars(h, &mut hvs));
  // (the bound variables of interface laws, hypotheses of a generic theorem, are bound by matching them)
  let free: Vec<u32> = (0..th.args.len() as u32).filter(|&i| !vs.contains(&i) && !hvs.contains(&i) && !th.args[i as usize].bound).collect();
  let perm = eq.as_ref().is_some_and(|(l, r)| variant(l, r));
  Some((Rule { thm, hyps, concl: c, eq, name: name.into(), perm, flip, neg, type_hyps, linear: false, triggers: vec![] }, free))
}

/// A hypothesis that is a variable's declared type (`Logic::type_hyp`):
/// `(p_T v)`, `(INTEGERP v)`, `(BOOLEANP v)`, `(STRINGP v)`, or Nat's
/// `(AND (INTEGERP v) (NOT (LT v ZERO)))`.
pub fn is_type_hyp(env: &Env, h: &Tmpl) -> bool {
  let name = |t: u32| env.terms[t as usize].name.as_str();
  match h {
    Tmpl::App(t, xs) if xs.len() == 1 && matches!(xs[0], Tmpl::Var(_)) => {
      let n = name(*t);
      n.starts_with("p_") || ["INTEGERP", "BOOLEANP", "STRINGP"].contains(&n)
    }
    Tmpl::App(t, xs) if name(*t) == "AND" && xs.len() == 2 => match (&xs[0], &xs[1]) {
      (Tmpl::App(i, a), Tmpl::App(n, b)) if name(*i) == "INTEGERP" && name(*n) == "NOT" && matches!(a[0], Tmpl::Var(_)) => {
        matches!(&b[0], Tmpl::App(lt, c) if name(*lt) == "LT" && c.len() == 2 && c[0] == a[0] && matches!(&c[1], Tmpl::App(z, _) if name(*z) == "ZERO"))
      }
      _ => false,
    },
    _ => false,
  }
}

/// The `:linear` rule of theorem `thm` (ACL2's `:rule-classes :linear`): its
/// conclusion an inequality `(< a b)` or `(not (< a b))` (`<=`, `>`, `>=`),
/// or an equation `(= a b)` (two inequalities, as in ACL2), its triggers the atoms of `a` and `b` as the arithmetic sees them (the
/// parts of sums and negations, numerals left out) that mention every
/// variable. Err with the reason it is none.
pub fn linear_rule_of(env: &Env, thm: u32, name: &str) -> Result<Rule, String> {
  let th = &env.thms[thm as usize];
  let Some((hyps, c)) = hyps_concl(env, thm) else { return Err("the conclusion is no inequality".into()) };
  let (lt, not, equal) = (env.term_id("LT"), env.term_id("NOT"), env.term_id("EQUAL"));
  let sides = match &c {
    Tmpl::App(h, xs) if *h == lt || *h == equal => [xs[0].clone(), xs[1].clone()],
    Tmpl::App(h, xs) if *h == not => match &xs[0] {
      Tmpl::App(h2, ys) if *h2 == lt => [ys[0].clone(), ys[1].clone()],
      _ => return Err("the conclusion is no inequality".into()),
    },
    _ => return Err("the conclusion is no inequality".into()),
  };
  fn atoms(env: &Env, t: &Tmpl, out: &mut Vec<Tmpl>) {
    if let Tmpl::App(h, xs) = t {
      match env.terms[*h as usize].name.as_str() {
        "BINARY_PLUS" => xs.iter().for_each(|x| atoms(env, x, out)),
        "UNARY_MINUS" | "FIX" => atoms(env, &xs[0], out),
        "ZERO" | "ONE" => {}
        _ => out.push(t.clone()),
      }
    } else {
      out.push(t.clone());
    }
  }
  let mut all = vec![];
  sides.iter().for_each(|s| atoms(env, s, &mut all));
  let wanted: Vec<u32> = (0..th.args.len() as u32).filter(|&i| !th.args[i as usize].bound).collect();
  let triggers: Vec<Tmpl> = all
    .into_iter()
    .filter(|t| matches!(t, Tmpl::App(..)))
    .filter(|t| {
      let mut vs = vec![];
      tmpl_vars(t, &mut vs);
      wanted.iter().all(|i| vs.contains(i))
    })
    .collect();
  let type_hyps: Vec<bool> = hyps.iter().map(|h| is_type_hyp(env, h)).collect();
  if triggers.is_empty() {
    return Err("no term of the inequality mentions every variable".into());
  }
  Ok(Rule { thm, hyps, concl: c, eq: None, name: name.into(), perm: false, flip: false, neg: false, type_hyps, linear: true, triggers })
}

/// `a` and `b` are the same template up to a one-to-one renaming of variables.
pub fn variant(a: &Tmpl, b: &Tmpl) -> bool {
  fn go(a: &Tmpl, b: &Tmpl, fw: &mut HashMap<u32, u32>, bw: &mut HashMap<u32, u32>) -> bool {
    match (a, b) {
      (Tmpl::Var(x), Tmpl::Var(y)) => *fw.entry(*x).or_insert(*y) == *y && *bw.entry(*y).or_insert(*x) == *x,
      (Tmpl::Dummy(x, s), Tmpl::Dummy(y, t)) => x == y && s == t,
      (Tmpl::App(f, xs), Tmpl::App(g, ys)) => f == g && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| go(x, y, fw, bw)),
      _ => false,
    }
  }
  go(a, b, &mut HashMap::new(), &mut HashMap::new())
}

/// The fixed total order on terms of the loop-stopper (after ACL2's
/// `term-order`): fewer variable occurrences first, then fewer function
/// applications, then lexicographically (variables by index before dummies
/// before applications; applications by head symbol, then arguments left to right).
pub fn term_cmp(cx: &Ctx, a: E, b: E) -> Ordering {
  fn counts(cx: &Ctx, e: E, memo: &mut HashMap<E, (u64, u64)>) -> (u64, u64) {
    if let Some(&c) = memo.get(&e) {
      return c;
    }
    let c = match cx.node(e) {
      Node::Var(_) => (1, 0),
      Node::Dummy(..) => (0, 0),
      Node::App(_, xs) => xs.iter().fold((0u64, 1u64), |(v, f), &x| {
        let (v2, f2) = counts(cx, x, memo);
        (v.saturating_add(v2), f.saturating_add(f2))
      }),
    };
    memo.insert(e, c);
    c
  }
  fn lex(cx: &Ctx, a: E, b: E) -> Ordering {
    if a == b {
      return Ordering::Equal;
    }
    match (cx.node(a), cx.node(b)) {
      (Node::Var(x), Node::Var(y)) => x.cmp(y),
      (Node::Var(_), _) => Ordering::Less,
      (_, Node::Var(_)) => Ordering::Greater,
      (Node::Dummy(x, s), Node::Dummy(y, t)) => (x, s).cmp(&(y, t)),
      (Node::Dummy(..), _) => Ordering::Less,
      (_, Node::Dummy(..)) => Ordering::Greater,
      (Node::App(f, xs), Node::App(g, ys)) => f.cmp(g).then(xs.len().cmp(&ys.len())).then_with(|| xs.iter().zip(ys.iter()).map(|(&x, &y)| lex(cx, x, y)).find(|o| o.is_ne()).unwrap_or(Ordering::Equal)),
    }
  }
  let mut memo = HashMap::new();
  counts(cx, a, &mut memo).cmp(&counts(cx, b, &mut memo)).then_with(|| lex(cx, a, b))
}

/// `a` comes before `b` in the loop-stopper's order.
pub fn term_lt(cx: &Ctx, a: E, b: E) -> bool { term_cmp(cx, a, b) == Ordering::Less }

/// The non-recursive defs (`c_` terms with a definition, not in `rec`) called
/// below the head of the rule's left side (for a rule that is no equation,
/// below the atoms of its conclusion: its connectives are transparent), in
/// order of first occurrence.
pub fn nonrec_defs_in_lhs(env: &Env, r: &Rule, rec: impl Fn(u32) -> bool) -> Vec<u32> {
  fn go(env: &Env, t: &Tmpl, top: bool, rec: &dyn Fn(u32) -> bool, out: &mut Vec<u32>) {
    if let Tmpl::App(h, xs) = t {
      let tm = &env.terms[*h as usize];
      if top && ["OR", "AND", "NOT", "IMPLIES", "IF"].contains(&tm.name.as_str()) {
        xs.iter().for_each(|x| go(env, x, true, rec, out));
        return;
      }
      if !top && tm.def.is_some() && tm.name.starts_with("c_") && !rec(*h) && !out.contains(h) {
        out.push(*h);
      }
      xs.iter().for_each(|x| go(env, x, false, rec, out));
    }
  }
  let mut out = vec![];
  go(env, r.key(), true, &rec, &mut out);
  out
}

/// The global rules.
#[derive(Clone, Default)]
pub struct RuleBase {
  rules: Vec<Rule>,
}

impl RuleBase {
  pub fn add(&mut self, r: Rule) { self.rules.push(r); }

  /// The rules not `disabled` (by name), newest first: the order they are
  /// tried in at a term, as ACL2 tries the most recent rule first.
  pub fn enabled_rules(&self, disabled: &BTreeSet<String>) -> Vec<Rule> { self.rules.iter().rev().filter(|r| !disabled.contains(&r.name)).cloned().collect() }
}

/// The rules of one proof, indexed by the head symbol of [`Rule::key`].
#[derive(Clone, Default, Debug)]
pub struct RuleSet {
  all: Vec<Rule>,
  by_head: HashMap<u32, Vec<usize>>,
}

impl RuleSet {
  /// The rules whose pattern has head `h`, in order.
  pub fn with_head(&self, h: u32) -> impl Iterator<Item = &Rule> + '_ { self.by_head.get(&h).into_iter().flatten().map(|&i| &self.all[i]) }
}

impl From<Vec<Rule>> for RuleSet {
  fn from(all: Vec<Rule>) -> RuleSet {
    let mut by_head: HashMap<u32, Vec<usize>> = HashMap::new();
    for (i, r) in all.iter().enumerate() {
      // (a :linear rule rewrites nothing: the arithmetic reads it, `Rule::triggers`)
      if r.linear {
        continue;
      }
      if let Tmpl::App(h, _) = r.key() {
        by_head.entry(*h).or_default().push(i);
      }
    }
    RuleSet { all, by_head }
  }
}

impl std::ops::Deref for RuleSet {
  type Target = [Rule];
  fn deref(&self) -> &[Rule] { &self.all }
}

#[cfg(test)]
mod tests {
  use super::variant;
  use crate::kernel::Tmpl;

  fn app(h: u32, xs: Vec<Tmpl>) -> Tmpl { Tmpl::App(h, xs.into()) }

  #[test]
  fn orientation() {
    use super::{orient, Orient::*, Side::*};
    // a value is never the side rewritten
    assert_eq!(orient(Value, Term, false, true), Backward);
    assert_eq!(orient(Value, Term, false, false), Backward);
    assert_eq!(orient(Value, Var, false, false), Backward);
    assert_eq!(orient(Term, Value, false, false), Forward);
    // a term goes to its part, never the part to the term
    assert_eq!(orient(Var, Term, true, false), Backward);
    assert_eq!(orient(Term, Term, true, true), Backward);
    // a rule's left side is no variable; a hypothesis substitutes for one
    assert_eq!(orient(Var, Term, false, true), Backward);
    assert_eq!(orient(Var, Term, false, false), Forward);
    assert_eq!(orient(Var, Var, false, true), Neither);
    assert_eq!(orient(Value, Value, false, true), Neither);
    assert_eq!(orient(Term, Term, false, true), Forward);
  }

  #[test]
  fn permutative_sides() {
    let (f, g, v) = (1, 2, Tmpl::Var);
    // (f a b) = (f b a): commutativity
    assert!(variant(&app(f, vec![v(0), v(1)]), &app(f, vec![v(1), v(0)])));
    // (f a (f b c)) = (f b (f a c)): left commutativity
    assert!(variant(&app(f, vec![v(0), app(f, vec![v(1), v(2)])]), &app(f, vec![v(1), app(f, vec![v(0), v(2)])])));
    // (f (f a b) c) = (f a (f b c)): associativity is not
    assert!(!variant(&app(f, vec![app(f, vec![v(0), v(1)]), v(2)]), &app(f, vec![v(0), app(f, vec![v(1), v(2)])])));
    // (f (g a)) = (g (f a)): the same symbols, but not a variant (p12, p41)
    assert!(!variant(&app(f, vec![app(g, vec![v(0)])]), &app(g, vec![app(f, vec![v(0)])])));
    // (f a a) = (f a b): not one-to-one
    assert!(!variant(&app(f, vec![v(0), v(0)]), &app(f, vec![v(0), v(1)])));
  }
}
