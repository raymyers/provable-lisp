//! `defthm`'s options and hints, parsed to data (ADR 0003; plan M1.2).
//!
//! ```lisp
//! (defthm name (params) body
//!   :hints (("Goal" :induct (f x) :use ((:instance thm (v term))))
//!           ("Subgoal *1/2" :expand ((f (cons a b)))))
//!   :rule-classes :rewrite          ; or :linear, nil, (:rewrite :linear)
//!   :otf-flg t)
//! ```
//!
//! Every malformed option or hint is an E020 error naming it, so a misspelt
//! key is never silently ignored.
//!
//! Theories (plan M1.6): the event `(in-theory X)` and the hint
//! `:in-theory X` change the set of disabled names ([`apply_theory`]). Of
//! ACL2's theory expressions only `(disable name ..)` and `(enable name ..)`
//! are supported (relative to the current theory); `(current-theory ..)`,
//! `(union-theories ..)`, `deftheory` and the like are E020 errors. A name is
//! a theorem (its rule) or a def (its unfolding); disabling a def keeps its
//! calls closed, except on constant arguments, which are still evaluated (as
//! ACL2's executable counterpart, which `(disable f)` leaves enabled).

use crate::syntax::{show, CanonError, Sexp};
use std::collections::BTreeSet;

/// What a `defthm` asks of the waterfall besides its statement.
#[derive(Clone, Debug)]
pub struct ThmSpec {
  pub hints: Vec<GoalHints>,
  /// Empty for `:rule-classes nil`: the theorem is no rule.
  pub rule_classes: Vec<RuleClass>,
  /// `:otf-flg t`: push subgoals from the start, rather than abandoning a
  /// split goal to induct on the original (M3.4).
  pub otf_flg: bool,
  /// The names disabled by the `in-theory` events before the theorem (its
  /// hints may change that for its own proof).
  pub disabled: BTreeSet<String>,
}

impl Default for ThmSpec {
  fn default() -> ThmSpec { ThmSpec { hints: vec![], rule_classes: vec![RuleClass::Rewrite], otf_flg: false, disabled: BTreeSet::new() } }
}

impl ThmSpec {
  /// The hints given for the goal named `goal` (ACL2 compares goal names
  /// ignoring case).
  pub fn for_goal(&self, goal: &str) -> impl Iterator<Item = &Hint> {
    self.hints.iter().filter(move |g| g.goal.eq_ignore_ascii_case(goal)).flat_map(|g| g.hints.iter())
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleClass {
  Rewrite,
  /// The conclusion, an inequality, is a fact of the arithmetic (`rules::linear_rule_of`).
  Linear,
}

/// The hints for one goal name.
#[derive(Clone, Debug)]
pub struct GoalHints {
  pub goal: String,
  pub hints: Vec<Hint>,
}

#[derive(Clone, Debug)]
pub enum Hint {
  /// `:induct (f x ..)` or `:induct x`.
  Induct(Sexp),
  /// `:use thm`, `:use (:instance thm (v term) ..)`, or a list of those.
  Use(Vec<Sexp>),
  /// `:in-theory (disable ..)` and the like: a theory expression.
  InTheory(Sexp),
  /// `:expand (f x)` or `:expand ((f x) (g y))`.
  Expand(Vec<Sexp>),
  /// `:cases (t1 t2 ..)`.
  Cases(Vec<Sexp>),
  /// `:do-not (generalize fertilize ..)`.
  DoNot(Vec<Sexp>),
  /// `:do-not-induct t`.
  DoNotInduct,
}

impl Hint {
  pub fn key(&self) -> &'static str {
    match self {
      Hint::Induct(_) => ":induct",
      Hint::Use(_) => ":use",
      Hint::InTheory(_) => ":in-theory",
      Hint::Expand(_) => ":expand",
      Hint::Cases(_) => ":cases",
      Hint::DoNot(_) => ":do-not",
      Hint::DoNotInduct => ":do-not-induct",
    }
  }
}

impl Hint {
  /// The hint as written: its key and value (`:induct (f x)`).
  pub fn sexp(&self) -> [Sexp; 2] {
    let v = match self {
      Hint::Induct(a) | Hint::InTheory(a) => a.clone(),
      Hint::Use(xs) | Hint::Expand(xs) | Hint::Cases(xs) | Hint::DoNot(xs) => Sexp::list(xs.clone()),
      Hint::DoNotInduct => Sexp::sym("t"),
    };
    [Sexp::sym(self.key()), v]
  }
}

pub const HINT_KEYS: &[&str] = &[":induct", ":use", ":in-theory", ":expand", ":cases", ":do-not", ":do-not-induct"];

/// Apply the theory expression `x` to the set of disabled names: `(disable
/// n ..)` adds the names, `(enable n ..)` removes them. Every name must be
/// `known` (a theorem or def defined before); anything else is an error message.
pub fn apply_theory(x: &Sexp, disabled: &mut BTreeSet<String>, known: impl Fn(&str) -> bool) -> Result<(), String> {
  let unsupported = || format!("unsupported theory expression {} (only (enable name ..) or (disable name ..))", show(x));
  let Some(l) = x.as_list() else { return Err(unsupported()) };
  let on = match l.first().and_then(Sexp::as_sym) {
    Some("enable") => true,
    Some("disable") => false,
    _ => return Err(unsupported()),
  };
  let mut names = vec![];
  for n in &l[1..] {
    let Some(n) = n.as_sym() else { return Err(format!("{}: expected a name, not {}", show(x), show(n))) };
    if !known(n) {
      return Err(format!("{n} is not a theorem or def defined before this point"));
    }
    names.push(n.to_string());
  }
  for n in names {
    if on {
      disabled.remove(&n);
    } else {
      disabled.insert(n);
    }
  }
  Ok(())
}

fn bad(name: &str, msg: String) -> CanonError { CanonError::new(name, "E020", format!("defthm {name}: {msg}")) }

/// `t` or `nil`.
fn flag(name: &str, key: &str, v: &Sexp) -> Result<bool, CanonError> {
  match v.as_sym() {
    Some("t") => Ok(true),
    Some("nil") => Ok(false),
    _ => Err(bad(name, format!("{key} takes t or nil, not {}", show(v))).about(v)),
  }
}

/// A term or a list of terms: a list whose head is a symbol (other than a
/// keyword) is one term, as in ACL2's `:expand`.
fn terms(v: &Sexp) -> Vec<Sexp> {
  match v.as_list() {
    Some(l) if l.first().and_then(Sexp::as_sym).is_some_and(|h| !h.starts_with(':')) => vec![v.clone()],
    Some(l) => l.to_vec(),
    None => vec![v.clone()],
  }
}

/// The options after a `defthm`'s body.
pub fn parse(name: &str, opts: &[Sexp]) -> Result<ThmSpec, CanonError> {
  let mut spec = ThmSpec::default();
  let mut seen: Vec<&str> = vec![];
  let mut i = 0;
  while i < opts.len() {
    let Some(key) = opts[i].as_sym().filter(|k| k.starts_with(':')) else {
      return Err(bad(name, format!("expected an option (:hints, :rule-classes, :otf-flg), not {}", show(&opts[i]))).about(&opts[i]));
    };
    let Some(v) = opts.get(i + 1) else { return Err(bad(name, format!("{key} has no value")).about(&opts[i])) };
    if seen.contains(&key) {
      return Err(bad(name, format!("{key} is given twice")).about(&opts[i]));
    }
    seen.push(key);
    match key {
      ":hints" => spec.hints = parse_hints(name, v)?,
      ":rule-classes" => spec.rule_classes = rule_classes(name, v)?,
      ":otf-flg" => spec.otf_flg = flag(name, key, v)?,
      _ => return Err(bad(name, format!("unknown option {key} (the options are :hints, :rule-classes, :otf-flg)")).with_extra(vec![Sexp::sym(":unknown"), Sexp::sym(key)]).about(&opts[i])),
    }
    i += 2;
  }
  Ok(spec)
}

fn rule_classes(name: &str, v: &Sexp) -> Result<Vec<RuleClass>, CanonError> {
  let one = |c: &Sexp| match c.as_sym() {
    Some(":rewrite") => Ok(RuleClass::Rewrite),
    Some(":linear") => Ok(RuleClass::Linear),
    _ => Err(bad(name, format!("unknown rule class {} (supported: :rewrite, :linear, or nil for none)", show(c))).about(c)),
  };
  if v.is_sym("nil") {
    return Ok(vec![]);
  }
  match v.as_list() {
    Some(l) => l.iter().map(one).collect(),
    None => Ok(vec![one(v)?]),
  }
}

fn parse_hints(name: &str, v: &Sexp) -> Result<Vec<GoalHints>, CanonError> {
  if v.is_sym("nil") {
    return Ok(vec![]);
  }
  let Some(l) = v.as_list() else { return Err(bad(name, format!(":hints takes a list of (\"Goal\" :key value ..), not {}", show(v))).about(v)) };
  let mut out: Vec<GoalHints> = vec![];
  for g in l {
    let Some(gl) = g.as_list() else { return Err(bad(name, format!("a hint is (\"Goal\" :key value ..), not {}", show(g))).about(g)) };
    let Some(Sexp::Str(goal)) = gl.first() else {
      return Err(bad(name, format!("a hint starts with a goal name in quotes, such as \"Goal\" or \"Subgoal *1/2\", not {}", gl.first().map_or("nothing".into(), show))).about(g));
    };
    if out.iter().any(|o| o.goal.eq_ignore_ascii_case(goal)) {
      return Err(bad(name, format!("hints for \"{goal}\" are given twice")).about(g));
    }
    let mut hints: Vec<Hint> = vec![];
    let mut j = 1;
    while j < gl.len() {
      let k = gl[j].as_sym().unwrap_or("");
      // (the reader gives `'x` as the symbol `'` and then x)
      let quoted = gl.get(j + 1).is_some_and(|v| v.is_sym("'"));
      let Some(val) = gl.get(j + 1 + quoted as usize) else { return Err(bad(name, format!("the hint {} on \"{goal}\" has no value", show(&gl[j]))).about(&gl[j])) };
      let val = &if quoted { Sexp::list(vec![Sexp::sym("quote"), val.clone()]) } else { val.clone() };
      let j0 = j;
      j += quoted as usize;
      let h = match k {
        ":induct" => Hint::Induct(val.clone()),
        ":use" => Hint::Use(match val.as_list() {
          Some(l) if l.first().is_some_and(|h| h.is_sym(":instance")) => vec![val.clone()],
          Some(l) => l.to_vec(),
          None => vec![val.clone()],
        }),
        ":in-theory" => Hint::InTheory(val.clone()),
        ":expand" => Hint::Expand(terms(val)),
        ":cases" => match val.as_list() {
          Some(l) if !l.is_empty() => Hint::Cases(l.to_vec()),
          _ => return Err(bad(name, format!(":cases takes a list of terms, not {}", show(val))).about(&gl[j0])),
        },
        ":do-not" => Hint::DoNot(match val.as_list() {
          Some(l) if l.first().is_some_and(|h| h.is_sym("quote")) => l[1..].iter().flat_map(|x| x.as_list().map_or(vec![x.clone()], |l| l.to_vec())).collect(),
          Some(l) => l.to_vec(),
          None => vec![val.clone()],
        }),
        ":do-not-induct" => {
          if !flag(name, k, val)? {
            j += 2;
            continue;
          }
          Hint::DoNotInduct
        }
        _ => {
          return Err(bad(name, format!("unknown hint {} on \"{goal}\" (the hints are {})", show(&gl[j0]), HINT_KEYS.join(", "))).with_extra(vec![Sexp::sym(":unknown"), gl[j0].clone()]).about(&gl[j0]));
        }
      };
      if hints.iter().any(|x| x.key() == h.key()) {
        return Err(bad(name, format!("the hint {k} on \"{goal}\" is given twice")).about(&gl[j0]));
      }
      hints.push(h);
      j += 2;
    }
    out.push(GoalHints { goal: goal.to_string(), hints });
  }
  Ok(out)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::syntax::read;

  fn opts(s: &str) -> Vec<Sexp> { read(s, "t").unwrap() }

  #[test]
  fn theories() {
    let known = |n: &str| ["f", "g", "thm"].contains(&n);
    let mut d = BTreeSet::new();
    apply_theory(&opts("(disable f thm)")[0], &mut d, known).unwrap();
    apply_theory(&opts("(enable f)")[0], &mut d, known).unwrap();
    assert_eq!(d.into_iter().collect::<Vec<_>>(), vec!["thm".to_string()]);
    let mut d = BTreeSet::new();
    assert!(apply_theory(&opts("(disable f h)")[0], &mut d, known).unwrap_err().contains("h is not a theorem or def"));
    assert!(d.is_empty(), "an error changes nothing");
    assert!(apply_theory(&opts("(current-theory :here)")[0], &mut d, known).is_err());
    assert!(apply_theory(&opts("f")[0], &mut d, known).is_err());
  }

  #[test]
  fn full_form() {
    let s = parse("p", &opts(r#":hints (("Goal" :induct (app xs ys) :use ((:instance q (x (cdr y))) r)) ("subgoal *1/2" :expand (f x) :do-not '(generalize))) :rule-classes (:rewrite) :otf-flg t"#)).unwrap();
    assert!(s.otf_flg);
    assert_eq!(s.rule_classes, vec![RuleClass::Rewrite]);
    assert_eq!(s.hints.len(), 2);
    let g: Vec<_> = s.for_goal("goal").collect();
    assert!(matches!(g[0], Hint::Induct(_)));
    assert!(matches!(g[1], Hint::Use(u) if u.len() == 2));
    let g: Vec<_> = s.for_goal("Subgoal *1/2").collect();
    assert!(matches!(g[0], Hint::Expand(e) if e.len() == 1));
    assert!(matches!(g[1], Hint::DoNot(d) if d.len() == 1 && d[0].is_sym("generalize")));
  }

  #[test]
  fn defaults_and_nil() {
    let s = parse("p", &[]).unwrap();
    assert_eq!(s.rule_classes, vec![RuleClass::Rewrite]);
    assert!(parse("p", &opts(":rule-classes nil")).unwrap().rule_classes.is_empty());
    assert_eq!(parse("p", &opts(":rule-classes (:rewrite :linear)")).unwrap().rule_classes, vec![RuleClass::Rewrite, RuleClass::Linear]);
    assert!(parse("p", &opts(":hints nil")).unwrap().hints.is_empty());
  }

  #[test]
  fn errors() {
    for (src, says) in [
      (":hint nil", "unknown option :hint"),
      (r#":hints (("Goal" :indcut x))"#, "unknown hint :indcut"),
      (":hints ((Goal :induct x))", "goal name in quotes"),
      (":hints 3", ":hints takes a list"),
      (":rule-classes :forward-chaining", "unknown rule class"),
      (":otf-flg yes", "t or nil"),
      (":otf-flg t :otf-flg nil", "given twice"),
      (r#":hints (("Goal" :induct x :induct y))"#, "given twice"),
      (":otf-flg", "has no value"),
    ] {
      let e = parse("p", &opts(src)).unwrap_err();
      assert_eq!(e.code, "E020", "{src}");
      assert!(e.message.contains(says), "{src}: {}", e.message);
    }
  }
}
