//! Proof helpers over the kernel: reflexivity, congruence, and the common
//! propositional steps, all in "deduction form" `G -> ...` for a context `G`.

use crate::kernel::{Ctx, Env, KResult, KernelError, Node, E, P};
use std::collections::HashMap;

/// `G -> a = a` (objects), `G -> (a <-> a)` (formulas) or `G -> f == f` (functions).
pub fn refl(env: &Env, cx: &mut Ctx, g: E, a: E) -> KResult<P> {
  let s = cx.sort(a);
  if s == env.sort_id("obj") {
    env.use_thm(cx, "eqidd", &[], &[("G", g), ("a", a)], None)
  } else if s == env.sort_id("wff") {
    env.use_thm(cx, "biidd", &[], &[("a", g), ("b", a)], None)
  } else {
    env.use_thm(cx, "feqidd", &[], &[("G", g), ("f", a)], None)
  }
}

/// The congruence lemma of a term: `<name>eqd`, or the propositional ones.
fn eqd_lemma(name: &str) -> String {
  match name {
    "im" => "imeqd".into(),
    "an" => "aneqd".into(),
    "not" => "noteqd".into(),
    "iff" => "bieqd".into(),
    "eq" => "eqeqd".into(),
    "ne" => "neeqd".into(),
    n => format!("{n}eqd"),
  }
}

/// Rewrite the subterms of `e` found in `rw` (each with its proof `G -> x = y`)
/// and prove `G -> e = e'` (or `<->` for formulas) by congruence. None when
/// nothing changes.
pub fn congr(env: &Env, cx: &mut Ctx, g: E, e: E, rw: &HashMap<E, (E, P)>) -> KResult<Option<(E, P)>> {
  if let Some(&r) = rw.get(&e) {
    return Ok(Some(r));
  }
  let Node::App(t, args) = cx.node(e).clone() else { return Ok(None) };
  if args.is_empty() {
    return Ok(None);
  }
  let term = &env.terms[t as usize];
  if term.name == "al" {
    // A. x body: congruence under the binder (G and the rewrites do not mention x)
    let Some((b2, p)) = congr(env, cx, g, args[1], rw)? else { return Ok(None) };
    let e2 = cx.app(env, t, &[args[0], b2])?;
    let pf = env.use_thm(cx, "aleqd", &[p], &[("x", args[0])], None)?;
    return Ok(Some((e2, pf)));
  }
  if term.args.iter().any(|a| a.bound) {
    return Ok(None); // (other binders: not needed by the encoding)
  }
  let mut subs = vec![];
  let mut any = false;
  for &a in args.iter() {
    let r = congr(env, cx, g, a, rw)?;
    any |= r.is_some();
    subs.push(r);
  }
  if !any {
    return Ok(None);
  }
  Ok(Some(cong_app(env, cx, g, t, &args, &subs)?))
}

/// `G -> t(args) = t(args')` from the rewrites of the arguments (None: the
/// argument stays). `fun` arguments stay: `app`'s function by `appeq_r`, and
/// a def's function parameters (`f1` ..) are variables of its `eqd` lemma.
pub fn cong_app(env: &Env, cx: &mut Ctx, g: E, t: u32, args: &[E], subs: &[Option<(E, P)>]) -> KResult<(E, P)> {
  let fun = env.sort_id("fun");
  let name = env.terms[t as usize].name.clone();
  if name == "app" {
    let (b, p) = match subs[1] {
      Some(r) => r,
      None => (args[1], refl(env, cx, g, args[1])?),
    };
    let e2 = cx.app(env, t, &[args[0], b])?;
    let pf = env.use_thm(cx, "appeq_r", &[p], &[("f", args[0])], None)?;
    return Ok((e2, pf));
  }
  let mut hyps = vec![];
  let mut to = vec![];
  let mut funs: Vec<(String, E)> = vec![];
  for (i, &a) in args.iter().enumerate() {
    if cx.sort(a) == fun {
      funs.push((format!("f{}", funs.len() + 1), a));
      to.push(a);
      continue;
    }
    match subs[i] {
      Some((y, p)) => {
        hyps.push(p);
        to.push(y);
      }
      None => {
        hyps.push(refl(env, cx, g, a)?);
        to.push(a);
      }
    }
  }
  let lemma = eqd_lemma(&name);
  if !env.has_thm(&lemma) {
    return Err(KernelError(format!("no congruence lemma {lemma}")));
  }
  let e2 = cx.app(env, t, &to)?;
  let sub: Vec<(&str, E)> = funs.iter().map(|(n, e)| (n.as_str(), *e)).collect();
  let pf = env.use_thm(cx, &lemma, &hyps, &sub, None)?;
  Ok((e2, pf))
}

/// `a /\ b`, `holds a`, `~ a` and `G -> x` as expressions.
pub fn an(env: &Env, cx: &mut Ctx, a: E, b: E) -> KResult<E> { cx.app_n(env, "an", &[a, b]) }
pub fn holds(env: &Env, cx: &mut Ctx, a: E) -> KResult<E> { cx.app_n(env, "holds", &[a]) }
pub fn not(env: &Env, cx: &mut Ctx, a: E) -> KResult<E> { cx.app_n(env, "not", &[a]) }
pub fn im(env: &Env, cx: &mut Ctx, a: E, b: E) -> KResult<E> { cx.app_n(env, "im", &[a, b]) }
pub fn eq(env: &Env, cx: &mut Ctx, a: E, b: E) -> KResult<E> { cx.app_n(env, "eq", &[a, b]) }

/// `G -> b` from a closed proof of `b`.
pub fn a1i(env: &Env, cx: &mut Ctx, p: P, g: E) -> KResult<P> { env.use_thm(cx, "a1i", &[p], &[("a", g)], None) }

/// `G -> a = c` from `G -> a = b` and `G -> b = c`, where either may be absent (identity).
pub fn eqtrd(env: &Env, cx: &mut Ctx, p: Option<P>, q: Option<P>) -> KResult<Option<P>> {
  Ok(match (p, q) {
    (Some(p), Some(q)) => Some(env.use_thm(cx, "eqtrd", &[p, q], &[], None)?),
    (p, None) => p,
    (None, q) => q,
  })
}

/// A hypothesis context: the formula `G` and facts with proofs of `G -> fact`.
#[derive(Clone)]
pub struct Context {
  pub g: E,
  pub facts: Vec<(E, P)>,
  /// A fact `holds NIL` is among the facts: the context is contradictory,
  /// and nothing is simplified under it (the case closes by contradiction).
  pub absurd: bool,
}

impl Context {
  /// The context of a single hypothesis `h`.
  pub fn of(env: &Env, cx: &mut Ctx, h: E) -> KResult<Context> {
    let p = env.use_thm(cx, "id", &[], &[("a", h)], None)?;
    Ok(Context { g: h, facts: vec![(h, p)], absurd: false })
  }

  /// The context with `f` assumed too: `G /\ f`, its facts weakened.
  pub fn extend(&self, env: &Env, cx: &mut Ctx, f: E) -> KResult<Context> {
    let g = an(env, cx, self.g, f)?;
    let mut facts = vec![];
    for &(c, p) in &self.facts {
      facts.push((c, env.use_thm(cx, "anwl", &[p], &[("b", f)], None)?));
    }
    facts.push((f, env.use_thm(cx, "anr", &[], &[("a", self.g), ("b", f)], None)?));
    Ok(Context { g, facts, absurd: self.absurd })
  }

  pub fn find(&self, f: E) -> Option<P> { self.facts.iter().rev().find(|(c, _)| *c == f).map(|(_, p)| *p) }

  /// `G -> holds a`, from a fact: `holds a` itself, a conjunct of a fact
  /// `holds (IF a b NIL)`, or `~ holds (NOT a)`.
  pub fn holds_fact(&self, env: &Env, cx: &mut Ctx, a: E) -> KResult<Option<P>> {
    let ha = holds(env, cx, a)?;
    if let Some(p) = self.find(ha) {
      return Ok(Some(p));
    }
    let nil = env.term_id("NIL");
    let ift = env.term_id("IF");
    let not_t = env.term_id("NOT");
    let hold_t = env.term_id("holds");
    let not_w = env.term_id("not");
    // conjuncts of the facts
    for (c, p) in self.facts.clone() {
      if let Node::App(h, xs) = cx.node(c).clone() {
        if h == hold_t {
          if let Some(q) = conjunct(env, cx, xs[0], p, a, ift, nil)? {
            return Ok(Some(q));
          }
        }
        if h == not_w {
          if let Node::App(h2, ys) = cx.node(xs[0]).clone() {
            if h2 == hold_t {
              if let Node::App(h3, zs) = cx.node(ys[0]).clone() {
                if h3 == not_t && zs[0] == a {
                  return Ok(Some(env.use_thm(cx, "NOT_nhd", &[p], &[], None)?));
                }
              }
            }
          }
        }
      }
    }
    // a conjunction by its parts, a negation by its argument's failing
    // (`AND a b` or `IF a b NIL`; `NOT b` or `IF b NIL T`)
    if let Node::App(h, xs) = cx.node(a).clone() {
      let and_t = env.term_id("AND");
      let t_t = env.term_id("T");
      let is_t = |cx: &Ctx, e: E| matches!(cx.node(e), Node::App(n, _) if *n == t_t);
      let is_nil = |cx: &Ctx, e: E| matches!(cx.node(e), Node::App(n, _) if *n == nil);
      if h == and_t || (h == ift && is_nil(cx, xs[2])) {
        if let Some(p) = self.holds_fact(env, cx, xs[0])? {
          if let Some(q) = self.holds_fact(env, cx, xs[1])? {
            let r = env.use_thm(cx, "AND_i", &[p, q], &[], None)?;
            let target = im(env, cx, self.g, ha)?;
            return Ok(Some(env.conv(cx, target, r)));
          }
        }
      }
      if h == not_t || (h == ift && is_nil(cx, xs[1]) && is_t(cx, xs[2])) {
        let hb = holds(env, cx, xs[0])?;
        let nb = not(env, cx, hb)?;
        if let Some(p) = self.find(nb) {
          let f = env.use_thm(cx, "nhd_F", &[p], &[], None)?;
          let r = env.use_thm(cx, "NOT_holds", &[f], &[], None)?;
          let target = im(env, cx, self.g, ha)?;
          return Ok(Some(env.conv(cx, target, r)));
        }
      }
    }
    Ok(None)
  }
}

/// `G -> holds a` from `p: G -> holds x`, for `a` a conjunct of `x` (nested `(IF u v NIL)`).
fn conjunct(env: &Env, cx: &mut Ctx, x: E, p: P, a: E, ift: u32, nil: u32) -> KResult<Option<P>> {
  if x == a {
    return Ok(Some(p));
  }
  let Node::App(h, xs) = cx.node(x).clone() else { return Ok(None) };
  let is_nil = matches!(cx.node(xs.get(2).copied().unwrap_or(x)), Node::App(n, _) if *n == nil);
  if h != ift || !is_nil {
    return Ok(None);
  }
  let l = env.use_thm(cx, "IF_and_l", &[p], &[], None)?;
  if let Some(q) = conjunct(env, cx, xs[0], l, a, ift, nil)? {
    return Ok(Some(q));
  }
  let r = env.use_thm(cx, "IF_and_r", &[p], &[], None)?;
  conjunct(env, cx, xs[1], r, a, ift, nil)
}

/// `(x = t) -> e = e[x := t]`: the substitution of `t` for the variable `x`.
pub fn subst_eq(env: &Env, cx: &mut Ctx, x: E, t: E, e: E) -> KResult<(E, P)> {
  let g = eq(env, cx, x, t)?;
  let id = env.use_thm(cx, "id", &[], &[("a", g)], None)?;
  let rw: HashMap<E, (E, P)> = [(x, (t, id))].into();
  match congr(env, cx, g, e, &rw)? {
    Some(r) => Ok(r),
    None => Ok((e, refl(env, cx, g, e)?)),
  }
}

/// Replace every occurrence of `from` in `e` by `to` (no proof).
pub fn replace(env: &Env, cx: &mut Ctx, e: E, from: E, to: E, memo: &mut HashMap<E, E>) -> KResult<E> {
  if e == from {
    return Ok(to);
  }
  if let Some(&r) = memo.get(&e) {
    return Ok(r);
  }
  let r = match cx.node(e).clone() {
    Node::App(t, args) => {
      let mut xs = Vec::with_capacity(args.len());
      for &a in args.iter() {
        xs.push(replace(env, cx, a, from, to, memo)?);
      }
      if xs.iter().zip(args.iter()).all(|(a, b)| a == b) { e } else { cx.app(env, t, &xs)? }
    }
    _ => e,
  };
  memo.insert(e, r);
  Ok(r)
}

pub fn contains(cx: &Ctx, e: E, x: E) -> bool {
  e == x || matches!(cx.node(e), Node::App(_, args) if args.iter().any(|&a| contains(cx, a, x)))
}

/// `G -> e = e'` reducing `(CAR (CONS a b))` to `a` and `(CDR (CONS a b))` to
/// `b` everywhere (bottom-up); None when nothing reduces.
pub fn proj_simp(env: &Env, cx: &mut Ctx, g: E, e: E) -> KResult<Option<(E, P)>> {
  let Node::App(t, args) = cx.node(e).clone() else { return Ok(None) };
  if args.is_empty() || env.terms[t as usize].args.iter().any(|a| a.bound) {
    return Ok(None);
  }
  // the arguments first
  let mut subs = vec![];
  let mut any = false;
  for &a in args.iter() {
    let r = proj_simp(env, cx, g, a)?;
    any |= r.is_some();
    subs.push(r);
  }
  let (e1, p1) = if any {
    let (e1, p) = cong_app(env, cx, g, t, &args, &subs)?;
    (e1, Some(p))
  } else {
    (e, None)
  };
  // then the top
  let car = env.term_id("CAR");
  let cdr = env.term_id("CDR");
  let cons = env.term_id("CONS");
  if let Node::App(h, xs) = cx.node(e1).clone() {
    if h == car || h == cdr {
      if let Node::App(h2, ys) = cx.node(xs[0]).clone() {
        if h2 == cons {
          let lemma = if h == car { "CAR_CONSe" } else { "CDR_CONSe" };
          let q = env.use_thm(cx, lemma, &[], &[("a", ys[0]), ("b", ys[1])], None)?;
          let q = a1i(env, cx, q, g)?;
          let to = if h == car { ys[0] } else { ys[1] };
          let p = eqtrd(env, cx, p1, Some(q))?.unwrap();
          return Ok(Some((to, p)));
        }
      }
    }
  }
  Ok(p1.map(|p| (e1, p)))
}
