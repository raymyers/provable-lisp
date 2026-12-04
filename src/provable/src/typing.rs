//! Type lemmas from the typing derivation (ADR 0003 decision 6; plan 0003,
//! section 3.4 and M2).
//!
//! The type lemma of a def `f` with parameters `x1 .. xn` is
//! `holds (IMPLIES (p1 x1) .. (IMPLIES (pn xn) (p (f x1 .. xn))))`, the `pi`
//! and `p` the predicates of the declared types (`Logic::type_hyp`; a
//! parameter whose type has none is left out). It is proved by a walk over
//! the def's typed body (`elab::ExprK`), one step per form (M2.4 deleted the
//! prover's search for it, `Prover::infer_type`, `infer_nonrec_types` and
//! `type_instance`):
//!
//! - a variable: a fact of the context (a hypothesis, a pattern's field, a `let`);
//! - a constructor, a primitive: a fixed lemma per constructor (per operator),
//!   instantiated, its hypotheses the arguments' type facts;
//! - `if`, and a `match` clause's test: both branches, each under its test;
//! - a `match` clause's fields: a fixed lemma per field, from the scrutinee's
//!   type fact and its constructor test;
//! - a call: the callee's type lemma (by the walk, at the call's instance),
//!   or for a recursive call the induction hypothesis;
//! - the def itself: its defining equation (or definition, if not recursive).
//!
//! A recursive def's case structure comes from `Prover::induct_def`: its
//! leaves are handed to the walk by [`leaf_hook`].
//!
//! The prover asks for the lemmas, per def as it is admitted
//! ([`nonrec_rules`], [`rec_rule`]) and per generic def at an instance on
//! demand ([`instance_rule`]), and keeps them as type rules (`Prover::type_rules`, the
//! `:type-prescription` class of `rules.rs`). A walk that fails on a
//! well-typed def is an internal error (a panic naming the def and the form),
//! except where the lemma does not exist or the walk cannot conclude it
//! ([`absent`]).
//! A field's lemma is derived from the predicate's definition; the
//! constructor, literal and primitive lemmas are proved once each by the
//! prover's closing step (Nat division and remainder by the induction
//! following them), small goals about variables, not per def. The findings
//! are in the plan under M2.1 to M2.4.

use crate::elab::{Clause, Def, Expr, ExprK, Pat, Prim};
use crate::kernel::{Ctx, KResult, KernelError, Node, VarInfo, E, P};
use crate::logic::{mangle, Logic, Scope, Shape};
use crate::proofs::{self as pf, Context};
use crate::prover::Prover;
use crate::syntax::Sym;
use crate::types::{subst, Ty};
use std::cell::RefCell;
use std::collections::HashMap;

/// The walk's type lemma of a def, in the prover's own `Typing`, on its own
/// (the proof in progress isolated); the theorems of a failed walk undone.
pub fn by_walk(p: &mut Prover<'_, '_>, name: &str, m: &Inst) -> KResult<u32> {
  let snap = p.lg.env.snapshot();
  let saved = p.isolate();
  let mut ty = std::mem::take(&mut p.st.walk);
  WALKING.with(|w| w.set(w.get() + 1));
  let r = ty.type_lemma_at(p, name, m);
  WALKING.with(|w| w.set(w.get() - 1));
  p.st.walk = ty;
  p.unisolate(saved);
  if r.is_err() {
    p.restore_env(snap);
  }
  r
}

/// Whether a def's type has a predicate worth a lemma: a datatype or a number.
fn typed_ret(p: &Prover<'_, '_>, t: &Ty) -> bool { matches!(t, Ty::Con(n, _) if p.lg.prog.types.contains_key(n) && !["Bool", "String", "Unit"].contains(&&**n)) }

/// For each non-recursive def returning a datatype or a number (not
/// generic, no function parameters), its type lemma as a type rule; each def
/// once (`Prover::refresh_defs`).
pub fn nonrec_rules(p: &mut Prover<'_, '_>) {
  let mut todo: Vec<(Sym, u32)> = p.lg.st.defs.iter().filter(|(_, d)| !d.recursive).map(|(n, d)| (n.clone(), d.term)).collect();
  todo.sort_by_key(|(_, t)| *t);
  for (name, f) in todo {
    if !p.st.nonrec_tried.insert(f) || p.lg.st.nfun.get(&f).copied().unwrap_or(0) > 0 {
      continue;
    }
    let Some(d) = p.lg.prog.defs.get(&name) else { continue };
    let has_tv = |t: &Ty| format!("{t:?}").contains("Tv(");
    if !typed_ret(p, &d.ret) || has_tv(&d.ret) || d.params.iter().any(|q| q.ty.is_template() || has_tv(&q.ty)) {
      continue;
    }
    let term = &p.lg.env.terms[f as usize];
    if term.args.len() != d.params.len() || term.def.is_none() {
      continue;
    }
    if let Some((_, rule)) = walk_rule(p, &name, &Inst::new()) {
      p.st.type_rules.push(rule);
    }
  }
}

/// For a recursive def (just admitted) returning a datatype or a number, its
/// type lemma as a type rule.
pub fn rec_rule(p: &mut Prover<'_, '_>, f: u32) {
  if !p.lg.st.measured.contains_key(&f) && !p.lg.st.lex.contains_key(&f) && !p.lg.st.explicit.contains_key(&f) {
    return;
  }
  let Some(name) = p.lg.st.defs.iter().find(|(_, d)| d.term == f).map(|(n, _)| n.clone()) else { return };
  if !typed_ret(p, &p.lg.prog.defs[&name].ret) {
    return;
  }
  if let Some((_, rule)) = walk_rule(p, &name, &Inst::new()) {
    p.st.type_rules.push(rule);
  }
}

/// The type lemma of a generic def at the instance a predicate names,
/// `(p_List_Instr (append x y))` from `(p_List_Instr x)` and `(p_List_Instr
/// y)` (the generic lemma only says a list of anything), as a type rule; on
/// demand (`Prover::by_rule`).
pub fn instance_rule(p: &mut Prover<'_, '_>, f: u32, pred: u32) -> Option<u32> {
  let name = p.lg.st.defs.iter().find(|(_, d)| d.term == f).map(|(n, _)| n.clone())?;
  let d = &p.lg.prog.defs[&name];
  if p.lg.st.nfun.get(&f).copied().unwrap_or(0) > 0 || d.tvs.is_empty() {
    return None;
  }
  let target = p.lg.st.pred_types.iter().find(|(_, q)| *q == pred).map(|(t, _)| t.clone())?;
  let mut m = Inst::new();
  if !match_ty(&d.ret, &target, &mut m) || matches!(&target, Ty::Con(_, a) if a.iter().any(|x| matches!(x, Ty::Tv(_)))) {
    return None;
  }
  let (id, rule) = walk_rule(p, &name, &m)?;
  p.st.type_rules.push(rule);
  Some(id)
}

thread_local! {
  /// Walks in progress ([`by_walk`]), and whether [`fun_instance_rules`] is
  /// running: a lemma proved inside a walk is undone with it if the walk
  /// fails, so the instances wait for the walks to end.
  static WALKING: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
  static FUN_BUSY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// For each call of a recursive def with function parameters at known
/// functions (closed lambdas or defs) met in a term (`LogicState::fun_calls`:
/// a def's body, a theorem's statement), its type lemma at that instance
/// ([`Typing::fun_lemma`]) as a type rule: `(p_List_Nat (map (lam w (+ w 1))
/// xs))` from `(p_List_Nat xs)`, where the generic lemma says nothing of the
/// function's results (ADR 0006, 3.6).
pub fn fun_instance_rules(p: &mut Prover<'_, '_>) {
  if p.lg.st.fun_calls.is_empty() || FUN_BUSY.with(|b| b.get()) || WALKING.with(|w| w.get()) > 0 || RUNNING.with(|r| !r.borrow().is_empty()) {
    return;
  }
  FUN_BUSY.with(|b| b.set(true));
  // (in the order met: a call inside a lambda before the call it is passed to)
  while !p.lg.st.fun_calls.is_empty() {
    let fc = p.lg.st.fun_calls.remove(0);
    let prog = p.lg.prog;
    let Some(d) = prog.defs.get(&fc.name) else { continue };
    let has_meta = |t: &Ty| format!("{t:?}").contains("Meta(");
    if has_meta(&fc.ty) || fc.arg_tys.iter().any(has_meta) || !typed_ret(p, &d.ret) {
      continue;
    }
    let mut m = Inst::new();
    if !d.value_params().zip(&fc.arg_tys).all(|(q, t)| match_ty(&q.ty, t, &mut m)) || !match_ty(&d.ret, &fc.ty, &mut m) {
      continue;
    }
    let snap = p.lg.env.snapshot();
    let saved = p.isolate();
    let mut ty = std::mem::take(&mut p.st.walk);
    let r = ty.fun_lemma(p, &fc.name, &fc.targs, &m);
    p.st.walk = ty;
    p.unisolate(saved);
    match r {
      Ok(id) => {
        if std::env::var("PROVABLE_DEBUG").is_ok() {
          eprintln!("[walk] {} at known functions: proved {}", inst_key(&fc.name, &m), p.lg.env.thms[id as usize].name);
        }
        if !p.st.type_rules.iter().any(|r| r.thm == id) {
          if let Some(rule) = crate::rules::rule_of(&p.lg.env, id, &format!("{}-type", fc.name)) {
            p.st.type_rules.push(rule);
          }
        }
      }
      Err(e) => {
        if std::env::var("PROVABLE_DEBUG").is_ok() {
          eprintln!("[walk] {} at known functions: {}", inst_key(&fc.name, &m), e.0);
        }
        p.restore_env(snap);
      }
    }
  }
  FUN_BUSY.with(|b| b.set(false));
}

/// A stable name part for a key (FNV-1a).
fn key_hash(s: &str) -> u64 {
  let mut h: u64 = 0xcbf29ce484222325;
  for b in s.bytes() {
    h ^= b as u64;
    h = h.wrapping_mul(0x100000001b3);
  }
  h
}

/// `G -> holds c` from a closed lemma `holds (IMPLIES h1 .. c)` whose
/// statement matches `goal` (its bound variables, the function terms'
/// binders, matched too) and the proofs of `G -> holds hi`.
fn apply_matched(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, thm: u32, goal: E, hps: &[P]) -> KResult<P> {
  let env = &p.lg.env;
  let th = &env.thms[thm as usize];
  let crate::kernel::Tmpl::App(_, xs) = &th.concl else { return kerr("internal: a type lemma's statement") };
  let mut sub = vec![None; th.args.len()];
  if !cx.match_tmpl(&xs[0], goal, &mut sub) {
    return kerr(format!("internal: the lemma {} does not match its call", th.name));
  }
  crate::prover::fill_bound(env, cx, thm, &mut sub);
  let names = th.var_names.clone();
  let name = th.name.clone();
  let sub: Vec<E> = sub.into_iter().map(|e| e.unwrap()).collect();
  let pairs: Vec<(&str, E)> = names.iter().map(|n| n.as_str()).zip(sub.iter().copied()).collect();
  let q = env.use_thm(cx, &name, &[], &pairs, None)?;
  let q = pf::a1i(env, cx, q, c.g)?;
  mp_chain(p, cx, q, hps)
}

/// The walk's type lemma of a def at an instance, and its type rule.
pub fn walk_rule(p: &mut Prover<'_, '_>, name: &str, m: &Inst) -> Option<(u32, crate::rules::Rule)> {
  match by_walk(p, name, m) {
    Ok(id) => {
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        eprintln!("[walk] {}: proved", inst_key(name, m));
      }
      crate::rules::rule_of(&p.lg.env, id, &format!("{name}-type")).map(|r| (id, r))
    }
    Err(e) => {
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        eprintln!("[walk] {}: {}", inst_key(name, m), e.0);
      }
      if !absent(p, name, &e.0) {
        panic!("internal error: the typing walk fails on the well-typed def {}: {}", inst_key(name, m), e.0);
      }
      None
    }
  }
}

/// A type instance: the def's type variables to types.
pub type Inst = HashMap<Sym, Ty>;

fn kerr<T>(m: impl Into<String>) -> KResult<T> { Err(KernelError(m.into())) }

/// The type lemmas proved by the walk, and the fixed lemmas they use.
#[derive(Default, Clone)]
pub struct Typing {
  /// By def and instance (see [`inst_key`]): the theorem.
  pub lemmas: HashMap<String, u32>,
  /// The fixed lemmas, by key (`ctor/..`, `field/..`, `prim/..`, `lit/..`).
  pub fixed: HashMap<String, u32>,
  /// The steps of the walk: one per form walked.
  pub steps: usize,
}

/// The key of a def at an instance: `append@A=Entry`.
pub fn inst_key(name: &str, m: &Inst) -> String {
  let mut v: Vec<String> = m.iter().map(|(a, t)| format!("{a}={}", Logic::type_key(t))).collect();
  v.sort();
  if v.is_empty() { name.to_string() } else { format!("{name}@{}", v.join(",")) }
}

/// The binders of the function terms `(lam w ..)` in `e`, by nesting depth
/// (the first at each depth: a def's body binds one variable per depth,
/// `Logic::lam_binder`).
fn lam_binders(p: &Prover<'_, '_>, cx: &Ctx, e: E, depth: usize, out: &mut Vec<E>) {
  let lam = p.lg.env.term_id("lam");
  if let Node::App(t, xs) = cx.node(e) {
    if *t == lam {
      if out.len() == depth {
        out.push(xs[0]);
      }
      lam_binders(p, cx, xs[1], depth + 1, out);
    } else {
      for &x in xs.iter() {
        lam_binders(p, cx, x, depth, out);
      }
    }
  }
}

/// The marker of the form a walk failed at.
const AT: &str = " [at ";

/// A form, short: its head (`(cons ..)`, `(match ..)`, the variable `x`).
fn form(e: &Expr) -> String {
  match &e.k {
    ExprK::Var(n) => format!("the variable {n}"),
    ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => "a literal".into(),
    ExprK::Ctor { name, .. } | ExprK::Call { name, .. } => format!("({name} ..)"),
    ExprK::If(..) => "(if ..)".into(),
    ExprK::Let { .. } => "(let ..)".into(),
    ExprK::Match { .. } => "(match ..)".into(),
    ExprK::Prim { op, .. } => format!("({} ..)", op.name()),
    ExprK::TCall { param, .. } => format!("({param} ..)"),
    ExprK::ICall { param, method, .. } => format!("({param}.{method} ..)"),
  }
}

/// Whether a walk's failure means that the lemma does not exist, or is
/// beyond what the walk can conclude (else it is the walk's bug, an internal
/// error: a well-typed def's derivation always gives one):
/// - a value with no type fact in a def with function or interface
///   parameters: a function's result, of which the statement assumes nothing
///   (`map` at `B=Nat`: `(f h)` is a `Nat` only if `f` returns one);
/// - a primitive's fixed lemma the closing step cannot prove: `(* x y)` of
///   Nats is a Nat, but the closing step's arithmetic is linear;
/// - a string with a character the logic lacks (a code above 255);
/// - a callee's lemma absent for one of these reasons.
fn absent(p: &Prover<'_, '_>, name: &str, why: &str) -> bool {
  let has_funs = p.lg.prog.defs.get(name).is_some_and(|d| d.params.iter().any(|q| q.ty.is_template()) || !d.templates.is_empty());
  // (a large literal is a unary numeral as deep as it is large: past what
  // the simplifier recurses into, or past the logic's numerals, the def gets
  // no type lemma, and a theorem that needs one is not proved)
  (has_funs && why.contains("no type fact"))
    || why.starts_with("the fixed lemma prim/")
    || why.starts_with("the string ")
    || why.contains("not in the Rust logic yet")
    || why.contains("no lemma for the callee")
    || why.contains("recursed too deeply")
    || why.contains("too large for the logic's unary numerals")
}

/// A walk in progress: the def whose lemma is proved, at an instance.
struct Spec<'p> {
  def: &'p Def,
  f: u32,
  m: Inst,
  /// With the parameters' type hypotheses (else the lemma has none: a
  /// number-valued recursive def, tried first).
  hyps: bool,
  /// The defs of the mutual group whose lemmas are proved together, by one
  /// induction (their calls have induction hypotheses); empty otherwise.
  group: Vec<Sym>,
  /// The type hypotheses of the values its lambdas capture, before the
  /// parameters' ([`Typing::fun_lemma`]); empty otherwise.
  caps: Vec<E>,
}

/// The type lemmas whose induction is running, innermost last: the def's term
/// and the walk's state while the induction runs (taken by [`leaf_hook`]).
struct Running {
  /// The def (each def of a group lemma's, by `group_lemmas`).
  fs: Vec<(u32, Sym)>,
  m: Inst,
  hyps: bool,
  caps: Vec<E>,
  ty: Option<Typing>,
}

thread_local! {
  static RUNNING: RefCell<Vec<Running>> = const { RefCell::new(Vec::new()) };
}

/// Called by `Prover::ind_split` at each case of an induction: when the
/// induction proves a type lemma of the walk (on `f`), the case is closed by
/// the walk (`goal` is the lemma at the case's arguments, the context has the
/// case's tests and induction hypotheses). None otherwise.
pub fn leaf_hook(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, f: u32, goal: E) -> Option<KResult<Result<P, E>>> {
  let (name, m, hyps, caps, mut ty) = RUNNING.with(|r| {
    let mut r = r.borrow_mut();
    let top = r.last_mut()?;
    let name = top.fs.iter().find(|(g, _)| *g == f)?.1.clone();
    let ty = top.ty.take()?;
    Some((name, top.m.clone(), top.hyps, top.caps.clone(), ty))
  })?;
  let prog = p.lg.prog;
  let group = RUNNING.with(|r| r.borrow().last().map(|t| if t.fs.len() > 1 { t.fs.iter().map(|(_, n)| n.clone()).collect() } else { vec![] }).unwrap_or_default());
  let sp = Spec { def: &prog.defs[&name], f, m, hyps, group, caps };
  let r = ty.close(p, cx, c, goal, &sp);
  RUNNING.with(|r| r.borrow_mut().last_mut().unwrap().ty = Some(ty));
  Some(r.map(Ok))
}

impl Typing {
  /// The type lemma of a def, proved by the walk (non-generic use).
  pub fn type_lemma(&mut self, p: &mut Prover<'_, '_>, name: &str) -> KResult<u32> { self.type_lemma_at(p, name, &Inst::new()) }

  /// The type lemma of a def at an instance of its type variables.
  pub fn type_lemma_at(&mut self, p: &mut Prover<'_, '_>, name: &str, m: &Inst) -> KResult<u32> { Ok(self.lemma(p, name, m)?.0) }

  /// The type lemma of a def at an instance, and whether it has the
  /// parameters' type hypotheses. A recursive def returning a number is
  /// first tried without them (`(NATP (len xs))` for any `xs`), as the
  /// search did that M2.4 deleted; the statements are the search's.
  pub fn lemma(&mut self, p: &mut Prover<'_, '_>, name: &str, m: &Inst) -> KResult<(u32, bool)> {
    let info = p.admit(name)?;
    let prog = p.lg.prog;
    let d: &Def = &prog.defs[name];
    let num = matches!(&d.ret, Ty::Con(n, a) if a.is_empty() && (&**n == "Nat" || &**n == "Int"));
    let has_hyps = {
      let obj = p.lg.obj();
      let mut cx = Ctx::new(&p.lg.env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
      let x = cx.var(0);
      let mut any = false;
      for q in d.value_params() {
        any |= p.lg.type_hyp(&mut cx, &subst(&q.ty, m), x)?.is_some();
      }
      any
    };
    if info.recursive && num && m.is_empty() && has_hyps {
      if let Some(id) = self.lemma_with(p, name, m, false)? {
        return Ok((id, false));
      }
    }
    match self.lemma_with(p, name, m, true)? {
      Some(id) => Ok((id, true)),
      None => kerr(format!("{name}: internal: no lemma")),
    }
  }

  /// The lemma with or without hypotheses; None when without them fails
  /// (with them, a failure is an error).
  fn lemma_with(&mut self, p: &mut Prover<'_, '_>, name: &str, m: &Inst, hyps: bool) -> KResult<Option<u32>> {
    let key = inst_key(name, m);
    let info = p.admit(name)?;
    let f = info.term;
    let tn = p.lg.env.terms[f as usize].name.clone();
    let suffix = if m.is_empty() { String::new() } else { format!("_{}", mangle(&key.split('@').nth(1).unwrap_or("").replace([',', '='], "_"))) };
    let thm = format!("{tn}_tyw{}{suffix}", if hyps { "" } else { "u" });
    // (the environment is the cache: a theorem rolled back is gone from it)
    if p.lg.env.has_thm(&thm) {
      return Ok(Some(p.lg.env.thm_id(&thm)));
    }
    let failed = format!("{thm}/failed");
    if self.fixed.contains_key(&failed) {
      return Ok(None);
    }
    let prog = p.lg.prog;
    let d: &Def = &prog.defs[name];
    // (a def of a mutual group: the lemmas of the group, by one induction)
    if !d.group.is_empty() {
      if !m.is_empty() {
        return kerr(format!("{name}: the type lemma of a generic def of a mutual group is not in the Rust logic yet"));
      }
      if !hyps {
        return Ok(None);
      }
      return self.group_lemmas(p, &d.group, name);
    }
    let nf = p.lg.st.nfun.get(&f).copied().unwrap_or(0);
    // the variables: a recursive def's those of its defining equation (the
    // search's statement), else the function variables and `v_` parameters
    let vars: Vec<VarInfo> = if info.recursive {
      let th = &p.lg.env.thms[p.lg.env.thm_id(&format!("{tn}_def")) as usize];
      th.var_names[..th.nfree()].iter().zip(&th.args).map(|(n, a)| VarInfo { name: n.clone(), sort: a.sort, bound: false }).collect()
    } else {
      let fun = p.lg.env.sort_id("fun");
      let obj = p.lg.obj();
      let keys = p.lg.template_keys(&d.params);
      keys.iter().map(|k| VarInfo { name: Logic::fun_var_name(k), sort: fun, bound: false }).chain(d.value_params().map(|q| VarInfo { name: format!("v_{}", mangle(&q.name)), sort: obj, bound: false })).collect()
    };
    if vars.len() != nf + d.value_params().count() {
      return kerr(format!("{name}: internal: the def's variables"));
    }
    let mut cx = Ctx::new(&p.lg.env, vars);
    let all: Vec<E> = (0..nf + d.value_params().count()).map(|i| cx.var(i)).collect();
    let (_, _, goal) = statement(p, &mut cx, f, d, m, &all[..nf], &all[nf..], hyps)?;
    // (a predicate the statement built is a def the prover learns first: one
    // a failed walk admitted was undone with it, and is admitted again here)
    p.refresh_defs();
    let sp = Spec { def: d, f, m: m.clone(), hyps, group: vec![], caps: vec![] };
    let r = if !info.recursive {
      let tru = cx.app_n(&p.lg.env, "tru", &[])?;
      let c0 = Context::of(&p.lg.env, &mut cx, tru)?;
      self.close(p, &mut cx, &c0, goal, &sp).and_then(|pr| p.lg.env.use_thm(&mut cx, "trud", &[pr], &[], None))
    } else {
      // the induction following the def; its cases come back through leaf_hook
      RUNNING.with(|r| r.borrow_mut().push(Running { fs: vec![(f, name.into())], m: m.clone(), hyps, caps: vec![], ty: Some(std::mem::take(self)) }));
      let r = p.induct_def(&mut cx, goal, f, &all);
      let top = RUNNING.with(|r| r.borrow_mut().pop().unwrap());
      *self = top.ty.ok_or_else(|| KernelError("internal: the walk's state was not given back".into()))?;
      match r {
        Ok(Ok(pr)) => Ok(pr),
        Ok(Err(st)) => kerr(format!("{name}: the induction is stuck at {}", p.lg.env.show(&cx, st))),
        Err(e) => Err(e),
      }
    };
    let pr = match r {
      Ok(pr) => pr,
      Err(_) if !hyps => {
        self.fixed.insert(failed, 0);
        return Ok(None);
      }
      Err(e) => return Err(e),
    };
    let id = p.lg.env.add_thm(&thm, &mut cx, pr, false)?;
    self.lemmas.insert(if hyps { key } else { format!("{key}/u") }, id);
    Ok(Some(id))
  }

  /// The type lemma of a recursive def with function parameters at known
  /// functions `targs` (closed lambdas or defs) and an instance `m` of its
  /// type variables: `(IMPLIES (p1 x1) .. (p (f L1 .. x1 ..)))`, the
  /// functions' terms in the statement (their binders its bound variables
  /// `w` ..), by the induction following `f`, whose cases the walk closes:
  /// a function's result is typed where it is called, by the closing step
  /// at the lambda (ADR 0006, 3.6).
  pub fn fun_lemma(&mut self, p: &mut Prover<'_, '_>, name: &str, targs: &[crate::elab::Targ], m: &Inst) -> KResult<u32> {
    use crate::elab::Targ;
    let info = p.admit(name)?;
    let prog = p.lg.prog;
    let d: &Def = &prog.defs[name];
    let f = info.term;
    if !info.recursive || !d.group.is_empty() {
      return kerr(format!("{name}: not a recursive def of its own"));
    }
    let nf = p.lg.st.nfun.get(&f).copied().unwrap_or(0);
    let tn = p.lg.env.terms[f as usize].name.clone();
    let th = &p.lg.env.thms[p.lg.env.thm_id(&format!("{tn}_def")) as usize];
    let vals: Vec<VarInfo> = th.var_names[nf..th.nfree()].iter().zip(&th.args[nf..]).map(|(n, a)| VarInfo { name: n.clone(), sort: a.sort, bound: false }).collect();
    if vals.len() != d.value_params().count() {
      return kerr(format!("{name}: internal: the def's variables"));
    }
    let depth = targs.iter().map(|t| if let Targ::Lam { body, .. } = t { 1 + crate::elab::lam_depth(body) } else { 1 }).max().unwrap_or(1);
    // the values the lambdas capture (a theorem's variables), with their
    // types: variables of the lemma, their type hypotheses first
    let mut caps: Vec<(Sym, Ty)> = vec![];
    for ta in targs {
      let Targ::Lam { params, body, .. } = ta else { continue };
      for v in crate::elab::lam_free_vals(params, body) {
        let mut tys = vec![];
        crate::elab::walk(body, &mut |x| {
          if matches!(&x.k, ExprK::Var(n) if *n == v) {
            tys.push(x.ty.clone());
          }
        });
        let Some(t) = tys.first().cloned() else { return kerr(format!("{name}: a captured value with no type")) };
        if tys.iter().any(|u| *u != t) || matches!(t, Ty::Fn(..) | Ty::Iface(..)) || format!("{t:?}").contains("Meta(") {
          return kerr(format!("{name}: a captured value of no single type"));
        }
        if !caps.iter().any(|(n, _)| *n == v) {
          caps.push((v, t));
        }
      }
    }
    let obj = p.lg.obj();
    let mut vars = vals.clone();
    vars.extend(caps.iter().map(|(n, _)| VarInfo { name: format!("k_{}", mangle(n)), sort: obj, bound: false }));
    if vars.iter().enumerate().any(|(i, v)| vars[..i].iter().any(|w| w.name == v.name)) {
      return kerr(format!("{name}: a captured value's name"));
    }
    vars.extend(Logic::lam_var_infos(depth, obj));
    let mut cx = Ctx::new(&p.lg.env, vars);
    let sc: Scope = caps.iter().enumerate().map(|(i, (n, _))| (n.clone(), cx.var(vals.len() + i))).collect();
    // the functions' terms
    let saved_lam = p.lg.set_lam(&cx, depth);
    let funs = (|| -> KResult<Vec<E>> {
      let mut funs = vec![];
      for (k, ta) in targs.iter().enumerate() {
        let pty = d.params.iter().find(|q| Some(&q.name) == d.templates.get(k)).map(|q| q.ty.clone()).ok_or_else(|| KernelError(format!("{name}: template argument {k}")))?;
        funs.extend(p.lg.targ_funs(&mut cx, ta, &pty, &sc)?);
      }
      Ok(funs)
    })();
    p.lg.restore_lam(saved_lam);
    let funs = funs?;
    if funs.len() != nf {
      return kerr(format!("{name}: internal: the function arguments"));
    }
    let xs: Vec<E> = (0..vals.len()).map(|i| cx.var(i)).collect();
    let (_, _, mut goal) = statement(p, &mut cx, f, d, m, &funs, &xs, true)?;
    let mut caps_h = vec![];
    for (i, (_, t)) in caps.iter().enumerate() {
      let v = cx.var(vals.len() + i);
      if let Some(h) = p.lg.type_hyp(&mut cx, t, v)? {
        caps_h.push(h);
      }
    }
    for &h in caps_h.iter().rev() {
      goal = cx.app_n(&p.lg.env, "IMPLIES", &[h, goal])?;
    }
    let caps = caps_h;
    let key = format!("{}#{}", inst_key(name, m), p.lg.env.show(&cx, goal));
    let thm = format!("{tn}_tywf_{:016x}", key_hash(&key));
    if p.lg.env.has_thm(&thm) {
      return Ok(p.lg.env.thm_id(&thm));
    }
    let failed = format!("{thm}/failed");
    if self.fixed.contains_key(&failed) {
      return kerr(format!("{name}: its type lemma at these functions could not be proved"));
    }
    p.refresh_defs();
    // the lemmas of such calls inside the lambdas, as type rules: the walk
    // types a lambda's result by the closing step
    for ta in targs {
      let Targ::Lam { body, .. } = ta else { continue };
      let mut inner = vec![];
      crate::elab::walk(body, &mut |x| {
        if let ExprK::Call { name: n, targs: ts, args } = &x.k {
          if !ts.is_empty() && ts.iter().all(|t| matches!(t, Targ::Def(_) | Targ::Lam { .. })) {
            inner.push((n.clone(), ts.clone(), args.iter().map(|a| a.ty.clone()).collect::<Vec<_>>(), x.ty.clone()));
          }
        }
      });
      for (n, ts, atys, ty) in inner {
        let g: &Def = &prog.defs[&n];
        let mut m2 = Inst::new();
        if !g.group.is_empty() || !p.lg.st.defs.get(&n).is_some_and(|i| i.recursive) || !g.value_params().zip(&atys).all(|(q, t)| match_ty(&q.ty, t, &mut m2)) || !match_ty(&g.ret, &ty, &mut m2) {
          continue;
        }
        if let Ok(id) = self.fun_lemma(p, &n, &ts, &m2) {
          if !p.st.type_rules.iter().any(|r| r.thm == id) {
            if let Some(rule) = crate::rules::rule_of(&p.lg.env, id, &format!("{n}-type")) {
              p.st.type_rules.push(rule);
            }
          }
        }
      }
    }
    let all: Vec<E> = funs.iter().chain(&xs).copied().collect();
    RUNNING.with(|r| r.borrow_mut().push(Running { fs: vec![(f, name.into())], m: m.clone(), hyps: true, caps: caps.clone(), ty: Some(std::mem::take(self)) }));
    let r = p.induct_def(&mut cx, goal, f, &all);
    let top = RUNNING.with(|r| r.borrow_mut().pop().unwrap());
    *self = top.ty.ok_or_else(|| KernelError("internal: the walk's state was not given back".into()))?;
    let pr = match r {
      Ok(Ok(pr)) => pr,
      Ok(Err(st)) => {
        self.fixed.insert(failed, 0);
        return kerr(format!("{name}: the induction is stuck at {}", p.lg.env.show(&cx, st)));
      }
      Err(e) => {
        self.fixed.insert(failed, 0);
        return Err(e);
      }
    };
    let id = p.lg.env.add_thm(&thm, &mut cx, pr, false)?;
    self.lemmas.insert(key, id);
    Ok(id)
  }

  /// The type lemmas of the defs of a mutual group (those whose result type
  /// has a predicate), with their parameters' type hypotheses, by one group
  /// induction (`Prover::induct_group`) whose cases the walk closes; that of
  /// `name`. A failure is the lemma's absence (no lemma for the callee).
  fn group_lemmas(&mut self, p: &mut Prover<'_, '_>, group: &[Sym], name: &str) -> KResult<Option<u32>> {
    let failed = format!("group/{}/failed", group[0]);
    if self.fixed.contains_key(&failed) {
      return kerr(format!("no lemma for the callee {name}: the mutual group's type lemmas could not be proved"));
    }
    let prog = p.lg.prog;
    let snap = p.lg.env.snapshot();
    let r = (|| -> KResult<Vec<(Sym, u32)>> {
      // the members with a predicate of their result, their variables (by name, as their equations')
      let mut ms: Vec<(Sym, u32, String, Vec<VarInfo>)> = vec![];
      let mut all: Vec<VarInfo> = vec![];
      for g in group {
        let info = p.admit(g)?;
        let tn = p.lg.env.terms[info.term as usize].name.clone();
        let th = &p.lg.env.thms[p.lg.env.thm_id(&format!("{tn}_def")) as usize];
        let vars: Vec<VarInfo> = th.var_names[..th.nfree()].iter().zip(&th.args).map(|(n, a)| VarInfo { name: n.clone(), sort: a.sort, bound: false }).collect();
        {
          let obj = p.lg.obj();
          let mut cx = Ctx::new(&p.lg.env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
          let x = cx.var(0);
          if p.lg.type_hyp(&mut cx, &prog.defs[g].ret, x)?.is_none() {
            continue;
          }
        }
        for v in &vars {
          if !all.iter().any(|w| w.name == v.name) {
            all.push(v.clone());
          }
        }
        ms.push((g.clone(), info.term, format!("{tn}_tyw"), vars));
      }
      let mut cx = Ctx::new(&p.lg.env, all);
      let mut members = vec![];
      for (g, f, _, vars) in &ms {
        let args: Vec<E> = vars.iter().map(|v| cx.var_named(&v.name).unwrap()).collect();
        let (_, _, goal) = statement(p, &mut cx, *f, &prog.defs[g], &Inst::new(), &[], &args, true)?;
        members.push((goal, *f, args));
      }
      RUNNING.with(|r| r.borrow_mut().push(Running { fs: ms.iter().map(|(g, f, _, _)| (*f, g.clone())).collect(), m: Inst::new(), hyps: true, caps: vec![], ty: Some(std::mem::take(self)) }));
      let r = p.induct_group(&mut cx, &members, &[]);
      let top = RUNNING.with(|r| r.borrow_mut().pop().unwrap());
      *self = top.ty.ok_or_else(|| KernelError("internal: the walk's state was not given back".into()))?;
      let pfs = match r? {
        Ok(pfs) => pfs,
        Err(st) => return kerr(format!("{}: the group induction is stuck at {}", group[0], p.lg.env.show(&cx, st))),
      };
      let named: Vec<(String, Vec<VarInfo>)> = ms.iter().map(|(_, _, t, v)| (t.clone(), v.clone())).collect();
      let ids = p.split_theorems(&format!("m_{}_tyw", mangle(&group[0])), &mut cx, &pfs, &named)?;
      Ok(ms.iter().map(|(g, ..)| g.clone()).zip(ids).collect())
    })();
    match r {
      Ok(ids) => {
        for (g, id) in &ids {
          self.lemmas.insert(inst_key(g, &Inst::new()), *id);
        }
        match ids.iter().find(|(g, _)| &**g == name) {
          Some((_, id)) => Ok(Some(*id)),
          None => kerr(format!("no lemma for the callee {name}: its result type has no predicate")),
        }
      }
      Err(e) => {
        p.restore_env(snap);
        self.fixed.insert(failed, 0);
        if std::env::var("PROVABLE_DEBUG").is_ok() {
          eprintln!("[walk] group {}: {}", group[0], e.0);
        }
        kerr(format!("no lemma for the callee {name}: {}", e.0))
      }
    }
  }

  /// `G -> holds goal` for the lemma `goal` at some arguments (a def's own
  /// variables, or an induction case's terms): its hypotheses assumed, the
  /// def opened, its body walked.
  fn close(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, goal: E, sp: &Spec<'_>) -> KResult<P> {
    let imp = p.lg.env.term_id("IMPLIES");
    let nh = {
      let mut n = 0;
      let x = p.lg.bool(cx, false)?;
      for q in sp.def.value_params() {
        if sp.hyps && p.lg.type_hyp(cx, &subst(&q.ty, &sp.m), x)?.is_some() {
          n += 1;
        }
      }
      n + sp.caps.len()
    };
    let mut stack = vec![];
    let mut c = c.clone();
    let mut g = goal;
    for _ in 0..nh {
      let Node::App(t, xs) = cx.node(g).clone() else { return kerr("internal: a type lemma's hypotheses") };
      if t != imp {
        return kerr("internal: a type lemma's hypotheses");
      }
      let ha = pf::holds(&p.lg.env, cx, xs[0])?;
      let c2 = c.extend(&p.lg.env, cx, ha)?;
      stack.push((c, xs[0], xs[1]));
      c = c2;
      g = xs[1];
    }
    // the call: in the conclusion (the predicate of the result type at it)
    fn find(cx: &Ctx, e: E, f: u32) -> Option<E> {
      match cx.node(e) {
        Node::App(t, xs) => if *t == f { Some(e) } else { xs.iter().find_map(|&a| find(cx, a, f)) },
        _ => None,
      }
    }
    let call = find(cx, g, sp.f).ok_or_else(|| KernelError("internal: no call in a type lemma".into()))?;
    let Node::App(_, args) = cx.node(call).clone() else { unreachable!() };
    let mut pr = self.body(p, cx, &c, sp, call, &args)?;
    while let Some((c0, a, b)) = stack.pop() {
      pr = implies_intro(p, cx, &c0, a, b, pr)?;
    }
    Ok(pr)
  }

  /// `G -> holds (p (f args))`: the body walked, the def opened.
  fn body(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, sp: &Spec<'_>, call: E, args: &[E]) -> KResult<P> {
    let d = sp.def;
    let recursive = p.lg.st.defs[&d.name].recursive;
    let (opened, eq) = if recursive {
      let thm = format!("{}_def", p.lg.env.terms[sp.f as usize].name);
      let th = &p.lg.env.thms[p.lg.env.thm_id(&thm) as usize];
      let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(args.iter().copied()).collect();
      let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
      let eqn = p.lg.env.use_thm(cx, &thm, &[], &sub, None)?;
      let rhs = cx.concl_rhs(eqn, &p.lg.env);
      (rhs, Some(pf::a1i(&p.lg.env, cx, eqn, c.g)?))
    } else {
      (p.lg.env.unfold(cx, call, None)?, None)
    };
    // (a function term `(fn (x) ..)` in the body: its binder is the
    // definition's, so that the walk's terms are the body's)
    let mut ws = vec![];
    lam_binders(p, cx, opened, 0, &mut ws);
    let saved = (p.lg.st.lam_var, p.lg.st.lam_more.clone());
    if let Some((&w, more)) = ws.split_first() {
      p.lg.st.lam_var = Some((cx.id, w));
      p.lg.st.lam_more = more.to_vec();
    }
    let r = self.body_at(p, cx, c, sp, call, opened, eq);
    p.lg.restore_lam(saved);
    r
  }

  #[allow(clippy::too_many_arguments)]
  fn body_at(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, sp: &Spec<'_>, call: E, opened: E, eq: Option<P>) -> KResult<P> {
    let d = sp.def;
    let body = d.body.as_ref().ok_or_else(|| KernelError(format!("{} has no body", d.name)))?;
    let args: Vec<E> = match cx.node(call) {
      Node::App(_, xs) => xs.to_vec(),
      _ => unreachable!(),
    };
    // the scope: the parameters, or (a def admitted by a measure) the
    // parameters fixed by their types, as the defining equation has them
    let params: Vec<_> = d.value_params().collect();
    let keys = p.lg.template_keys(&d.params);
    let nf = keys.len();
    let mut chosen = None;
    for mode in 0..3 {
      let mut sc: Scope = keys.iter().cloned().zip(args[..nf].iter().copied()).collect();
      for (q, &a) in params.iter().zip(&args[nf..]) {
        let fix = match mode {
          0 => false,
          1 => q.ty.is_con("Nat"),
          _ => true,
        };
        let e = if fix { p.lg.fix_typed(cx, &q.ty, a)? } else { a };
        sc.push((q.name.clone(), e));
      }
      if p.lg.term(cx, body, &sc, &[])? == opened {
        chosen = Some(sc);
        break;
      }
    }
    let Some(sc) = chosen else {
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        let sc: Scope = keys.iter().cloned().zip(args[..nf].iter().copied()).chain(params.iter().zip(&args[nf..]).map(|(q, &a)| (q.name.clone(), a))).collect();
        let t = p.lg.term(cx, body, &sc, &[])?;
        eprintln!("[walk] {}: term {} body {}", d.name, p.lg.env.show(cx, t), p.lg.env.show(cx, opened));
      }
      return kerr(format!("{}: the walk's term is not the def's body", d.name));
    };
    let mut w = Walk { ty: self, sp, term_only: false };
    let (t, pt) = w.expr(p, cx, c, body, &sc, &[])?;
    debug_assert_eq!(t, opened);
    let pt = pt.ok_or_else(|| KernelError(format!("{}: the body has no type fact", d.name)))?;
    let ret = subst(&d.ret, &sp.m);
    match eq {
      Some(eq) => transport(p, cx, c, &ret, call, opened, eq, pt),
      None => {
        let h = p.lg.type_hyp(cx, &ret, call)?.unwrap();
        let hh = pf::holds(&p.lg.env, cx, h)?;
        let target = pf::im(&p.lg.env, cx, c.g, hh)?;
        Ok(p.lg.env.conv(cx, target, pt))
      }
    }
  }

  /// The fixed lemma of a field: `(IMPLIES (p x) [(IMPLIES (test x)] (pk (field_k x))))`,
  /// by the predicate's definition at `x` (its unfolding), the test deciding
  /// its cases, the field's conjunct taken.
  #[allow(clippy::too_many_arguments)]
  fn field_lemma(&mut self, p: &mut Prover<'_, '_>, key: &str, cn: &str, k: usize, ty: &Ty, fty: &Ty, single: bool) -> KResult<u32> {
    let thm = format!("tyw_{}", mangle(key));
    if p.lg.env.has_thm(&thm) {
      return Ok(p.lg.env.thm_id(&thm));
    }
    let obj = p.lg.obj();
    let mut cx = Ctx::new(&p.lg.env, vec![VarInfo { name: "x0".into(), sort: obj, bound: false }]);
    let cx = &mut cx;
    let x = cx.var(0);
    let h = p.lg.type_hyp(cx, ty, x)?.unwrap();
    let test = p.lg.ctor_test(cx, cn, x)?;
    let fx = p.lg.field(cx, cn, k, x)?;
    let target = p.lg.type_hyp(cx, fty, fx)?.unwrap();
    let env = &p.lg.env;
    let tru = cx.app_n(env, "tru", &[])?;
    let c0 = Context::of(env, cx, tru)?;
    let hh = pf::holds(env, cx, h)?;
    let c1 = c0.extend(env, cx, hh)?;
    let c2 = if single { c1.clone() } else {
      let ht = pf::holds(env, cx, test)?;
      c1.extend(env, cx, ht)?
    };
    // holds (body of p at x)
    let Node::App(pid, _) = cx.node(h).clone() else { return kerr("internal: a predicate") };
    let pname = env.terms[pid as usize].name.clone();
    let ph = c2.find(hh).unwrap();
    let (mut cur, mut q) = if env.has_thm(&format!("{pname}_def")) {
      let th = &env.thms[env.thm_id(&format!("{pname}_def")) as usize];
      let vn = th.var_names[0].clone();
      let eqn = env.use_thm(cx, &format!("{pname}_def"), &[], &[(vn.as_str(), x)], None)?;
      let body = cx.concl_rhs(eqn, env);
      let eqn = pf::a1i(env, cx, eqn, c2.g)?;
      let eqc = env.use_thm(cx, "eqcomd", &[eqn], &[], None)?;
      (body, env.use_thm(cx, "holds_eq", &[eqc, ph], &[], None)?)
    } else {
      let body = env.unfold(cx, h, None)?;
      let hb = pf::holds(env, cx, body)?;
      let tg = pf::im(env, cx, c2.g, hb)?;
      (body, env.conv(cx, tg, ph))
    };
    let if_t = env.term_id("IF");
    let mut c3 = c2.clone();
    let found = loop {
      let env = &p.lg.env;
      let hc = pf::holds(env, cx, cur)?;
      c3.facts.push((hc, q));
      if let Some(r) = c3.holds_fact(env, cx, target)? {
        break r;
      }
      let Node::App(t, xs) = cx.node(cur).clone() else { return kerr(format!("the fixed lemma {key}: no case of the predicate gives the field")) };
      if t != if_t {
        return kerr(format!("the fixed lemma {key}: no case of the predicate gives the field"));
      }
      if let Some(pa) = c3.holds_fact(env, cx, xs[0])? {
        q = env.use_thm(cx, "IF_mp", &[q, pa], &[], None)?;
        cur = xs[1];
        continue;
      }
      let ha = pf::holds(env, cx, xs[0])?;
      let na = pf::not(env, cx, ha)?;
      if let Some(pn) = c3.find(na) {
        q = env.use_thm(cx, "IF_nmp", &[q, pn], &[], None)?;
        cur = xs[2];
        continue;
      }
      // another constructor's tag: `(EQUAL (CAR x) 'lit)` where the test says
      // `(EQUAL (CAR x) 'add)`, false as the symbols differ
      let tag = p.lg.tag(cx, cn)?;
      let car = cx.app_n(&p.lg.env, "CAR", &[x])?;
      let is = cx.app_n(&p.lg.env, "EQUAL", &[car, tag])?;
      let other = match cx.node(xs[0]).clone() {
        Node::App(e, ys) if e == p.lg.env.term_id("EQUAL") && ys[0] == car => ys[1],
        _ => return kerr(format!("the fixed lemma {key}: the predicate's case is not decided by the test")),
      };
      let pis = c3.holds_fact(&p.lg.env, cx, is)?.ok_or_else(|| KernelError(format!("the fixed lemma {key}: no tag fact")))?;
      let Some(tne) = p.tag_ne(cx, tag, other)? else { return kerr(format!("the fixed lemma {key}: the tags are not shown distinct")) };
      let env = &p.lg.env;
      let pcar = env.use_thm(cx, "holds_EQUAL", &[pis], &[], None)?;
      let rw: HashMap<E, (E, P)> = [(car, (tag, pcar))].into();
      let (_, e1) = pf::congr(env, cx, c3.g, xs[0], &rw)?.ok_or_else(|| KernelError("internal: tag congruence".into()))?;
      let e2 = env.use_mp(cx, "EQUAL_f", &[tne])?;
      let e2 = pf::a1i(env, cx, e2, c3.g)?;
      let e = env.use_thm(cx, "eqtrd", &[e1, e2], &[], None)?;
      let hn = env.use_thm(cx, "NOT_holds", &[e], &[], None)?;
      let pn = env.use_thm(cx, "NOT_hd", &[hn], &[], None)?;
      q = env.use_thm(cx, "IF_nmp", &[q, pn], &[], None)?;
      cur = xs[2];
    };
    // the hypotheses discharged, innermost first
    let mut pr = found;
    if !single {
      let imp = cx.app_n(&p.lg.env, "IMPLIES", &[test, target])?;
      pr = implies_intro(p, cx, &c1, test, target, pr)?;
      pr = implies_intro(p, cx, &c0, h, imp, pr)?;
    } else {
      pr = implies_intro(p, cx, &c0, h, target, pr)?;
    }
    let pr = p.lg.env.use_thm(cx, "trud", &[pr], &[], None)?;
    let id = p.lg.env.add_thm(&thm, cx, pr, false)?;
    self.fixed.insert(key.into(), id);
    Ok(id)
  }

  /// A fixed lemma: `goal` over `n` variables, proved once by the closing
  /// step (with `induct`, by the induction following that def at the variables).
  fn fixed(&mut self, p: &mut Prover<'_, '_>, key: &str, n: usize, induct: Option<u32>, build: &dyn Fn(&mut Logic<'_>, &mut Ctx, &[E]) -> KResult<E>) -> KResult<u32> {
    let thm = format!("tyw_{}", mangle(key));
    if p.lg.env.has_thm(&thm) {
      return Ok(p.lg.env.thm_id(&thm));
    }
    let obj = p.lg.obj();
    let vars: Vec<VarInfo> = (0..n).map(|i| VarInfo { name: format!("x{i}"), sort: obj, bound: false }).collect();
    let mut cx = Ctx::new(&p.lg.env, vars);
    let xs: Vec<E> = (0..n).map(|i| cx.var(i)).collect();
    let goal = build(p.lg, &mut cx, &xs)?;
    // (a predicate built by the walk is a def the prover learns first)
    p.refresh_defs();
    let tru = cx.app_n(&p.lg.env, "tru", &[])?;
    let c0 = Context::of(&p.lg.env, &mut cx, tru)?;
    let saved = p.isolate();
    p.st.budget = 50_000;
    let r = match induct {
      Some(f) => p.induct_def(&mut cx, goal, f, &xs),
      None => p.prove_leaf(&mut cx, &c0, goal),
    };
    p.unisolate(saved);
    match r? {
      Ok(pr) => {
        let pr = if induct.is_some() { pr } else { p.lg.env.use_thm(&mut cx, "trud", &[pr], &[], None)? };
        let id = p.lg.env.add_thm(&thm, &mut cx, pr, false)?;
        self.fixed.insert(key.into(), id);
        Ok(id)
      }
      Err(st) => kerr(format!("the fixed lemma {key} is stuck at {}", p.lg.env.show(&cx, st))),
    }
  }
}

/// The lemma's statement at `args`: the hypotheses (per value parameter), the
/// conclusion, and the whole `(IMPLIES h1 .. c)`.
#[allow(clippy::too_many_arguments)]
fn statement(p: &mut Prover<'_, '_>, cx: &mut Ctx, f: u32, d: &Def, m: &Inst, funs: &[E], args: &[E], with_hyps: bool) -> KResult<(Vec<Option<E>>, E, E)> {
  let all: Vec<E> = funs.iter().chain(args).copied().collect();
  let call = cx.app(&p.lg.env, f, &all)?;
  let Some(concl) = p.lg.type_hyp(cx, &subst(&d.ret, m), call)? else { return kerr(format!("{}: its result type has no predicate", d.name)) };
  let mut hyps = vec![];
  for (q, &a) in d.value_params().zip(args) {
    hyps.push(if with_hyps { p.lg.type_hyp(cx, &subst(&q.ty, m), a)? } else { None });
  }
  let mut g = concl;
  for &h in hyps.iter().rev().flatten() {
    g = cx.app_n(&p.lg.env, "IMPLIES", &[h, g])?;
  }
  Ok((hyps, concl, g))
}

/// `G -> holds c` from a closed lemma `holds (IMPLIES h1 .. c)` at `args` and
/// the proofs of `G -> holds hi`.
fn apply(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, thm: u32, args: &[E], hps: &[P]) -> KResult<P> {
  let env = &p.lg.env;
  let th = &env.thms[thm as usize];
  let sub: Vec<(String, E)> = th.var_names.iter().cloned().zip(args.iter().copied()).collect();
  let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
  let q = env.use_thm(cx, &th.name.clone(), &[], &sub, None)?;
  let q = pf::a1i(env, cx, q, c.g)?;
  mp_chain(p, cx, q, hps)
}

fn mp_chain(p: &mut Prover<'_, '_>, cx: &mut Ctx, mut q: P, hps: &[P]) -> KResult<P> {
  for &h in hps {
    q = p.lg.env.use_thm(cx, "IMPLIES_mp", &[q, h], &[], None)?;
  }
  Ok(q)
}

/// `G -> holds (p to)` from `G -> to = from` and `G -> holds (p from)`, `p` the predicate of `ty`.
#[allow(clippy::too_many_arguments)]
fn transport(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, ty: &Ty, to: E, from: E, eq: P, pfrom: P) -> KResult<P> {
  let hto = p.lg.type_hyp(cx, ty, to)?.unwrap();
  let hfrom = p.lg.type_hyp(cx, ty, from)?.unwrap();
  let env = &p.lg.env;
  let rw: HashMap<E, (E, P)> = [(to, (from, eq))].into();
  let Some((h2, peq)) = pf::congr(env, cx, c.g, hto, &rw)? else { return kerr("internal: transport") };
  if h2 != hfrom {
    return kerr("internal: transport to another predicate");
  }
  env.use_thm(cx, "holds_eq", &[peq, pfrom], &[], None)
}

/// `G -> holds (IMPLIES a b)` from a proof of `holds b` under `G /\ holds a`
/// (as `Prover::implies_intro`).
fn implies_intro(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, a: E, b: E, pb: P) -> KResult<P> {
  let env = &p.lg.env;
  let (tru, nil) = (cx.app_n(env, "T", &[])?, cx.app_n(env, "NIL", &[])?);
  let x = cx.app_n(env, "IF", &[b, tru, nil])?;
  let ha = pf::holds(env, cx, a)?;
  let nha = pf::not(env, cx, ha)?;
  let fa = env.use_thm(cx, "anr", &[], &[("a", c.g), ("b", ha)], None)?;
  let e1 = env.use_thm(cx, "IF_hd", &[pb], &[("b", tru), ("c", nil)], None)?;
  let e2 = env.use_thm(cx, "IF_hd", &[fa], &[("b", x), ("c", tru)], None)?;
  let e = pf::eqtrd(env, cx, Some(e2), Some(e1))?.unwrap();
  let h1 = env.use_thm(cx, "holds_eqT", &[e], &[], None)?;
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

/// The instance of a callee's type variables at a call: its parameter types
/// and result type matched against the call's.
fn match_ty(pat: &Ty, t: &Ty, m: &mut Inst) -> bool {
  match (pat, t) {
    (Ty::Tv(v), _) => match m.get(v) {
      Some(u) => u == t,
      None => {
        m.insert(v.clone(), t.clone());
        true
      }
    },
    (Ty::Con(a, xs), Ty::Con(b, ys)) => a == b && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| match_ty(x, y, m)),
    _ => pat == t,
  }
}

struct Walk<'w, 's> {
  ty: &'w mut Typing,
  sp: &'w Spec<'s>,
  /// Only the terms (a branch that a fact rules out).
  term_only: bool,
}

impl Walk<'_, '_> {
  fn hyp(&self, p: &mut Prover<'_, '_>, cx: &mut Ctx, ty: &Ty, t: E) -> KResult<Option<E>> { p.lg.type_hyp(cx, &subst(ty, &self.sp.m), t) }

  fn fact(&self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, h: E) -> KResult<Option<P>> { c.holds_fact(&p.lg.env, cx, h) }

  /// The test `t` decided by a fact: `holds t` (true) or `~ holds t` (false).
  fn decided(&self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<(bool, P)>> {
    let env = &p.lg.env;
    if let Some(q) = c.holds_fact(env, cx, t)? {
      return Ok(Some((true, q)));
    }
    let ht = pf::holds(env, cx, t)?;
    let nt = pf::not(env, cx, ht)?;
    if let Some(q) = c.find(nt) {
      return Ok(Some((false, q)));
    }
    let n = cx.app_n(env, "NOT", &[t])?;
    if let Some(q) = c.holds_fact(env, cx, n)? {
      return Ok(Some((false, env.use_thm(cx, "NOT_hd", &[q], &[], None)?)));
    }
    Ok(None)
  }

  /// The term of `e` and, if its type has a predicate, `G -> holds (p term)`.
  /// A failure names the innermost form it happened at (`[at (cons ..)]`).
  fn expr(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, e: &Expr, sc: &Scope, known: &[(E, Sym)]) -> KResult<(E, Option<P>)> {
    self.expr_at(p, cx, c, e, sc, known).map_err(|mut err| {
      if !err.0.contains(AT) {
        err.0 = format!("{}{AT}{}]", err.0, form(e));
      }
      err
    })
  }

  fn expr_at(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, e: &Expr, sc: &Scope, known: &[(E, Sym)]) -> KResult<(E, Option<P>)> {
    if self.term_only {
      return Ok((p.lg.term(cx, e, sc, known)?, None));
    }
    self.ty.steps += 1;
    // (a type with no predicate: nothing to prove)
    let dummy = p.lg.bool(cx, false)?;
    if self.hyp(p, cx, &e.ty, dummy)?.is_none() {
      return Ok((p.lg.term(cx, e, sc, known)?, None));
    }
    match &e.k {
      ExprK::Var(n) => {
        let t = sc.iter().rev().find(|(m, _)| m == n).map(|(_, e)| *e).ok_or_else(|| KernelError(format!("unbound variable {n}")))?;
        let h = self.hyp(p, cx, &e.ty, t)?.unwrap();
        if let Some(q) = self.fact(p, cx, c, h)? {
          return Ok((t, Some(q)));
        }
        // a parameter fixed by its type (a def admitted by a measure): (IF (p v) v d)
        if let Node::App(i, xs) = cx.node(t).clone() {
          if i == p.lg.env.term_id("IF") && self.hyp(p, cx, &e.ty, xs[1])? == Some(xs[0]) {
            if let Some(q) = self.fact(p, cx, c, xs[0])? {
              let eq = p.lg.env.use_thm(cx, "IF_hd", &[q], &[("b", xs[1]), ("c", xs[2])], None)?;
              return Ok((t, Some(transport(p, cx, c, &subst(&e.ty, &self.sp.m), t, xs[1], eq, q)?)));
            }
            // (no fact for v, as in a lemma without hypotheses: by cases, v
            // when (p v), else d, the type's inhabitant)
            let ty = subst(&e.ty, &self.sp.m);
            let (h, v) = (xs[0], xs[1]);
            let ty2 = ty.clone();
            let key = format!("inh/{}", Logic::type_key(&ty));
            let id = self.ty.fixed(p, &key, 0, None, &|lg, cx, _| {
              let d = lg.inhabitant(cx, &ty2, &mut vec![])?.ok_or_else(|| KernelError("internal: no inhabitant".into()))?;
              Ok(lg.type_hyp(cx, &ty2, d)?.unwrap())
            })?;
            let r = self.split(p, cx, c, &ty, h, &mut |w, p, cx, c, br| {
              if br {
                Ok((v, w.fact(p, cx, c, h)?))
              } else {
                // (the inhabitant is built as fix_typed built it: the same term)
                Ok((xs[2], Some(apply(p, cx, c, id, &[], &[])?)))
              }
            })?;
            if r.0 == t {
              return Ok(r);
            }
          }
        }
        // (no fact: an error only where one is needed, as a lemma without
        // hypotheses has none for its parameters)
        Ok((t, None))
      }
      ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => {
        let t = p.lg.term(cx, e, sc, known)?;
        let ty = subst(&e.ty, &self.sp.m);
        let key = format!("lit/{}/{}", Logic::type_key(&ty), p.lg.env.show(cx, t));
        let lit = e.clone();
        let id = self.ty.fixed(p, &key, 0, None, &|lg, cx, _| {
          let t = lg.term(cx, &lit, &vec![], &[])?;
          Ok(lg.type_hyp(cx, &ty, t)?.unwrap())
        })?;
        Ok((t, Some(apply(p, cx, c, id, &[], &[])?)))
      }
      ExprK::Ctor { name, args } => {
        let mut xs = vec![];
        let mut pfs = vec![];
        for a in args {
          let (x, q) = self.expr(p, cx, c, a, sc, known)?;
          xs.push(x);
          pfs.push(q);
        }
        // a value rebuilt from its own fields is the value (as Logic::term)
        for (y, cn) in known {
          if cn == name && !xs.is_empty() {
            let mut same = true;
            for (k, &a) in xs.iter().enumerate() {
              if p.lg.field(cx, cn, k, *y)? != a {
                same = false;
                break;
              }
            }
            if same {
              let h = self.hyp(p, cx, &e.ty, *y)?.unwrap();
              let q = self.fact(p, cx, c, h)?.ok_or_else(|| KernelError(format!("{}: no type fact for a rebuilt value", self.sp.def.name)))?;
              return Ok((*y, Some(q)));
            }
          }
        }
        let t = p.lg.ctor_term(cx, name, &xs)?;
        let ety = subst(&e.ty, &self.sp.m);
        let ftys = field_types(p.lg, name, &ety);
        let key = format!("ctor/{}/{name}", Logic::type_key(&ety));
        let (cn, ety2, ftys2) = (name.clone(), ety.clone(), ftys.clone());
        let id = self.ty.fixed(p, &key, xs.len(), None, &|lg, cx, vs| {
          let t = lg.ctor_term(cx, &cn, vs)?;
          let mut g = lg.type_hyp(cx, &ety2, t)?.unwrap();
          for (k, fty) in ftys2.iter().enumerate().rev() {
            if let Some(h) = lg.type_hyp(cx, fty, vs[k])? {
              g = cx.app_n(&lg.env, "IMPLIES", &[h, g])?;
            }
          }
          Ok(g)
        })?;
        let mut hps = vec![];
        for (k, fty) in ftys.iter().enumerate() {
          if p.lg.type_hyp(cx, fty, xs[k])?.is_some() {
            hps.push(pfs[k].ok_or_else(|| KernelError(format!("{}: no type fact for field {k} of {name}", self.sp.def.name)))?);
          }
        }
        Ok((t, Some(apply(p, cx, c, id, &xs, &hps)?)))
      }
      ExprK::If(cnd, a, b) => {
        let tc = p.lg.term(cx, cnd, sc, known)?;
        let ty = subst(&e.ty, &self.sp.m);
        self.split(p, cx, c, &ty, tc, &mut |w, p, cx, c, br| {
          let x = if br { a } else { b };
          w.expr(p, cx, c, x, sc, known)
        })
      }
      ExprK::Let { name, value, body } => {
        let (v, pv) = self.expr(p, cx, c, value, sc, known)?;
        let mut sc2 = sc.clone();
        sc2.push((name.clone(), v));
        let mut c2 = c.clone();
        if let Some(q) = pv {
          let h = self.hyp(p, cx, &value.ty, v)?.unwrap();
          let hh = pf::holds(&p.lg.env, cx, h)?;
          c2.facts.push((hh, q));
        }
        self.expr(p, cx, &c2, body, &sc2, known)
      }
      ExprK::Match { scrut, clauses } => {
        let (s, ps) = self.expr(p, cx, c, scrut, sc, known)?;
        let mut c1 = c.clone();
        if let Some(q) = ps {
          let h = self.hyp(p, cx, &scrut.ty, s)?.unwrap();
          let hh = pf::holds(&p.lg.env, cx, h)?;
          c1.facts.push((hh, q));
        }
        let ty = subst(&e.ty, &self.sp.m);
        self.clauses(p, cx, &c1, &ty, s, clauses, 0, sc, known)
      }
      ExprK::Call { name, targs, args } => {
        let prog = p.lg.prog;
        let g: &Def = &prog.defs[name];
        // the function terms of the template arguments (as `Logic::term`)
        let mut funs = vec![];
        for (k, ta) in targs.iter().enumerate() {
          let pty = g.params.iter().find(|q| Some(&q.name) == g.templates.get(k)).map(|q| q.ty.clone()).ok_or_else(|| KernelError(format!("{name}: template argument {k}")))?;
          funs.extend(p.lg.targ_funs(cx, ta, &pty, sc)?);
        }
        let mut xs = vec![];
        let mut pfs = vec![];
        for a in args {
          let (x, q) = self.expr(p, cx, c, a, sc, known)?;
          xs.push(x);
          pfs.push(q);
        }
        // a non-recursive higher-order def called with known functions (defs
        // or lambdas): its body walked at the call, the functions' results
        // typed where they are called (the def's own lemma has no hypothesis
        // about its function parameters, so says nothing about their results)
        let known_funs = !targs.is_empty() && targs.iter().all(|t| matches!(t, crate::elab::Targ::Def(_) | crate::elab::Targ::Lam { .. }));
        if known_funs && *name != self.sp.def.name && !self.sp.group.contains(name) && !p.admit(name)?.recursive {
          let mut m2 = Inst::new();
          for (q, a) in g.value_params().zip(args) {
            if !match_ty(&q.ty, &subst(&a.ty, &self.sp.m), &mut m2) {
              return kerr(format!("{}: the call of {name} is not at an instance of its type", self.sp.def.name));
            }
          }
          let _ = match_ty(&g.ret, &subst(&e.ty, &self.sp.m), &mut m2);
          let gterm = p.lg.st.defs[name].term;
          let all: Vec<E> = funs.iter().chain(&xs).copied().collect();
          let call = cx.app(&p.lg.env, gterm, &all)?;
          let mut c2 = c.clone();
          for (a, (&x, q)) in args.iter().zip(xs.iter().zip(&pfs)) {
            if let Some(q) = q {
              let h = self.hyp(p, cx, &a.ty, x)?.unwrap();
              let hh = pf::holds(&p.lg.env, cx, h)?;
              c2.facts.push((hh, *q));
            }
          }
          let sp2 = Spec { def: g, f: gterm, m: m2, hyps: true, group: vec![], caps: vec![] };
          let q = self.ty.body(p, cx, &c2, &sp2, call, &all)?;
          return Ok((call, Some(q)));
        }
        // a recursive higher-order def called with known functions: its
        // lemma at them (the generic one says nothing of their results)
        if known_funs && *name != self.sp.def.name && !self.sp.group.contains(name) && g.group.is_empty() && p.admit(name)?.recursive {
          let mut m2 = Inst::new();
          for (q, a) in g.value_params().zip(args) {
            if !match_ty(&q.ty, &subst(&a.ty, &self.sp.m), &mut m2) {
              return kerr(format!("{}: the call of {name} is not at an instance of its type", self.sp.def.name));
            }
          }
          let _ = match_ty(&g.ret, &subst(&e.ty, &self.sp.m), &mut m2);
          let id = self.ty.fun_lemma(p, name, targs, &m2).map_err(|e| KernelError(format!("no lemma for the callee {}: {}", inst_key(name, &m2), e.0)))?;
          let gterm = p.lg.st.defs[name].term;
          let (hyps, _, goal) = statement(p, cx, gterm, g, &m2, &funs, &xs, true)?;
          let mut hps = vec![];
          for (k, h) in hyps.iter().enumerate() {
            if h.is_some() {
              hps.push(pfs[k].ok_or_else(|| KernelError(format!("{}: no type fact for argument {} of {name}", self.sp.def.name, k + 1)))?);
            }
          }
          let all: Vec<E> = funs.iter().chain(&xs).copied().collect();
          let t = cx.app(&p.lg.env, gterm, &all)?;
          return Ok((t, Some(apply_matched(p, cx, c, id, goal, &hps)?)));
        }
        let (thm_or_ih, m2, gterm, with_hyps) = if *name == self.sp.def.name {
          (None, self.sp.m.clone(), self.sp.f, self.sp.hyps)
        } else if self.sp.group.contains(name) {
          (None, self.sp.m.clone(), p.lg.st.defs[name].term, self.sp.hyps)
        } else {
          let mut m2 = Inst::new();
          for (q, a) in g.value_params().zip(args) {
            if !match_ty(&q.ty, &subst(&a.ty, &self.sp.m), &mut m2) {
              return kerr(format!("{}: the call of {name} is not at an instance of its type", self.sp.def.name));
            }
          }
          let _ = match_ty(&g.ret, &subst(&e.ty, &self.sp.m), &mut m2);
          // (a callee whose lemma does not exist: neither does this one, as far as the walk goes)
          let (id, h) = self.ty.lemma(p, name, &m2).map_err(|e| if absent(p, name, &e.0) { KernelError(format!("no lemma for the callee {}: {}", inst_key(name, &m2), e.0)) } else { e })?;
          (Some(id), m2, p.lg.st.defs[name].term, h)
        };
        let (hyps, _, goal) = statement(p, cx, gterm, g, &m2, &funs, &xs, with_hyps)?;
        let mut hps = vec![];
        for (k, h) in hyps.iter().enumerate() {
          if h.is_some() {
            hps.push(pfs[k].ok_or_else(|| KernelError(format!("{}: no type fact for argument {} of {name}", self.sp.def.name, k + 1)))?);
          }
        }
        let all: Vec<E> = funs.iter().chain(&xs).copied().collect();
        let t = cx.app(&p.lg.env, gterm, &all)?;
        let q = match thm_or_ih {
          Some(id) => apply(p, cx, c, id, &all, &hps)?,
          None => {
            // the induction hypothesis at this call
            let mut goal = goal;
            let mut cps = vec![];
            for &h in self.sp.caps.iter().rev() {
              goal = cx.app_n(&p.lg.env, "IMPLIES", &[h, goal])?;
            }
            for &h in &self.sp.caps {
              cps.push(self.fact(p, cx, c, h)?.ok_or_else(|| KernelError(format!("{}: no fact for a captured value", self.sp.def.name)))?);
            }
            cps.extend(hps);
            let hg = pf::holds(&p.lg.env, cx, goal)?;
            let ih = c.find(hg).ok_or_else(|| KernelError(format!("{}: no induction hypothesis at the recursive call {}", self.sp.def.name, p.lg.env.show(cx, t))))?;
            mp_chain(p, cx, ih, &cps)?
          }
        };
        Ok((t, Some(q)))
      }
      ExprK::Prim { op: Prim::Size, .. } => {
        // `(z_<key> x)`, a Nat by the size function's lemma (`Prover::infer_size`),
        // or ZERO for a type without a size
        let t = p.lg.term(cx, e, sc, known)?;
        let Node::App(z, xs) = cx.node(t).clone() else { unreachable!() };
        let zn = p.lg.env.terms[z as usize].name.clone();
        if xs.is_empty() {
          let id = self.ty.fixed(p, "lit/Nat/ZERO", 0, None, &|lg, cx, _| {
            let t = cx.app_n(&lg.env, "ZERO", &[])?;
            Ok(lg.type_hyp(cx, &crate::types::nat(), t)?.unwrap())
          })?;
          return Ok((t, Some(apply(p, cx, c, id, &[], &[])?)));
        }
        // (proved here if not yet: a non-recursive def's walk can come
        // before the size lemmas in `Prover::refresh_defs`)
        let thm = format!("{zn}_type");
        if !p.lg.env.has_thm(&thm) {
          p.refresh_defs();
          p.infer_size(z);
        }
        if !p.lg.env.has_thm(&thm) {
          return kerr(format!("{}: the size function {zn} has no lemma", self.sp.def.name));
        }
        let id = p.lg.env.thm_id(&thm);
        Ok((t, Some(apply(p, cx, c, id, &xs, &[])?)))
      }
      ExprK::Prim { op: Prim::Print, .. } => kerr("print is not in the Rust logic yet"),
      ExprK::Prim { op, args, nty } => {
        let mut xs = vec![];
        let mut pfs = vec![];
        for a in args {
          let (x, q) = self.expr(p, cx, c, a, sc, known)?;
          xs.push(x);
          pfs.push(q);
        }
        let ety = subst(&e.ty, &self.sp.m);
        let nat = subst(nty.as_ref().unwrap_or(&e.ty), &self.sp.m).is_con("Nat");
        if matches!(op, Prim::Div | Prim::Mod) && nat {
          p.ensure_div(*op == Prim::Div)?;
        }
        let t = p.lg.prim(cx, *op, &xs, nat)?;
        let atys: Vec<Ty> = args.iter().map(|a| subst(&a.ty, &self.sp.m)).collect();
        // (a literal factor of a product stays in the lemma: `(* 2 x)` is
        // linear, the closing step proves it; `(* x y)` is not)
        let lits: Vec<Option<Expr>> = args.iter().map(|a| (*op == Prim::Mul && matches!(a.k, ExprK::Num(_))).then(|| a.clone())).collect();
        let shown: Vec<String> = atys.iter().zip(&lits).zip(&xs).map(|((t, l), &x)| if l.is_some() { p.lg.env.show(cx, x) } else { Logic::type_key(t) }).collect();
        let key = format!("prim/{}/{nat}/{}/{}", op.name(), shown.join(","), Logic::type_key(&ety));
        let (op2, atys2, ety2, lits2) = (*op, atys.clone(), ety.clone(), lits.clone());
        // (Nat division and remainder: by the induction following them)
        let induct = if matches!(op, Prim::Div | Prim::Mod) && nat { p.lg.st.divs.get(&(*op == Prim::Div)).copied() } else { None };
        let nv = lits.iter().filter(|l| l.is_none()).count();
        let id = self.ty.fixed(p, &key, nv, induct, &|lg, cx, vs| {
          let mut all = vec![];
          let mut it = vs.iter();
          for l in &lits2 {
            all.push(match l {
              Some(l) => lg.term(cx, l, &vec![], &[])?,
              None => *it.next().unwrap(),
            });
          }
          let t = lg.prim(cx, op2, &all, nat)?;
          let mut g = lg.type_hyp(cx, &ety2, t)?.unwrap();
          for (k, aty) in atys2.iter().enumerate().rev() {
            if lits2[k].is_none() {
              if let Some(h) = lg.type_hyp(cx, aty, all[k])? {
                g = cx.app_n(&lg.env, "IMPLIES", &[h, g])?;
              }
            }
          }
          Ok(g)
        })?;
        let mut hps = vec![];
        let mut vars = vec![];
        for (k, aty) in atys.iter().enumerate() {
          if lits[k].is_some() {
            continue;
          }
          vars.push(xs[k]);
          if p.lg.type_hyp(cx, aty, xs[k])?.is_some() {
            hps.push(pfs[k].ok_or_else(|| KernelError(format!("{}: no type fact for argument {} of {}", self.sp.def.name, k + 1, op.name())))?);
          }
        }
        Ok((t, Some(apply(p, cx, c, id, &vars, &hps)?)))
      }
      // a function parameter's or a method's result: no fact (the lemma has
      // no hypothesis about the function), an error only where one is needed
      // (a function parameter bound to a known function, a lambda term, in
      // a higher-order def's body walked at its call: the result's type
      // fact by the closing step, the arguments' facts assumed)
      ExprK::TCall { param, args } if sc.iter().rev().find(|(m, _)| m == param).map(|(_, f)| *f).is_some_and(|f| matches!(cx.node(f), Node::App(l, _) if *l == p.lg.env.term_id("lam"))) => {
        let t = p.lg.term(cx, e, sc, known)?;
        let mut c2 = c.clone();
        // (the type facts of the values the lambda captures, split as the arguments')
        for &h in &self.sp.caps {
          if let Some(q) = self.fact(p, cx, c, h)? {
            let hh = pf::holds(&p.lg.env, cx, h)?;
            p.add_fact_saturated(cx, &mut c2, hh, q)?;
          }
        }
        for a in args {
          let (x, q) = self.expr(p, cx, c, a, sc, known)?;
          if let Some(q) = q {
            let h = self.hyp(p, cx, &a.ty, x)?.unwrap();
            let hh = pf::holds(&p.lg.env, cx, h)?;
            p.add_fact_saturated(cx, &mut c2, hh, q)?;
          }
        }
        let h = self.hyp(p, cx, &e.ty, t)?.unwrap();
        let saved = p.isolate();
        p.st.budget = 20_000;
        let r = p.prove(cx, &c2, h);
        p.unisolate(saved);
        match r {
          Ok(Ok(q)) => Ok((t, Some(q))),
          r => {
            if std::env::var("PROVABLE_DEBUG").is_ok() {
              let why = match r { Ok(Err(st)) => format!("stuck at {}", p.lg.env.show(cx, st)), Err(e) => e.0, _ => String::new() };
              eprintln!("[walk] {}: the result of {param} at {}: {why}", self.sp.def.name, p.lg.env.show(cx, t));
            }
            Ok((t, None))
          }
        }
      }
      ExprK::TCall { .. } | ExprK::ICall { .. } => Ok((p.lg.term(cx, e, sc, known)?, None)),
    }
  }

  /// `(IF t a b)` of type `ty`: each branch under its test (one, when a fact
  /// decides the test); `branch(true)` gives `a`, `branch(false)` gives `b`.
  #[allow(clippy::type_complexity)]
  fn split(
    &mut self,
    p: &mut Prover<'_, '_>,
    cx: &mut Ctx,
    c: &Context,
    ty: &Ty,
    t: E,
    branch: &mut dyn FnMut(&mut Self, &mut Prover<'_, '_>, &mut Ctx, &Context, bool) -> KResult<(E, Option<P>)>,
  ) -> KResult<(E, Option<P>)> {
    if self.term_only {
      let (a, _) = branch(self, p, cx, c, true)?;
      let (b, _) = branch(self, p, cx, c, false)?;
      return Ok((cx.app_n(&p.lg.env, "IF", &[t, a, b])?, None));
    }
    let env = &p.lg.env;
    let ht = pf::holds(env, cx, t)?;
    let nht = pf::not(env, cx, ht)?;
    if let Some((v, q)) = self.decided(p, cx, c, t)? {
      // (the other branch: its term only)
      let (x, px) = branch(self, p, cx, c, v)?;
      let other = self.other_term(p, cx, c, v, branch)?;
      let (a, b) = if v { (x, other) } else { (other, x) };
      let te = cx.app_n(&p.lg.env, "IF", &[t, a, b])?;
      let eq = p.lg.env.use_thm(cx, if v { "IF_hd" } else { "IF_nhd" }, &[q], &[("b", a), ("c", b)], None)?;
      let px = px.ok_or_else(|| KernelError("no type fact for a branch".into()))?;
      return Ok((te, Some(transport(p, cx, c, ty, te, x, eq, px)?)));
    }
    let ct = c.extend(&p.lg.env, cx, ht)?;
    let (a, pa) = branch(self, p, cx, &ct, true)?;
    let cf = c.extend(&p.lg.env, cx, nht)?;
    let (b, pb) = branch(self, p, cx, &cf, false)?;
    let te = cx.app_n(&p.lg.env, "IF", &[t, a, b])?;
    let (pa, pb) = (pa.ok_or_else(|| KernelError("no type fact for a branch".into()))?, pb.ok_or_else(|| KernelError("no type fact for a branch".into()))?);
    let qa = ct.find(ht).unwrap();
    let ea = p.lg.env.use_thm(cx, "IF_hd", &[qa], &[("b", a), ("c", b)], None)?;
    let qa = transport(p, cx, &ct, ty, te, a, ea, pa)?;
    let qb = cf.find(nht).unwrap();
    let eb = p.lg.env.use_thm(cx, "IF_nhd", &[qb], &[("b", a), ("c", b)], None)?;
    let qb = transport(p, cx, &cf, ty, te, b, eb, pb)?;
    let env = &p.lg.env;
    let et = env.use_thm(cx, "exp", &[qa], &[], None)?;
    let ef = env.use_thm(cx, "exp", &[qb], &[], None)?;
    Ok((te, Some(env.use_thm(cx, "casesd", &[et, ef], &[], None)?)))
  }

  /// The term of the branch not taken (walked in a context where nothing is
  /// required of it: its proof is dropped, its failures ignored for the term).
  fn other_term(
    &mut self,
    p: &mut Prover<'_, '_>,
    cx: &mut Ctx,
    c: &Context,
    v: bool,
    branch: &mut dyn FnMut(&mut Self, &mut Prover<'_, '_>, &mut Ctx, &Context, bool) -> KResult<(E, Option<P>)>,
  ) -> KResult<E> {
    // the walk of the other branch may fail (its facts are contradictory, an
    // induction hypothesis is missing there); the term is what matters
    let steps = self.ty.steps;
    let saved = std::mem::replace(&mut self.term_only, true);
    let r = branch(self, p, cx, c, !v);
    self.term_only = saved;
    self.ty.steps = steps;
    Ok(r?.0)
  }

  #[allow(clippy::too_many_arguments)]
  fn clauses(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, ty: &Ty, s: E, clauses: &[Clause], i: usize, sc: &Scope, known: &[(E, Sym)]) -> KResult<(E, Option<P>)> {
    let cl = &clauses[i];
    let mut binds = sc.clone();
    let mut kn = known.to_vec();
    let test = p.lg.pat_test(cx, &cl.pat, s, &mut binds, &mut kn)?;
    let last_tagged = matches!(&cl.pat, Pat::Ctor(cn, args, _) if !args.is_empty() && p.lg.shape(&p.lg.prog.ctors[cn].ty_name) == Shape::Tagged);
    match test {
      Some(t) if i + 1 < clauses.len() || last_tagged => self.split(p, cx, c, ty, t, &mut |w, p, cx, c, br| {
        if br {
          let cb = w.bind(p, cx, c, &cl.pat, s)?;
          w.expr(p, cx, &cb, &cl.body, &binds, &kn)
        } else if i + 1 < clauses.len() {
          w.clauses(p, cx, c, ty, s, clauses, i + 1, sc, known)
        } else {
          // past the last case of a tagged type: NIL, which no value of the type reaches
          let nil = p.lg.bool(cx, false)?;
          if w.term_only {
            return Ok((nil, None));
          }
          let h = p.lg.type_hyp(cx, ty, nil)?.unwrap();
          let saved = p.isolate();
          p.st.budget = 20_000;
          let r = p.prove(cx, c, h);
          p.unisolate(saved);
          match r? {
            Ok(q) => Ok((nil, Some(q))),
            Err(_) => kerr(format!("{}: the cases of a match are not shown exhaustive", w.sp.def.name)),
          }
        }
      }),
      _ => {
        let cb = self.bind(p, cx, c, &cl.pat, s)?;
        self.expr(p, cx, &cb, &cl.body, &binds, &kn)
      }
    }
  }

  /// The context with the type facts of a pattern's fields at `x`.
  fn bind(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, pat: &Pat, x: E) -> KResult<Context> {
    let mut c2 = c.clone();
    self.bind_into(p, cx, &mut c2, pat, x)?;
    Ok(c2)
  }

  fn bind_into(&mut self, p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &mut Context, pat: &Pat, x: E) -> KResult<()> {
    let Pat::Ctor(cn, args, pty) = pat else { return Ok(()) };
    if args.iter().all(|q| matches!(q, Pat::Wild(_))) {
      return Ok(());
    }
    let ty = subst(pty, &self.sp.m);
    let ftys = field_types(p.lg, cn, &ty);
    let tname = p.lg.prog.ctors[cn].ty_name.clone();
    let single = p.lg.prog.types[&tname].ctors.len() == 1;
    for (k, q) in args.iter().enumerate() {
      if matches!(q, Pat::Wild(_)) {
        continue;
      }
      let fx = p.lg.field(cx, cn, k, x)?;
      if p.lg.type_hyp(cx, &ftys[k], fx)?.is_some() && !self.term_only {
        let Some(h) = p.lg.type_hyp(cx, &ty, x)? else { return kerr(format!("{}: a field of a value with no type predicate", self.sp.def.name)) };
        // (no fact for the value, or that it is a `cn`: the field has none,
        // an error only where one is needed)
        let Some(px) = c.holds_fact(&p.lg.env, cx, h)? else {
          self.bind_into(p, cx, c, q, fx)?;
          continue;
        };
        let mut hps = vec![px];
        if !single {
          let test = p.lg.ctor_test(cx, cn, x)?;
          // (a last clause's constructor is not tested in the def's term,
          // `(cons (cget k) rest)` after the other commands: the test then
          // follows from the value's type, opened, and the earlier clauses'
          // tests failing)
          let pt = match c.holds_fact(&p.lg.env, cx, test)? {
            Some(pt) => Some(pt),
            None => {
              let saved = p.isolate();
              p.st.budget = 20_000;
              let r = (|| {
                // the type fact opened (the value is a cons), the earlier
                // clauses' failed tests simplified with that (to the other
                // constructors' tags failing), then the type fact again (its
                // other cases fall away)
                let mut c2 = c.clone();
                let (holds_t, not_t) = (p.lg.env.term_id("holds"), p.lg.env.term_id("NOT"));
                p.add_simplified(cx, &mut c2, h, px)?;
                for &(f, q) in &c.facts {
                  if let Node::App(hd, xs) = cx.node(f).clone() {
                    if hd == holds_t && matches!(cx.node(xs[0]), Node::App(n, _) if *n == not_t) {
                      p.add_simplified(cx, &mut c2, xs[0], q)?;
                    }
                  }
                }
                p.add_simplified(cx, &mut c2, h, px)?;
                p.prove(cx, &c2, test)
              })();
              p.unisolate(saved);
              r.ok().and_then(|r| r.ok())
            }
          };
          let Some(pt) = pt else {
            self.bind_into(p, cx, c, q, fx)?;
            continue;
          };
          hps.push(pt);
        }
        let key = format!("field/{}/{cn}/{k}", Logic::type_key(&ty));
        let id = self.ty.field_lemma(p, &key, cn, k, &ty, &ftys[k], single)?;
        let q2 = apply(p, cx, c, id, &[x], &hps)?;
        let hf = p.lg.type_hyp(cx, &ftys[k], fx)?.unwrap();
        let hh = pf::holds(&p.lg.env, cx, hf)?;
        c.facts.push((hh, q2));
      }
      self.bind_into(p, cx, c, q, fx)?;
    }
    Ok(())
  }
}

/// The type facts of the fields of `x`, a value of the datatype instance
/// `ty` (`px: G -> holds (p x)`) that is a `cn` (`pt: G -> holds (test x)`,
/// None for a type of one constructor): `G -> holds (pk (field_k x))` for
/// each field whose type has a predicate, by the fixed field lemmas.
pub fn field_facts(p: &mut Prover<'_, '_>, cx: &mut Ctx, c: &Context, x: E, ty: &Ty, cn: &str, px: P, pt: Option<P>) -> KResult<Vec<(E, P)>> {
  let ftys = field_types(p.lg, cn, ty);
  let single = pt.is_none();
  let mut out = vec![];
  let mut walk = std::mem::take(&mut p.st.walk);
  let r = (|| -> KResult<()> {
    for (k, fty) in ftys.iter().enumerate() {
      let fx = p.lg.field(cx, cn, k, x)?;
      let Some(hf) = p.lg.type_hyp(cx, fty, fx)? else { continue };
      let key = format!("field/{}/{cn}/{k}", Logic::type_key(ty));
      let id = walk.field_lemma(p, &key, cn, k, ty, fty, single)?;
      let hps: Vec<P> = std::iter::once(px).chain(pt).collect();
      let q = apply(p, cx, c, id, &[x], &hps)?;
      out.push((pf::holds(&p.lg.env, cx, hf)?, q));
    }
    Ok(())
  })();
  p.st.walk = walk;
  r.map(|_| out)
}

/// The field types of constructor `cn` at the datatype instance `ty`.
fn field_types(lg: &Logic<'_>, cn: &str, ty: &Ty) -> Vec<Ty> {
  let ctor = &lg.prog.ctors[cn];
  let d = &lg.prog.types[&ctor.ty_name];
  let targs: Vec<Ty> = match ty {
    Ty::Con(_, a) => a.to_vec(),
    _ => vec![],
  };
  let mm: Inst = d.params.iter().cloned().zip(targs).collect();
  ctor.fields.iter().map(|f| subst(&f.ty, &mm)).collect()
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::{Program, Source};
  use crate::logic::Logic;
  use crate::syntax::Sexp;
  use std::collections::HashSet;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  fn program(src: &str) -> Program {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(src.into())).unwrap();
    prog
  }

  /// The type lemmas of `names` by the walk, then mm0-c's verdict on all of it.
  fn walk_and_check(prog: &Program, names: &[&str]) -> Vec<(String, Result<String, String>)> {
    let mut lg = Logic::new(prog).unwrap();
    let mut out = vec![];
    {
      let mut p = Prover::new(&mut lg);
      let mut ty = Typing::default();
      for &n in names {
        let r = ty.type_lemma(&mut p, n).map(|id| p.lg.env.describe_thm(&p.lg.env.thms[id as usize].name.clone())).map_err(|e| e.0);
        out.push((n.to_string(), r));
      }
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        eprintln!("[typing] {} steps; fixed lemmas {:?}", ty.steps, ty.fixed.keys().collect::<Vec<_>>());
        for (n, r) in &out {
          eprintln!("[typing] {n}: {r:?}");
        }
      }
    }
    let dir = std::env::temp_dir().join(format!("provable-typing-test-{}-{}", std::process::id(), names.join("-")));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    out
  }

  /// The defs of a file whose type lemma the prover asks the walk for (as
  /// [`nonrec_rules`] chooses them, `rec` false; as [`rec_rule`], `rec` true).
  fn typed_defs(prog: &Program, lg: &Logic<'_>, rec: bool) -> Vec<String> {
    let has_tv = |t: &Ty| format!("{t:?}").contains("Tv(");
    let simple = |t: &Ty| matches!(t, Ty::Con(n, _) if prog.types.contains_key(n) && !["Bool", "String", "Unit"].contains(&&**n));
    let mut v: Vec<String> = prog
      .defs
      .values()
      .filter(|d| lg.st.defs.get(&d.name).is_some_and(|i| i.recursive == rec && (rec || lg.st.nfun.get(&i.term).copied().unwrap_or(0) == 0)))
      .filter(|d| simple(&d.ret) && (rec || (!has_tv(&d.ret) && d.params.iter().all(|q| !q.ty.is_template() && !has_tv(&q.ty)))))
      .map(|d| d.name.to_string())
      .collect();
    v.sort_by_key(|n| lg.st.defs[n.as_str()].term);
    v
  }

  /// The walk on one file: every def admitted as `provable check` does (the
  /// type lemmas made), then per def the prover asks for one (and, `rec`,
  /// each generic def at each instance whose predicate exists, as
  /// `Prover::by_rule` asks [`instance_rule`]) the line `key proved` or
  /// `key - why`; mm0-c checks all of it.
  fn walk_file(path: &str, rec: bool) -> Vec<String> {
    let path = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).join(path);
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&path, &OldProps).unwrap();
    walk_prog(&prog, &path.file_stem().unwrap().to_string_lossy(), rec)
  }

  /// The files as they are, a trial's top-level `defprop`s (gone in M7.2) read
  /// as `defthm`s. A trial's `SPEC.provable` with `declare`s (gone in M8) is read
  /// into the file that imports it, as `test/bench/to-defthm.mjs` converts it: the
  /// declares dropped, its forms that call a declared function (or such a
  /// form's def) after the importing file's own, the others before.
  struct OldProps;
  impl crate::elab::Source for OldProps {
    fn read(&self, path: &std::path::Path) -> Option<String> {
      let old = |p: &std::path::Path| std::fs::read_to_string(p).ok().map(|t| t.replace("\n(defprop ", "\n(defthm "));
      let text = old(path)?;
      let forms = crate::syntax::read(&text, "old").ok()?;
      let spec = forms.iter().enumerate().find_map(|(i, f)| match f.as_list() {
        Some([h, Sexp::Str(rel)]) if h.is_sym("import") => Some((i, path.parent()?.join(&**rel))).filter(|(_, p)| old(p).is_some_and(|t| t.contains("\n(declare "))),
        _ => None,
      });
      let Some((at, spec)) = spec else { return Some(text) };
      fn mentions(x: &Sexp, names: &HashSet<String>) -> bool {
        match x {
          Sexp::Sym(s) => names.contains(&**s),
          _ => x.as_list().is_some_and(|l| l.iter().any(|y| mentions(y, names))),
        }
      }
      let (mut early, mut late, mut declared) = (vec![], vec![], HashSet::new());
      for f in crate::syntax::read(&old(&spec)?, "old").ok()? {
        let name = f.as_list().and_then(|l| l.get(1)).and_then(Sexp::as_sym).map(str::to_string);
        if f.head() == Some("declare") {
          declared.extend(name);
        } else if mentions(&f, &declared) {
          declared.extend(name.filter(|_| f.head() == Some("defun")));
          late.push(f.to_string());
        } else {
          early.push(f.to_string());
        }
      }
      let own = forms.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, f)| f.to_string());
      Some(early.into_iter().chain(own).chain(late).collect::<Vec<_>>().join("\n"))
    }
  }

  fn walk_prog(prog: &Program, tag: &str, rec: bool) -> Vec<String> {
    let prog = prog.clone();
    let mut lg = Logic::new(&prog).unwrap();
    let mut out = vec![];
    {
      let mut p = Prover::new(&mut lg);
      for n in &prog.def_order {
        let _ = p.admit(n);
      }
      p.refresh_defs();
      let line = |p: &mut Prover<'_, '_>, n: &str, m: &Inst| match by_walk(p, n, m) {
        Ok(_) => format!("{} proved", inst_key(n, m)),
        Err(e) => format!("{} - {}", inst_key(n, m), e.0),
      };
      for n in typed_defs(&prog, p.lg, rec) {
        out.push(line(&mut p, &n, &Inst::new()));
      }
      if rec {
        let preds = p.lg.st.pred_types.clone();
        for n in typed_defs(&prog, p.lg, true) {
          let g = &prog.defs[n.as_str()];
          if g.tvs.is_empty() {
            continue;
          }
          for (t, _) in &preds {
            let mut m = Inst::new();
            if !match_ty(&g.ret, t, &mut m) || m.is_empty() || m.values().any(|x| format!("{x:?}").contains("Tv(")) {
              continue;
            }
            out.push(line(&mut p, &n, &m));
          }
        }
      }
      if std::env::var("PROVABLE_DEBUG").is_ok() {
        for l in &out {
          eprintln!("[walk-file] {l}");
        }
      }
    }
    let dir = std::env::temp_dir().join(format!("provable-typing-walk-{}-{tag}-{rec}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    out
  }

  /// The lines that are not `proved`, after checking how many are.
  fn not_proved(out: &[String], proved: usize) -> Vec<&str> {
    let n = out.iter().filter(|l| l.ends_with(" proved")).count();
    assert_eq!(n, proved, "{out:#?}");
    out.iter().filter(|l| !l.ends_with(" proved")).map(|l| l.as_str()).collect()
  }

  /// M2.2 compared the walk with the search (which M2.4 deleted): every lemma
  /// the search proved the walk proves, with the same statement. Now the
  /// walk alone, non-recursive defs, the store's helpers the search failed
  /// on among them.
  #[test]
  fn walk_nonrec_isaplanner() {
    assert_eq!(walk_file("test/bench/isaplanner/defs.provable", false), ["last-of-two proved", "max2 proved", "min2 proved"]);
  }

  #[test]
  fn walk_nonrec_store_types() {
    let out = walk_file("test/bench/store/types.provable", false);
    assert_eq!(out, ["hgt", "mx", "mk", "rotr", "rotl", "bal"].map(|n| format!("{n} proved")));
  }

  #[test]
  fn walk_nonrec_trial_store() {
    let out = walk_file("docs/trials/2026-11-27-store/rerun/store.provable", false);
    let names = ["mx", "mk", "rotr", "rotl", "bal0", "join", "ekey", "eval"];
    assert_eq!(out, names.map(|n| format!("{n} proved")));
  }

  /// M2.3: recursive defs (structural, measured, with function parameters,
  /// generic at the instances whose predicates exist). The one lemma the
  /// walk does not prove does not exist: `map` at `B=Nat` says nothing of
  /// `f`, so `(f h)` is of type `Nat` only by a hypothesis about `f` that
  /// the statement does not have.
  #[test]
  fn walk_rec_isaplanner() {
    let out = walk_file("test/bench/isaplanner/defs.provable", true);
    let other = not_proved(&out, 29);
    assert_eq!(other.len(), 1, "{other:#?}");
    assert!(other[0].starts_with("map@B=Nat - "), "{other:#?}");
  }

  /// Measured defs, and numbers without hypotheses: `mx` (by a measure, its
  /// parameters fixed by type, so a number whatever its arguments), `cd`,
  /// `range`; `ins` with an interface method in its test.
  #[test]
  fn walk_rec_measured() {
    let prog = program(
      "(defun mx ((a Nat) (b Nat)) Nat :measure a (if (= a 0) b (if (= b 0) a (+ 1 (mx (- a 1) (- b 1))))))
       (defun range ((lo Nat) (hi Nat)) (List Nat) :measure (- hi lo) (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))
       (defun cd ((n Nat)) Nat (if (= n 0) 0 (+ 1 (cd (- n 1)))))
       (defun ins ((O (Order T)) (x T) (xs (List T))) (List T)
         (match xs (nil (list x)) ((cons h t) (if (O.le x h) (cons x xs) (cons h (ins O x t))))))",
    );
    let out = walk_prog(&prog, "measured", true);
    assert_eq!(not_proved(&out, 9), Vec::<&str>::new());
  }

  #[test]
  fn walk_rec_store_types() {
    let out = walk_file("test/bench/store/types.provable", true);
    assert_eq!(not_proved(&out, 11), Vec::<&str>::new());
  }

  /// `run`, `mrun`: the last clause's nested pattern `(cons (cget k) rest)`
  /// is not tested in the def's term; its constructor test follows from the
  /// entry's type and the other clauses' tests failing (M2.4; the walk and
  /// the search both failed on them in M2.3).
  #[test]
  fn walk_rec_trial_store() {
    let out = walk_file("docs/trials/2026-11-27-store/rerun/store.provable", true);
    assert_eq!(not_proved(&out, 28), Vec::<&str>::new());
  }

  /// M2.1: the type lemmas of the rebalancing helper `bal` and of `put`, a
  /// recursive def that calls it on its recursive result
  /// (`test/bench/store/types.provable`), by the walk; mm0-c accepts them.
  #[test]
  fn store_type_lemmas_by_the_walk() {
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../test/bench/store/types.provable")).unwrap();
    let prog = program(&src);
    let out = walk_and_check(&prog, &["bal", "put", "rm-min", "ins-min", "from-list", "keys", "cnt"]);
    for (n, r) in &out {
      let s = r.as_ref().unwrap_or_else(|e| panic!("{n}: {e}"));
      // (cnt returns a number: its lemma has no hypotheses, as the search's)
      assert!(if n == "cnt" { !s.contains("p_Tree") } else { s.contains("p_Tree") }, "{n}: {s}");
    }
  }

  /// The risks of plan 3.4, one def each: what the walk does (an `Err` is a
  /// form it does not handle yet). Printed with PROVABLE_DEBUG=1.
  #[test]
  fn walk_risks() {
    let prog = program(
      "(deftype Entry (entry (key Nat) (val Nat)))
       (defun dec ((a Nat) (b Nat)) Nat (- a b))
       (defun halve ((a Nat)) Nat (/ a 2))
       (defun rem3 ((a Nat)) Nat (% a 3))
       (defun dbl ((a Nat)) Nat (* 2 a))
       (deftype Ex (lit (n Nat)) (add (a Ex) (b Ex)) (neg (e Ex)))
       (defun simp ((e Ex)) Ex (match e ((lit n) (lit n)) ((add a b) (add (simp a) (simp b))) ((neg x) (simp x))))
       (defun cdown ((n Nat)) (List Nat) (if (= n 0) nil (cons n (cdown (- n 1)))))
       (defun keys ((m (List Entry))) (List Nat) (match m (nil nil) ((cons (entry k _) rest) (cons k (keys rest)))))
       (defun rv ((xs (List A))) (List A) (match xs (nil nil) ((cons h t) (append (rv t) (cons h nil)))))
       (defun rv-keys ((m (List Entry))) (List Entry) (rv m))
       (defun range ((lo Nat) (hi Nat)) (List Nat) :measure (- hi lo) (if (>= lo hi) nil (cons lo (range (+ lo 1) hi))))
       (defun ins ((O (Order T)) (x T) (xs (List T))) (List T)
         (match xs (nil (list x)) ((cons h t) (if (O.le x h) (cons x xs) (cons h (ins O x t))))))
       (defun sz ((e Ex)) Nat (+ 1 (size e)))",
    );
    let names = ["dec", "halve", "rem3", "dbl", "simp", "cdown", "keys", "rv", "rv-keys", "range", "ins", "sz"];
    let out = walk_and_check(&prog, &names);
    let ok: Vec<&str> = out.iter().filter(|(_, r)| r.is_ok()).map(|(n, _)| n.as_str()).collect();
    assert_eq!(ok, names, "{out:#?}");
  }

  /// M2.4: where the walk fails without a bug, there is no lemma and no
  /// error (`absent`): a function's result (`map` at `B=Nat`, and `inc-all`,
  /// which calls it: `mp` is recursive, so its body is not walked at the
  /// call). `provable check` admits them without an internal error. A product of
  /// Nats has its lemma (`STAR_nonneg`).
  #[test]
  fn walk_absent() {
    let prog = program(
      "(defun mp ((f (-> A B)) (xs (List A))) (List B) (match xs (nil nil) ((cons h t) (cons (f h) (mp f t)))))
       (defun inc-all ((xs (List Nat))) (List Nat) (mp (fn (x) (+ x 1)) xs))
       (defun sq ((x Nat)) Nat (* x x))",
    );
    let mut lg = Logic::new(&prog).unwrap();
    let mut p = Prover::new(&mut lg);
    for n in &prog.def_order {
      let _ = p.admit(n);
    }
    p.refresh_defs();
    let nat: Inst = [(Sym::from("B"), crate::types::nat())].into();
    let e = by_walk(&mut p, "mp", &nat).expect_err("mp");
    assert!(absent(&p, "mp", &e.0), "mp: {}", e.0);
    assert!(e.0.contains(AT), "mp: {}", e.0);
    // (inc-all: by mp's lemma at its lambda, ADR 0006 3.6)
    assert!(by_walk(&mut p, "inc-all", &Inst::new()).is_ok());
    // (mp at A=B, a list of anything: its lemma exists)
    assert!(by_walk(&mut p, "mp", &Inst::new()).is_ok());
    assert!(by_walk(&mut p, "sq", &Inst::new()).is_ok());
  }
}
