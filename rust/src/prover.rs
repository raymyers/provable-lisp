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
//!    test guarding one of its own calls is decided (Canon's unfolding rule);
//!    type predicates open freely.
//!
//! An `IF` whose test is undecided is split: each branch is simplified with
//! the test assumed. A goal is closed when it simplifies to `T`, or to a fact.

use crate::kernel::{Ctx, KResult, KernelError, Node, Tmpl, E, P};
use crate::logic::Logic;
use crate::proofs::{self as pf, Context};
use std::collections::HashMap;

fn kerr<T>(msg: impl Into<String>) -> KResult<T> { Err(KernelError(msg.into())) }

/// The base theory's unconditional rewrite rules `lhs = rhs`.
const SHELL_RULES: &[&str] = &[
  "CAR_CONSe", "CDR_CONSe", "CONSP_CONSe", "CAR_NIL", "CDR_NIL", "CONSP_NIL", "EQUAL_id", "IF_T", "IF_NIL", "IF_same", "INTEGERP_0e",
  "INTEGERP_1e", "PLUS_assoce", "PLUS_0e", "PLUS_0re",
];

/// The defs that always open (the connectives).
const OPENABLE: &[&str] = &["NOT", "AND", "OR", "IMPLIES", "IFF", "BOOLEANP"];

pub struct Prover<'a, 'p> {
  pub lg: &'a mut Logic<'p>,
  /// Built-in rules by the head of their left side: (theorem, lhs, rhs).
  shell: HashMap<u32, Vec<(u32, Tmpl, Tmpl)>>,
  /// Recursive defs (by term) to their `_def` theorems.
  rec_defs: HashMap<u32, u32>,
  /// Steps left: every rewrite costs one, and a proof that runs out stops.
  pub budget: usize,
  depth: usize,
  /// Openings of each recursive def on the current path (at most 3 nested).
  opened: HashMap<u32, usize>,
  /// The def the last root step opened, if any.
  last_open: Option<u32>,
  /// While deciding a guard: recursive defs do not open.
  quiet: bool,
  /// Recursive defs proved to return numbers: term to the theorem `holds (ACL2_NUMBERP (f xs))`.
  num_thms: HashMap<u32, u32>,
  /// Defs whose type has been inferred (or tried).
  typed: std::collections::HashSet<u32>,
}

impl<'a, 'p> Prover<'a, 'p> {
  pub fn new(lg: &'a mut Logic<'p>) -> Prover<'a, 'p> {
    let mut shell: HashMap<u32, Vec<(u32, Tmpl, Tmpl)>> = HashMap::new();
    let eq = lg.env.term_id("eq");
    for n in SHELL_RULES {
      if !lg.env.has_thm(n) {
        continue;
      }
      let id = lg.env.thm_id(n);
      let t = &lg.env.thms[id as usize];
      if !t.hyps.is_empty() {
        continue;
      }
      if let Tmpl::App(h, xs) = &t.concl {
        if *h == eq {
          if let Tmpl::App(head, _) = &xs[0] {
            shell.entry(*head).or_default().push((id, xs[0].clone(), xs[1].clone()));
          }
        }
      }
    }
    let mut p = Prover { lg, shell, rec_defs: HashMap::new(), budget: 200_000, depth: 0, opened: HashMap::new(), last_open: None, quiet: false, num_thms: HashMap::new(), typed: Default::default() };
    p.refresh_defs();
    p
  }

  /// Learn the recursive defs admitted so far (their `_def` equations), and
  /// infer which of them return numbers.
  pub fn refresh_defs(&mut self) {
    let mut new = vec![];
    for (i, t) in self.lg.env.terms.iter().enumerate() {
      let d = format!("{}_def", t.name);
      if self.lg.env.has_thm(&d) && !self.rec_defs.contains_key(&(i as u32)) {
        self.rec_defs.insert(i as u32, self.lg.env.thm_id(&d));
        new.push(i as u32);
      }
    }
    for t in new {
      self.infer_num(t);
    }
  }

  /// Prove `holds (ACL2_NUMBERP (f xs))` by induction, when every value `f`'s
  /// equation can return looks numeric (ACL2's type prescriptions).
  fn infer_num(&mut self, f: u32) {
    if !self.typed.insert(f) || !self.lg.env.terms[f as usize].name.starts_with("c_") {
      return;
    }
    let Some(&k) = self.lg.measured.get(&f) else { return };
    let def_thm = self.rec_defs[&f];
    let obj = self.lg.obj();
    let names = self.lg.env.thms[def_thm as usize].var_names.clone();
    let vars: Vec<crate::kernel::VarInfo> = names.iter().map(|n| crate::kernel::VarInfo { name: n.clone(), sort: obj, bound: false }).collect();
    let mut cx = Ctx::new(&self.lg.env, vars);
    let snap = self.lg.env.snapshot();
    let saved_budget = std::mem::replace(&mut self.budget, 20_000);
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
      match self.induct(&mut cx, goal, args[k], f, &args, k)? {
        Ok(p) => {
          let name = format!("{}_num", self.lg.env.terms[f as usize].name);
          let id = self.lg.env.add_thm(&name, &mut cx, p, false)?;
          self.num_thms.insert(f, id);
          Ok(true)
        }
        Err(_) => Ok(false),
      }
    })();
    self.budget = saved_budget;
    if !matches!(r, Ok(true)) {
      self.lg.env.restore(snap);
    }
  }

  /// Do all the values `e` can return look numeric (calls of `f` counting as numbers)?
  fn num_shaped(&self, cx: &Ctx, e: E, f: u32) -> bool {
    let Node::App(t, xs) = cx.node(e) else { return false };
    let n = self.lg.env.terms[*t as usize].name.as_str();
    match n {
      "IF" => self.num_shaped(cx, xs[1], f) && self.num_shaped(cx, xs[2], f),
      "ZERO" | "ONE" | "BINARY_PLUS" | "BINARY_STAR" | "UNARY_MINUS" | "ACL2_COUNT" => true,
      _ => *t == f || self.num_thms.contains_key(t),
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
        if let Some(&id) = self.num_thms.get(&h) {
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
    Ok(None)
  }

  fn tick(&mut self) -> KResult<()> {
    if self.budget == 0 {
      return kerr("the proof took too many steps");
    }
    self.budget -= 1;
    Ok(())
  }

  fn tid(&self, n: &str) -> u32 { self.lg.env.term_id(n) }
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
    Ok(c2)
  }

  fn saturate(&mut self, cx: &mut Ctx, c: &mut Context, f: E, p: P, depth: usize) -> KResult<()> {
    if depth > 8 {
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
          }
        }
      }
    } else if h == not_t {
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
    if h == env.term_id("holds") {
      let x = xs[0];
      if let Node::App(t, ys) = cx.node(x).clone() {
        if t == env.term_id("IF") && self.is(cx, ys[2], "NIL") {
          let l = env.use_thm(cx, "IF_and_l", &[p], &[], None)?;
          let r = env.use_thm(cx, "IF_and_r", &[p], &[], None)?;
          let (fl, fr) = (consequent(cx, l), consequent(cx, r));
          self.add_fact(cx, c, fl, l, depth)?;
          self.add_fact(cx, c, fr, r, depth)?;
        } else if t == env.term_id("NOT") {
          let q = env.use_thm(cx, "NOT_hd", &[p], &[], None)?;
          let fq = consequent(cx, q);
          self.add_fact(cx, c, fq, q, depth)?;
        } else if t == env.term_id("EQUAL") && !pf::contains(cx, ys[1], ys[0]) && !matches!(cx.node(ys[0]), Node::App(_, a) if a.is_empty()) {
          let q = env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?;
          c.facts.push((consequent(cx, q), q));
        }
      }
    }
    Ok(())
  }

  fn add_fact(&mut self, cx: &mut Ctx, c: &mut Context, f: E, p: P, depth: usize) -> KResult<()> {
    if c.find(f).is_some() {
      return Ok(());
    }
    c.facts.push((f, p));
    self.saturate(cx, c, f, p, depth + 1)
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
    Ok(None)
  }

  // -------------------------------------------------------------------------
  // the simplifier

  /// `G -> e = e'`, or None when `e` does not change.
  pub fn simp(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    self.tick()?;
    if self.depth > 2000 {
      return kerr("the simplifier recursed too deeply");
    }
    self.depth += 1;
    let r = self.simp1(cx, c, e);
    self.depth -= 1;
    r
  }

  fn simp1(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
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
        // the arguments first
        let mut any = false;
        let mut subs = vec![];
        for &a in args.iter() {
          let r = self.simp(cx, c, a)?;
          any |= r.is_some();
          subs.push(r);
        }
        let (e1, p1) = if any {
          let mut hyps = vec![];
          let mut to = vec![];
          for (i, &a) in args.iter().enumerate() {
            match subs[i] {
              Some((y, p)) => {
                hyps.push(p);
                to.push(y);
              }
              None => {
                hyps.push(pf::refl(&self.lg.env, cx, c.g, a)?);
                to.push(a);
              }
            }
          }
          let e1 = cx.app(&self.lg.env, t, &to)?;
          let lemma = format!("{}eqd", self.lg.env.terms[t as usize].name);
          let p = self.lg.env.use_thm(cx, &lemma, &hyps, &[], None)?;
          (e1, Some(p))
        } else {
          (e, None)
        };
        // then one step at the top, and simplify its result
        self.last_open = None;
        match self.root(cx, c, e1)? {
          Some((e2, p2)) => {
            let opened = self.last_open.take();
            if let Some(f) = opened {
              *self.opened.entry(f).or_insert(0) += 1;
            }
            let r3 = self.simp(cx, c, e2);
            if let Some(f) = opened {
              *self.opened.get_mut(&f).unwrap() -= 1;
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

  /// One rewrite at the top of `e` (its arguments are simplified).
  fn root(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<(E, P)>> {
    let Node::App(t, _) = cx.node(e).clone() else { return Ok(None) };
    let env = &self.lg.env;
    // 1. built-in rules
    if let Some(rules) = self.shell.get(&t) {
      for (id, lhs, rhs) in rules.clone() {
        let n = env.thms[id as usize].args.len();
        let mut subst = vec![None; n];
        if cx.match_tmpl(&lhs, e, &mut subst) && subst.iter().all(Option::is_some) {
          let full: Vec<E> = subst.into_iter().map(Option::unwrap).collect();
          let to = cx.inst(env, &rhs, &full, &[])?;
          let name = env.thms[id as usize].name.clone();
          let sub: Vec<(String, E)> = env.thms[id as usize].var_names.iter().cloned().zip(full.iter().copied()).take(n).collect();
          let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
          let q = env.use_thm(cx, &name, &[], &sub, None)?;
          let q = pf::a1i(env, cx, q, c.g)?;
          return Ok(Some((to, q)));
        }
      }
    }
    // 2. equations of the context
    for &(f, p) in c.facts.iter().rev() {
      if let Node::App(h, xs) = cx.node(f) {
        if *h == env.term_id("eq") && xs[0] == e {
          return Ok(Some((xs[1], p)));
        }
      }
    }
    // (CONS (CAR y) (CDR y)) is y, for y a cons
    if t == env.term_id("CONS") {
      let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
      if let (Node::App(a, ax), Node::App(b, bx)) = (cx.node(xs[0]).clone(), cx.node(xs[1]).clone()) {
        if a == env.term_id("CAR") && b == env.term_id("CDR") && ax[0] == bx[0] {
          let y = ax[0];
          let consp = cx.app_n(env, "CONSP", &[y])?;
          if let Some(hl) = c.holds_fact(env, cx, consp)? {
            let b0 = env.use_thm(cx, "CONSP_bool", &[], &[("a", y)], None)?;
            let bp = env.use_thm(cx, "hd_bool", &[b0, hl], &[], None)?;
            let ci = env.use_thm(cx, "CONS_CAR_CDRi", &[], &[("a", y)], None)?;
            let q = env.use_thm(cx, "syl", &[ci, bp], &[], None)?;
            return Ok(Some((y, q)));
          }
        }
      }
    }
    // numbers: (ACL2_NUMBERP x) is T and (FIX x) is x, for x a number
    let tn = env.terms[t as usize].name.clone();
    if tn == "ACL2_NUMBERP" || tn == "FIX" {
      let Node::App(_, xs) = cx.node(e).clone() else { unreachable!() };
      if let Some(np) = self.num_proof(cx, c, xs[0])? {
        let env = &self.lg.env;
        if tn == "FIX" {
          return Ok(Some((xs[0], env.use_thm(cx, "FIX_num", &[np], &[], None)?)));
        }
        let b = env.use_thm(cx, "ACL2_NUMBERP_bool", &[], &[("a", xs[0])], None)?;
        let q = env.use_thm(cx, "hd_bool", &[b, np], &[], None)?;
        let tru = cx.app_n(env, "T", &[])?;
        return Ok(Some((tru, q)));
      }
    }
    let env = &self.lg.env;
    // 4. definitions
    let name = env.terms[t as usize].name.clone();
    let is_def = env.terms[t as usize].def.is_some();
    if let Some(&def_thm) = self.rec_defs.get(&t) {
      if self.quiet {
        return Ok(None);
      }
      return self.open_rec(cx, c, e, t, def_thm);
    }
    if is_def && (OPENABLE.contains(&name.as_str()) || name.starts_with("c_") || name.starts_with("p_")) && !name.ends_with("_fn") {
      let u = env.unfold(cx, e, None)?;
      let eqe = pf::eq(env, cx, e, u)?;
      let target = pf::im(env, cx, c.g, eqe)?;
      let r = pf::refl(env, cx, c.g, u)?;
      let p = env.conv(cx, target, r);
      return Ok(Some((u, p)));
    }
    Ok(None)
  }

  /// Open a recursive def by its `_def` equation, when Canon's rule allows:
  /// every constructor test guarding one of its own calls must be decided.
  fn open_rec(&mut self, cx: &mut Ctx, c: &Context, e: E, t: u32, def_thm: u32) -> KResult<Option<(E, P)>> {
    let Node::App(_, args) = cx.node(e).clone() else { return Ok(None) };
    // nested openings of the same def on one path are limited (as in the JS)
    if self.opened.get(&t).copied().unwrap_or(0) >= 3 {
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
    let blocked = if pred { self.top_undecided(cx, c, body)? } else { self.undecided_guard(cx, c, body, t)? };
    if blocked {
      return Ok(None);
    }
    let q = pf::a1i(&self.lg.env, cx, q, c.g)?;
    self.last_open = Some(t);
    Ok(Some((body, q)))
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
  fn undecided_guard(&mut self, cx: &mut Ctx, c: &Context, body: E, f: u32) -> KResult<bool> {
    let calls = |cx: &Ctx, y: E| -> bool {
      fn go(cx: &Ctx, y: E, f: u32) -> bool { matches!(cx.node(y), Node::App(t, xs) if *t == f || xs.iter().any(|&a| go(cx, a, f))) }
      go(cx, y, f)
    };
    let Node::App(t, xs) = cx.node(body).clone() else { return Ok(false) };
    if t != self.tid("IF") {
      return Ok(false);
    }
    let (test, b, d) = (xs[0], xs[1], xs[2]);
    let v = self.test_value(cx, c, test)?;
    match v {
      Some(true) => self.undecided_guard(cx, c, b, f),
      Some(false) => self.undecided_guard(cx, c, d, f),
      None => Ok(calls(cx, b) || calls(cx, d)),
    }
  }

  /// The simplified form of `e` with no recursive def opened (proof dropped).
  fn simp_quiet(&mut self, cx: &mut Ctx, c: &Context, e: E) -> KResult<Option<E>> {
    let saved = std::mem::replace(&mut self.quiet, true);
    let r = self.simp(cx, c, e);
    self.quiet = saved;
    Ok(r?.map(|x| x.0))
  }

  // -------------------------------------------------------------------------
  // closing

  /// `G -> holds goal`, by simplifying it to `T` or to a fact; or the stuck form.
  pub fn prove(&mut self, cx: &mut Ctx, c: &Context, goal: E) -> KResult<Result<P, E>> {
    let r = self.simp(cx, c, goal)?;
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
    if let Some(f) = c.find(hg) {
      return Ok(Ok(match p {
        Some(p) => {
          let iff = env.use_thm(cx, "holdseqd", &[p], &[], None)?;
          env.use_thm(cx, "mpbird", &[iff, f], &[], None)?
        }
        None => f,
      }));
    }
    Ok(Err(g2))
  }
}

impl Prover<'_, '_> {
  // -------------------------------------------------------------------------
  // induction

  /// `holds p` by induction on the variable `v`, following the recursive def
  /// `f` (an MM0 term) whose measured argument `k` is `v` in the call `args`:
  /// `count_ind` with the case split of `f`'s defining equation, and in each
  /// case the induction hypotheses at the case's recursive calls, as
  /// hypotheses of the goal. Err with the stuck goal of a case.
  pub fn induct(&mut self, cx: &mut Ctx, p: E, v: E, f: u32, args: &[E], k: usize) -> KResult<Result<P, E>> {
    let obj = self.lg.obj();
    let x = cx.dummy(obj);
    let y = cx.dummy(obj);
    let mut memo = HashMap::new();
    let px = pf::replace(&self.lg.env, cx, p, v, x, &mut memo)?;
    let env = &self.lg.env;
    let (_, sa) = pf::subst_eq(env, cx, x, v, px)?;
    let ha = env.use_thm(cx, "holdseqd", &[sa], &[], None)?;
    let (_, sy) = pf::subst_eq(env, cx, x, y, px)?;
    let hy = env.use_thm(cx, "holdseqd", &[sy], &[], None)?;
    // IH: A. y (count y < count x -> holds p[y])
    let cy = cx.app_n(env, "ACL2_COUNT", &[y])?;
    let cxx = cx.app_n(env, "ACL2_COUNT", &[x])?;
    let lt = cx.app_n(env, "LT", &[cy, cxx])?;
    let ly = pf::holds(env, cx, lt)?;
    let py = pf::replace(env, cx, px, x, y, &mut HashMap::new())?;
    let fy = pf::holds(env, cx, py)?;
    let imy = pf::im(env, cx, ly, fy)?;
    let ih = cx.app_n(env, "al", &[y, imy])?;
    let c0 = Context::of(env, cx, ih)?;
    // the defining equation of f at the call, with v := x
    let mut args_x = vec![];
    for &a in args {
      args_x.push(pf::replace(&self.lg.env, cx, a, v, x, &mut HashMap::new())?);
    }
    let def_thm = *self.rec_defs.get(&f).ok_or_else(|| KernelError("induction on a def that is not recursive".into()))?;
    let thm = &self.lg.env.thms[def_thm as usize];
    let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(args_x.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let eqn = self.lg.env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
    let body = cx.concl_rhs(eqn, &self.lg.env);
    let st = IndState { x, y, ly, fy, ih, f, k, px };
    let hh = match self.ind_split(cx, &c0, body, &st)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    Ok(Ok(self.lg.env.use_thm(cx, "count_ind", &[ha, hy, hh], &[], None)?))
  }

  /// `G -> holds p[x]` in the part `b` of the defining equation: split on its
  /// tests that govern recursive calls, then prove the case with the induction
  /// hypotheses at its calls.
  fn ind_split(&mut self, cx: &mut Ctx, c: &Context, b: E, st: &IndState) -> KResult<Result<P, E>> {
    let f = st.f;
    fn has_call(cx: &Ctx, e: E, f: u32) -> bool { matches!(cx.node(e), Node::App(t, xs) if *t == f || xs.iter().any(|&a| has_call(cx, a, f))) }
    if let Node::App(t, xs) = cx.node(b).clone() {
      if t == self.tid("IF") && !has_call(cx, xs[0], f) && (has_call(cx, xs[1], f) || has_call(cx, xs[2], f)) {
        let ht = pf::holds(&self.lg.env, cx, xs[0])?;
        let nht = pf::not(&self.lg.env, cx, ht)?;
        let ct = self.assume(cx, c, ht)?;
        let pt = match self.ind_split(cx, &ct, xs[1], st)? {
          Ok(p) => p,
          Err(e) => return Ok(Err(e)),
        };
        let cf = self.assume(cx, c, nht)?;
        let pfp = match self.ind_split(cx, &cf, xs[2], st)? {
          Ok(p) => p,
          Err(e) => return Ok(Err(e)),
        };
        let env = &self.lg.env;
        let et = env.use_thm(cx, "exp", &[pt], &[], None)?;
        let ef = env.use_thm(cx, "exp", &[pfp], &[], None)?;
        return Ok(Ok(env.use_thm(cx, "casesd", &[et, ef], &[], None)?));
      }
    }
    // a case: the recursive calls here, each giving an induction hypothesis
    let mut calls = vec![];
    fn collect(cx: &Ctx, e: E, f: u32, out: &mut Vec<E>) {
      if let Node::App(t, xs) = cx.node(e) {
        if *t == f && !out.contains(&e) {
          out.push(e);
        }
        for &a in xs.iter() {
          collect(cx, a, f, out);
        }
      }
    }
    collect(cx, b, f, &mut calls);
    let mut ihs = vec![];
    for call in calls {
      let Node::App(_, cargs) = cx.node(call).clone() else { unreachable!() };
      let a = cargs[st.k];
      let Some(chain) = accessor_chain(&self.lg.env, cx, a, st.x) else { continue };
      let env = &self.lg.env;
      let consp = cx.app_n(env, "CONSP", &[st.x])?;
      let Some(gpf) = c.holds_fact(env, cx, consp)? else { continue };
      let (first, rest) = chain.split_first().unwrap();
      let mut lt = env.use_thm(cx, if *first == "CAR" { "lt_CAR" } else { "lt_CDR" }, &[gpf], &[], None)?;
      for r in rest {
        lt = env.use_thm(cx, if *r == "CAR" { "lt_CAR_trans" } else { "lt_CDR_trans" }, &[lt], &[], None)?;
      }
      let imy = pf::im(env, cx, st.ly, st.fy)?;
      let (_, s) = pf::subst_eq(env, cx, st.y, a, imy)?;
      let e1 = env.use_thm(cx, "eale", &[s], &[], None)?;
      let hp = c.find(st.ih).ok_or_else(|| KernelError("internal: IH not in context".into()))?;
      let r = env.use_thm(cx, "rsyl", &[hp, e1], &[], None)?;
      let ihp = env.use_thm(cx, "mpd", &[lt, r], &[], None)?;
      ihs.push(ihp);
    }
    // the goal, with the induction hypotheses as its hypotheses
    let env = &self.lg.env;
    let mut q = st.px;
    for &ihp in ihs.iter().rev() {
      let c_ih = cx.concl(ihp);
      let holds_p = match cx.node(c_ih) {
        Node::App(_, xs) => xs[1],
        _ => unreachable!(),
      };
      let pa = match cx.node(holds_p) {
        Node::App(_, xs) => xs[0],
        _ => unreachable!(),
      };
      q = cx.app_n(env, "IMPLIES", &[pa, q])?;
    }
    let mut proof = match self.prove(cx, c, q)? {
      Ok(p) => p,
      Err(e) => return Ok(Err(e)),
    };
    for &ihp in &ihs {
      proof = self.lg.env.use_thm(cx, "IMPLIES_mp", &[proof, ihp], &[], None)?;
    }
    Ok(Ok(proof))
  }
}

/// The fact `f` of a proof `G -> f`.
fn consequent(cx: &Ctx, p: P) -> E {
  match cx.node(cx.concl(p)) {
    Node::App(_, xs) if xs.len() == 2 => xs[1],
    _ => cx.concl(p),
  }
}

struct IndState {
  x: E,
  y: E,
  ly: E,
  fy: E,
  ih: E,
  f: u32,
  k: usize,
  px: E,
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
    prog.load_file(&PathBuf::from("/t/main.canon"), &Mem(src.into())).unwrap();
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
      let c = Context { g: tru, facts: vec![(tru, tru_p)] };
      let mut pr = Prover::new(&mut lg);
      let r = pr.prove(&mut cx, &c, goal).unwrap();
      let pf = match r {
        Ok(p) => p,
        Err(stuck) => panic!("{name} stuck at {}", lg.env.show(&cx, stuck)),
      };
      let p = lg.env.use_thm(&mut cx, "trud", &[pf], &[], None).unwrap();
      lg.env.add_thm(&format!("t_{}", mangle(name)), &mut cx, p, false).unwrap();
    }
    let dir = std::env::temp_dir().join(format!("canon-prover-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
  }

  /// Prove `name` by induction on its first variable, following its first call of `def`.
  fn by_induction(src: &str, cases: &[(&str, &str, usize)]) {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.canon"), &Mem(src.into())).unwrap();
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
      let f = lg.defs[def].term;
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
    let dir = std::env::temp_dir().join(format!("canon-ind-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
  }

  #[test]
  fn induction_proves() {
    by_induction(
      "(defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
       (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
       (defprop app-nil-right ((xs (List Nat))) (= (app xs nil) xs))
       (defprop app-assoc ((xs (List Nat)) (ys (List Nat)) (zs (List Nat))) (= (app (app xs ys) zs) (app xs (app ys zs))))
       (defprop ln-app ((xs (List Nat)) (ys (List Nat))) (= (ln (app xs ys)) (+ (ln xs) (ln ys))))",
      &[("app-nil-right", "app", 0), ("app-assoc", "app", 0), ("ln-app", "app", 0)],
    );
  }

  #[test]
  fn closing_step_proves_by_unfolding() {
    closes(
      "(defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
       (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
       (defprop app-nil ((ys (List Nat))) (= (app nil ys) ys))
       (defprop app-cons ((h Nat) (t (List Nat)) (ys (List Nat))) (= (app (cons h t) ys) (cons h (app t ys))))
       (defprop ln-cons ((h Nat) (t (List Nat))) (= (ln (cons h t)) (+ 1 (ln t))))
       (defprop hyp-fact ((xs (List Nat)) (b Bool)) (implies b b))",
      &["app-nil", "app-cons", "ln-cons", "hyp-fact"],
    );
  }
}
