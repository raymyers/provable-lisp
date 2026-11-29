//! Proof steps (`defproof`), run against the prover (design B, ADR 0002).
//!
//! ```text
//! (use h ...)        a bare name: that property as a rule; (name args): an instance
//! (induct [x|call] (case pat step ...) ...)
//! (cases e (case pat [:if g] step ...) ...)
//! (have term step ...)
//! ?  todo            leave the goal open (? shows it)
//! ```
//!
//! Whatever is left is closed by the closing step: no induction unless asked.
//! A property is a theorem `holds (IMPLIES (type hyps) body)` over its value
//! parameters; mm0-c checks it with the rest of the program's theorems.

use crate::elab::{Expr, ExprK, Prim, Program, Prop};
use crate::kernel::{Ctx, KernelError, Node, VarInfo, E, P};
use crate::logic::{mangle, Logic};
use crate::proofs::Context;
use crate::prover::{rule_of, Prover};
use crate::syntax::{show, CanonError, Sexp, Sym};
use crate::types::Ty;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub enum Status {
  Proven { uses: Vec<Sym> },
  Open { code: &'static str },
  Blocked { waits_on: Vec<Sym> },
}

/// Why a proof did not finish.
pub(crate) enum Fail {
  Canon(CanonError),
  Open(&'static str),
  Blocked(Vec<Sym>),
  Kernel(KernelError),
}
impl From<KernelError> for Fail {
  fn from(e: KernelError) -> Fail { Fail::Kernel(e) }
}
impl From<CanonError> for Fail {
  fn from(e: CanonError) -> Fail { Fail::Canon(e) }
}
pub(crate) type R<T> = Result<T, Fail>;

pub struct Session<'a, 'p> {
  pub pr: Prover<'a, 'p>,
  /// A copy of the program, for elaborating the terms written in proofs.
  pub(crate) prog: Program,
  results: HashMap<Sym, Status>,
  thm_of: HashMap<Sym, u32>,
  stack: Vec<Sym>,
  pub(crate) reports: Vec<Sexp>,
  /// Defs being admitted (their measure lemmas being proved).
  admitting: Vec<Sym>,
  /// A def's measure: the lemmas its obligations' defproof cites, and those not proven.
  measure_uses: HashMap<Sym, (Vec<Sym>, Vec<Sym>)>,
  /// Every proven property that can be a rule, in the order proved, and the
  /// enabled set (ADR 0003: rules are global).
  pub(crate) global_rules: crate::rules::RuleBase,
}

/// What a proof's steps ask for.
#[derive(Default, Clone)]
pub(crate) struct Hints {
  pub(crate) rules: Vec<crate::prover::Rule>,
  /// Cited instances: theorem, full substitution, proofs of its hypotheses
  /// (laws), and the tests of the case that cites it.
  pub(crate) insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  /// Cited instances of interface laws: the law's hypothesis proof, its bound variables, the arguments.
  pub(crate) law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  /// `(induct)`: Some(None); `(induct x)` or `(induct (f ..))`: Some(Some(arg)).
  pub(crate) induct: Option<Option<Sexp>>,
  pub(crate) splits: Vec<E>,
  /// `(ih a ..)` citations: the property's value parameters at those arguments.
  /// With the tests of the case that cites each.
  pub(crate) ih_cites: Vec<(Vec<E>, Vec<E>)>,
}

/// Where the steps are: the names bound by case patterns, and the case's tests.
#[derive(Clone, Default)]
pub(crate) struct At {
  binds: Vec<(Sym, E, Ty)>,
  tests: Vec<E>,
  in_induct: bool,
  in_have: bool,
  /// The variable inducted on, and the pattern variables (its strict subterms).
  induct_var: Option<Sym>,
  subterms: Vec<Sym>,
  /// The case in the proof's own terms (for `?`): what was split and how, and the guards.
  where_: Vec<Sexp>,
  shown: Vec<Sexp>,
  /// Inside an induction following a def by a lexicographic order (on the tuple of its arguments).
  lex: bool,
}

/// One proof: its property, variables and statement.
pub(crate) struct Plan {
  pub(crate) prop: Prop,
  /// The value parameters: name, variable, type.
  pub(crate) vars: Vec<(Sym, E, Ty)>,
  pub(crate) hyps: Vec<E>,
  pub(crate) uses: Vec<Sym>,
  pub(crate) lemmas: usize,
  /// The function and interface parameters, and the terms of their keys (`f`, `O.le` ..).
  pub(crate) tparams: Vec<(Sym, Ty)>,
  pub(crate) tsc: Vec<(Sym, E)>,
  /// The interface laws, hypotheses of the theorem: `O.refl`, its proof, its bound variables.
  pub(crate) laws: Vec<(Sym, P, Vec<E>)>,
  pub(crate) law_hyps: Vec<(E, P)>,
  /// The theorems the proof (its have lemmas too) used.
  pub(crate) used: HashSet<u32>,
}

/// How many near-misses a checkpoint lists.
pub(crate) const NEAR_MISSES: usize = 8;

fn err(p: &Prop, code: &'static str, msg: impl Into<String>) -> Fail { Fail::Canon(CanonError::new(&*p.name, code, msg)) }

impl<'a, 'p> Session<'a, 'p> {
  pub fn new(lg: &'a mut Logic<'p>) -> Session<'a, 'p> {
    let prog = lg.prog.clone();
    Session { pr: Prover::new(lg), prog, results: HashMap::new(), thm_of: HashMap::new(), stack: vec![], reports: vec![], admitting: vec![], measure_uses: HashMap::new(), global_rules: Default::default() }
  }

  pub fn take_reports(&mut self) -> Vec<Sexp> { std::mem::take(&mut self.reports) }

  /// The measure items of a def: `f.measure.1` ..
  fn measure_items(&self, def: &str) -> Vec<Sym> {
    let n = self.prog.defs.get(def).map_or(1, |d| d.self_calls.max(1));
    (1..=n).map(|k| format!("{def}.measure.{k}").into()).collect()
  }

  /// Admit a def and what it calls. A def with its own `:measure` first has
  /// the lemmas cited in its obligations' defproof proved (they are the rules
  /// for its obligations). Blocked, on its measure items, when it cannot be
  /// shown to terminate (or on its lemmas, when they are not proven).
  fn admit(&mut self, name: &str) -> R<crate::logic::DefInfo> {
    if let Some(i) = self.pr.lg.defs.get(name) {
      return Ok(i.clone());
    }
    let Some(d) = self.prog.defs.get(name).cloned() else { return Ok(self.pr.admit(name)?) };
    if self.admitting.iter().any(|n| &**n == name) {
      return Err(Fail::Kernel(KernelError(format!("{name}: its measure cites a lemma that needs {name} itself"))));
    }
    self.admitting.push(name.into());
    let r = self.admit1(name, &d);
    self.admitting.pop();
    r
  }

  fn admit1(&mut self, name: &str, d: &crate::elab::Def) -> R<crate::logic::DefInfo> {
    for c in crate::prover::callees(d) {
      self.admit(&c)?;
    }
    if d.measure.is_some() && d.self_calls > 0 && !self.measure_uses.contains_key(name) {
      let names = self.measure_lemmas(name)?;
      let mut rules = vec![];
      let mut waits = vec![];
      for n in &names {
        match self.prove_prop(n)? {
          Status::Proven { .. } => {
            let thm = self.thm_of[n];
            match rule_of(&self.pr.lg.env, thm, n) {
              Some(r) => rules.push(r),
              None => return Err(Fail::Canon(CanonError::new(&*self.measure_items(name)[0], "E020", format!("(use {n}): {n} cannot be a rule (its left side does not mention every variable)")))),
            }
          }
          _ => waits.push(n.clone()),
        }
      }
      self.measure_uses.insert(name.into(), (names, waits.clone()));
      if !waits.is_empty() {
        self.pr.unadmitted.insert(name.into(), format!("{name}: its measure waits on {}", waits.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(" ")));
        return Err(Fail::Blocked(self.measure_items(name)));
      }
      self.pr.measure_rules.insert(name.into(), rules);
    }
    match self.pr.admit(name) {
      Ok(i) => Ok(i),
      Err(_) if self.pr.unadmitted.contains_key(name) => Err(Fail::Blocked(self.measure_items(name))),
      Err(e) => Err(Fail::Kernel(e)),
    }
  }

  /// The lemmas cited by the defproof of one of a def's measure items.
  fn measure_lemmas(&self, def: &str) -> R<Vec<Sym>> {
    let items = self.measure_items(def);
    let mut names = vec![];
    for it in &items {
      let Some(pf) = self.prog.proofs.get(it) else { continue };
      for st in &pf.steps {
        if st.is_sym("auto") {
          continue;
        }
        let l = st.as_list().filter(|l| l.first().is_some_and(|h| h.is_sym("use") || h.is_sym("auto")) && l[1..].iter().all(|x| x.as_sym().is_some()));
        let Some(l) = l else {
          return Err(Fail::Canon(CanonError::new(&**it, "E020", format!("a measure obligation's proof takes (use lemma ...) with lemma names only, got {}", show(st)))));
        };
        for x in &l[1..] {
          let n = x.as_sym().unwrap();
          if !self.prog.props.contains_key(n) {
            return Err(Fail::Canon(CanonError::new(&**it, "E020", format!("(use {n}): {n} is not a property"))));
          }
          if !names.iter().any(|m: &Sym| &**m == n) {
            names.push(n.into());
          }
        }
      }
    }
    Ok(names)
  }

  /// The status of a def's measure items: proven when it is admitted (listed
  /// only for a def with its own `:measure`), blocked on unproven lemmas,
  /// open when it cannot be shown to terminate.
  pub fn prove_measure(&mut self, def: &str) -> Result<Option<Status>, CanonError> {
    let has = self.prog.defs.get(def).is_some_and(|d| d.measure.is_some());
    let r = self.admit(def);
    match r {
      Ok(_) if has => {
        let uses = self.measure_uses.get(def).map(|u| u.0.clone()).unwrap_or_default();
        Ok(Some(Status::Proven { uses }))
      }
      Ok(_) => Ok(None),
      Err(Fail::Canon(e)) => Err(e),
      Err(_) => {
        if let Some((_, w)) = self.measure_uses.get(def) {
          if !w.is_empty() {
            return Ok(Some(Status::Blocked { waits_on: w.clone() }));
          }
        }
        if self.pr.unadmitted.contains_key(def) || has {
          return Ok(Some(Status::Open { code: "E030" }));
        }
        Ok(None)
      }
    }
  }

  /// Prove property `name` with its proof (or report why not). Errors in the
  /// proof's text are CanonErrors.
  pub fn prove_prop(&mut self, name: &str) -> Result<Status, CanonError> {
    let Some(prop) = self.prog.props.get(name).cloned() else { return Err(CanonError::new(name, "E020", format!("{name} is not a property"))) };
    self.prove_named(name, prop, None)
  }

  /// An impl's obligation for an interface property (`NatPre.refl`): the
  /// property at the impl's types, its methods the impl's.
  pub fn prove_impl(&mut self, impl_: &str, prop: &str) -> Result<Status, CanonError> {
    let imp = &self.prog.impls[impl_];
    let iface = &self.prog.ifaces[&imp.iface];
    let p = iface.props.iter().find(|q| &*q.name == prop || &*q.short == prop).expect("interface property").clone();
    let name = format!("{impl_}.{}", p.short);
    let (params, _) = crate::gate::impl_obligation(&self.prog, impl_, &p.name);
    let q = Prop { name: name.clone().into(), params, ..p };
    self.prove_named(&name, q, Some(impl_.into()))
  }

  /// `(simp term)`: the term simplified by the closing step's rewriting (defs
  /// by Canon's rule, no cited rules; the variables' types assumed), in Canon
  /// syntax, with the defs it opened.
  pub fn simp_query(&mut self, params: &[crate::elab::Param], body: &Expr) -> Result<Sexp, CanonError> {
    let kerr = |e: KernelError| CanonError::new("query", "E021", format!("the simplifier failed: {}", e.0));
    let mut calls = vec![];
    crate::elab::walk(body, &mut |x| {
      if let ExprK::Call { name, .. } = &x.k {
        calls.push(name.clone());
      }
    });
    for c in calls {
      match self.admit(&c) {
        Ok(_) => {}
        Err(Fail::Canon(e)) => return Err(e),
        Err(Fail::Kernel(e)) => return Err(kerr(e)),
        Err(_) => return Err(CanonError::new("query", "E030", format!("{c} is not admitted"))),
      }
    }
    let obj = self.pr.lg.obj();
    let mut vinfo: Vec<VarInfo> = params.iter().map(|q| VarInfo { name: format!("v_{}", mangle(&q.name)), sort: obj, bound: false }).collect();
    vinfo.push(VarInfo { name: "w".into(), sort: obj, bound: true });
    let mut cx = Ctx::new(&self.pr.lg.env, vinfo);
    let wv = cx.var(cx.vars.len() - 1);
    let saved_lam = self.pr.lg.lam_var.replace((cx.id, wv));
    let r = self.simp_query1(&mut cx, params, body);
    self.pr.lg.lam_var = saved_lam;
    r.map_err(kerr)
  }

  fn simp_query1(&mut self, cx: &mut Ctx, params: &[crate::elab::Param], body: &Expr) -> Result<Sexp, KernelError> {
    let vars: Vec<(Sym, E, Ty)> = params.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(i), self.prog.metas.zonk(&q.ty, false))).collect();
    self.pr.refresh_defs();
    let sc: Vec<(Sym, E)> = vars.iter().map(|(n, v, _)| (n.clone(), *v)).collect();
    let e = self.pr.lg.term(cx, body, &sc, &[])?;
    self.pr.refresh_defs();
    // (the global rules and disabled defs of the theory at the end of the file)
    let theory = &self.prog.theory;
    self.pr.set_global_rules(self.global_rules.enabled_rules(theory));
    let env = &self.pr.lg.env;
    self.pr.disabled = theory.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect();
    self.pr.insts = vec![];
    self.pr.law_insts = vec![];
    self.pr.splits = vec![];
    self.pr.ih_cites = vec![];
    self.pr.budget = 200_000;
    let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
    let mut c = Context::of(&self.pr.lg.env, cx, tru)?;
    for (_, v, t) in &vars {
      if let Some(h) = self.pr.lg.type_hyp(cx, t, *v)? {
        let f = crate::proofs::holds(&self.pr.lg.env, cx, h)?;
        c = self.pr.assume(cx, &c, f)?;
      }
    }
    let (out, p) = match self.pr.simp(cx, &c, e)? {
      Some((e2, p)) => (e2, Some(p)),
      None => (e, None),
    };
    // the defs it opened (their `_def` equations)
    let mut used = HashSet::new();
    if let Some(p) = p {
      used_thms(cx, p, &mut used);
    }
    let env = &self.pr.lg.env;
    let opened: HashSet<String> = used.iter().filter_map(|&t| env.thms[t as usize].name.strip_suffix("_def").map(str::to_string)).collect();
    let prog0: &Program = self.pr.lg.prog;
    let mut rules: Vec<Sexp> = prog0.def_order.iter().filter(|n| self.pr.lg.defs.get(*n).is_some_and(|d| opened.contains(&env.terms[d.term as usize].name))).map(|n| Sexp::Sym(n.clone())).collect();
    // (and the theorems whose rules it used, oldest first)
    rules.extend(self.global_rules.enabled_rules(&self.prog.theory).iter().rev().filter(|r| used.contains(&r.thm)).map(|r| Sexp::sym(&r.name)));
    let mut names = crate::report::Names::new(prog0, &self.pr.lg);
    for (n, v, t) in &vars {
      if let Some(s) = crate::report::tree(env, cx, *v, &HashMap::new()).as_sym() {
        names.var(s, n.clone(), t.clone());
      }
    }
    let nats: HashSet<Sym> = vars.iter().filter(|(_, _, t)| t.is_con("Nat")).map(|(n, _, _)| n.clone()).collect();
    let t = crate::report::tree(env, cx, out, &HashMap::new());
    let d = crate::report::tidy(&names.decode_as(&t, &body.ty), &nats);
    Ok(Sexp::list(vec![Sexp::sym("simp"), d, Sexp::sym(":rules"), Sexp::list(rules)]))
  }

  fn prove_named(&mut self, name: &str, prop: Prop, self_impl: Option<Sym>) -> Result<Status, CanonError> {
    if let Some(r) = self.results.get(name) {
      return Ok(r.clone());
    }
    if self.stack.iter().any(|n| &**n == name) {
      let mut cycle: Vec<Sym> = self.stack.iter().skip_while(|n| &***n != name).cloned().collect();
      cycle.push(name.into());
      let text = cycle.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(" -> ");
      return Err(CanonError::new(&*cycle[0], "E013", format!("circular citation: {text}")).with_extra(vec![Sexp::sym(":cycle"), Sexp::list(cycle.iter().map(|s| Sexp::Sym(s.clone())).collect())]));
    }
    self.stack.push(name.into());
    // (a cited proof runs inside another: keep the outer one's hints)
    let saved = (std::mem::take(&mut self.pr.rules), std::mem::take(&mut self.pr.insts), std::mem::take(&mut self.pr.splits), self.pr.budget);
    let r = self.prove_prop1(name, prop, self_impl);
    (self.pr.rules, self.pr.insts, self.pr.splits, self.pr.budget) = saved;
    self.stack.pop();
    let st = match r {
      Ok(uses) => Status::Proven { uses },
      Err(Fail::Open(code)) => Status::Open { code },
      Err(Fail::Blocked(w)) => Status::Blocked { waits_on: w },
      Err(Fail::Kernel(e)) => {
        let mut r = vec![Sexp::sym("stuck"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("E021")];
        // (out of depth or steps with cited rules rewriting in a cycle: the
        // rules repeating among the recent ones, as the JS)
        let mut looped: Vec<String> = vec![];
        if e.0.contains("recursed too deeply") || e.0.contains("too many steps") {
          for n in &self.pr.recent_rules {
            if !looped.contains(n) && self.pr.recent_rules.iter().filter(|m| *m == n).count() > 2 {
              looped.push(n.clone());
            }
          }
        }
        if looped.is_empty() {
          r.extend([Sexp::sym(":message"), Sexp::str(&e.0)]);
        } else {
          r.extend([Sexp::sym(":looped"), Sexp::list(looped.iter().map(|n| Sexp::sym(n)).collect())]);
        }
        self.reports.push(Sexp::list(r));
        Status::Open { code: "E021" }
      }
      Err(Fail::Canon(e)) => {
        self.results.insert(name.into(), Status::Open { code: e.code });
        return Err(e);
      }
    };
    self.results.insert(name.into(), st.clone());
    Ok(st)
  }

  fn prove_prop1(&mut self, name: &str, prop: Prop, self_impl: Option<Sym>) -> R<Vec<Sym>> {
    // (a defthm whose options are in error is open with that error)
    if let Some(e) = self.prog.thm_errors.get(name) {
      return Err(Fail::Canon(e.clone()));
    }
    let steps = match self.prog.proofs.get(name) {
      Some(p) => p.steps.clone(),
      // (an impl obligation without a proof: the closing step alone)
      None if self_impl.is_some() => vec![],
      None => return Err(Fail::Open("E031")),
    };
    // the defs it mentions
    let mut calls = vec![];
    crate::elab::walk(&prop.body, &mut |x| {
      if let ExprK::Call { name, .. } = &x.k {
        calls.push(name.clone());
      }
    });
    for c in calls {
      self.admit(&c)?;
    }
    let obj = self.pr.lg.obj();
    let fun = self.pr.lg.env.sort_id("fun");
    let keys = self.pr.lg.template_keys(&prop.params);
    let vals: Vec<crate::elab::Param> = prop.params.iter().filter(|q| !q.ty.is_template()).cloned().collect();
    let tparams: Vec<(Sym, Ty)> = prop.params.iter().filter(|q| q.ty.is_template()).map(|q| (q.name.clone(), q.ty.clone())).collect();
    // the laws of the interface parameters: hypotheses, over bound variables of their own
    let mut lawspecs: Vec<(Sym, Sym, Prop)> = vec![];
    for (n, t) in &tparams {
      if let Ty::Iface(i, _) = t {
        for l in &self.prog.ifaces[&**i].props {
          lawspecs.push((n.clone(), i.clone(), l.clone()));
        }
      }
    }
    let mut vinfo: Vec<VarInfo> = keys.iter().map(|k| VarInfo { name: Logic::fun_var_name(k), sort: fun, bound: false }).collect();
    vinfo.extend(vals.iter().map(|q| VarInfo { name: format!("v_{}", mangle(&q.name)), sort: obj, bound: false }));
    for (o, _, l) in &lawspecs {
      for x in l.params.iter().filter(|x| !x.ty.is_template()) {
        vinfo.push(VarInfo { name: format!("l_{}_{}_{}", mangle(o), mangle(&l.short), mangle(&x.name)), sort: obj, bound: true });
      }
    }
    // the binder of function terms (impls, defs and lambdas passed as arguments)
    vinfo.push(VarInfo { name: "w".into(), sort: obj, bound: true });
    let mut cx = Ctx::new(&self.pr.lg.env, vinfo);
    let wv = cx.var(cx.vars.len() - 1);
    let saved_lam = self.pr.lg.lam_var.replace((cx.id, wv));
    let saved_impl = std::mem::replace(&mut self.pr.lg.self_impl, self_impl.clone());
    let r = self.prove_prop2(name, prop, &mut cx, keys, vals, tparams, lawspecs, steps);
    self.pr.lg.lam_var = saved_lam;
    self.pr.lg.self_impl = saved_impl;
    r
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_prop2(&mut self, name: &str, prop: Prop, cx: &mut Ctx, keys: Vec<Sym>, vals: Vec<crate::elab::Param>, tparams: Vec<(Sym, Ty)>, lawspecs: Vec<(Sym, Sym, Prop)>, steps: Vec<Sexp>) -> R<Vec<Sym>> {
    let nk = keys.len();
    // (an impl's obligation: its methods are called directly, see `Logic::self_impl`)
    let tsc: Vec<(Sym, E)> = keys.iter().enumerate().map(|(i, k)| (k.clone(), cx.var(i))).collect();
    let vars: Vec<(Sym, E, Ty)> = vals.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(nk + i), q.ty.clone())).collect();
    let mut laws = vec![];
    let mut law_hyps = vec![];
    let mut bi = nk + vals.len();
    for (o, iname, l) in &lawspecs {
      let mut sc: Vec<(Sym, E)> = vec![];
      for m in &self.prog.ifaces[&**iname].methods {
        let k = format!("{o}.{}", m.name);
        let e = tsc.iter().find(|(n, _)| **n == *k).unwrap().1;
        sc.push((format!("$self.{}", m.name).into(), e));
      }
      let mut bvars = vec![];
      let mut hs = vec![];
      for x in l.params.iter().filter(|x| !x.ty.is_template()) {
        let v = cx.var(bi);
        bi += 1;
        sc.push((x.name.clone(), v));
        bvars.push(v);
        if let Some(h) = self.pr.lg.type_hyp(cx, &x.ty, v)? {
          hs.push(h);
        }
      }
      let mut lcalls = vec![];
      crate::elab::walk(&l.body, &mut |x| {
        if let ExprK::Call { name, .. } = &x.k {
          lcalls.push(name.clone());
        }
      });
      for c in lcalls {
        self.admit(&c)?;
      }
      let body = self.pr.lg.term(cx, &l.body, &sc, &[])?;
      let body = self.implies(cx, &hs, body)?;
      let env = &self.pr.lg.env;
      let mut st = crate::proofs::holds(env, cx, body)?;
      for &v in bvars.iter().rev() {
        st = cx.app_n(env, "al", &[v, st])?;
      }
      let p = cx.add_hyp(st);
      laws.push((format!("{o}.{}", l.short).into(), p, bvars));
      law_hyps.push((st, p));
    }
    let mut hyps = vec![];
    for (_, v, t) in &vars {
      if let Some(h) = self.pr.lg.type_hyp(cx, t, *v)? {
        hyps.push(h);
      }
    }
    self.pr.refresh_defs();
    let mut sc: Vec<(Sym, E)> = tsc.clone();
    sc.extend(vars.iter().map(|(n, v, _)| (n.clone(), *v)));
    let body = self.pr.lg.term(cx, &prop.body, &sc, &[])?;
    // (the body may need defs of its own: size functions)
    self.pr.refresh_defs();
    let goal = self.implies(cx, &hyps, body)?;
    let mut plan = Plan { prop, vars, hyps, uses: vec![], lemmas: 0, tparams, tsc, laws, law_hyps, used: HashSet::new() };
    let spec = self.prog.thms.get(name).cloned();
    let p = match &spec {
      Some(spec) => self.waterfall(cx, &mut plan, goal, spec)?,
      None => self.prove_goal(cx, &mut plan, goal, &steps, &At::default(), &Hints::default())?,
    };
    // (a defthm's uses are also the theorems whose rules its proof used, oldest first)
    if spec.is_some() {
      let mut used = HashSet::new();
      used_thms(cx, p, &mut used);
      plan.uses.extend(self.global_rules.enabled_rules(&Default::default()).iter().rev().filter(|r| used.contains(&r.thm)).map(|r| Sym::from(r.name.as_str())));
    }
    let id = self.pr.lg.env.add_thm(&format!("t_{}", mangle(name)), cx, p, false)?;
    self.thm_of.insert(name.into(), id);
    if spec.as_ref().map_or(true, |s| !s.rule_classes.is_empty()) {
      self.add_rule(id, name);
      // (a defthm that is no rule only for want of free-variable matching, R3, says so)
      let free: Vec<String> = crate::rules::unbound_vars(&self.pr.lg.env, id).into_iter().map(|k| plan.prop.params.iter().find(|q| format!("v_{}", mangle(&q.name)) == k).map_or(k, |q| q.name.to_string())).collect();
      if spec.is_some() && !free.is_empty() {
        let msg = format!("the rule's left side does not mention {}, so the theorem is no rule; give an instance with :use, or state it with {} in the left side", free.join(", "), if free.len() == 1 { "it" } else { "them" });
        let w = vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W003"), Sexp::str(&msg), Sexp::sym(":vars"), Sexp::list(free.iter().map(|v| Sexp::sym(v)).collect())];
        self.reports.push(Sexp::list(w));
      }
    }
    let me: Sym = name.into();
    let mut uses: Vec<Sym> = vec![];
    for u in plan.uses {
      if u != me && !uses.contains(&u) {
        uses.push(u);
      }
    }
    Ok(uses)
  }

  fn implies(&self, cx: &mut Ctx, hyps: &[E], mut g: E) -> R<E> {
    for &h in hyps.iter().rev() {
      g = cx.app_n(&self.pr.lg.env, "IMPLIES", &[h, g])?;
    }
    Ok(g)
  }

  /// `holds goal` (closed) by the steps, starting from inherited hints.
  fn prove_goal(&mut self, cx: &mut Ctx, plan: &mut Plan, goal: E, steps: &[Sexp], at: &At, inherit: &Hints) -> R<P> {
    let mut h = Hints { rules: inherit.rules.clone(), ..Hints::default() };
    self.steps(cx, plan, steps, &mut h, at)?;
    self.pr.set_rules(h.rules.clone());
    self.pr.insts = h.insts.clone();
    self.pr.law_insts = h.law_insts.clone();
    self.pr.law_hyps = plan.law_hyps.clone();
    self.pr.splits = h.splits.clone();
    self.pr.ih_cites = h.ih_cites.clone();
    self.pr.ih_vars = plan.vars.iter().map(|(_, v, _)| *v).collect();
    let mut ind = None;
    // first with the helpers that have type lemmas kept closed until a call
    // needs one opened; failing that, opening every def as met (and the
    // report is that run's)
    let mut r = Err(goal);
    for lazy in [true, false] {
      if lazy && !self.pr.has_lazy() {
        continue;
      }
      if std::env::var("CANON_DEBUG_SPLIT").is_ok() {
        eprintln!("[proof] {} lazy={lazy}", plan.prop.name);
      }
      self.pr.set_lazy(lazy);
      self.pr.budget = 200_000;
      self.pr.stuck_at = None;
      self.pr.recent_rules.clear();
      self.pr.recent_rewrites.clear();
      self.pr.open_counts.clear();
      self.pr.split_count = 0;
      self.pr.near.clear();
      let attempt = (|| -> R<Result<P, E>> {
        Ok(match &h.induct {
          Some(arg) => {
            let (_, f, args, _) = self.induction(cx, plan, arg.as_ref(), goal)?;
            ind = Some((f, args.clone()));
            self.pr.induct_def(cx, goal, f, &args)?
          }
          None => {
            let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
            let c0 = Context::of(&self.pr.lg.env, cx, tru)?;
            match self.pr.prove_leaf(cx, &c0, goal)? {
              Ok(p) => Ok(self.pr.lg.env.use_thm(cx, "trud", &[p], &[], None)?),
              Err(stuck) => Err(stuck),
            }
          }
        })
      })();
      self.pr.set_lazy(false);
      match attempt {
        Ok(Ok(p)) => {
          r = Ok(p);
          break;
        }
        Ok(Err(s)) => r = Err(s),
        Err(_) if lazy => {}
        Err(Fail::Kernel(e)) if e.0.contains("too many steps") || e.0.contains("recursed too deeply") => {
          let rep = self.steps_report(cx, plan, &e.0);
          self.reports.push(rep);
          return Err(Fail::Open("E021"));
        }
        Err(e) => return Err(e),
      }
    }
    match r {
      Ok(p) => {
        used_thms(cx, p, &mut plan.used);
        // a rule given as a hint that the proof never used
        if inherit.rules.is_empty() && !at.in_have {
          for r in &h.rules {
            if !plan.used.contains(&r.thm) {
              let n = &r.name;
              self.reports.push(Sexp::list(vec![Sexp::sym("warning"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":code"), Sexp::sym("W001"), Sexp::str(&format!("the hint {n} was not used")), Sexp::sym(":unused"), Sexp::sym(n)]));
            }
          }
        }
        Ok(p)
      }
      Err(stuck) => {
        let r = self.stuck(cx, plan, stuck, at, ind.as_ref(), h.induct.is_some());
        self.reports.push(r);
        Err(Fail::Open("E021"))
      }
    }
  }

  /// The report of a proof that ran out of steps or depth: the rules that
  /// rewrote in a cycle, with what each last rewrote; otherwise the defs that
  /// opened most and the case splits made, where the steps went.
  pub(crate) fn steps_report(&mut self, cx: &Ctx, plan: &Plan, msg: &str) -> Sexp {
    use crate::report::{self as rp, Names};
    let prog0: &Program = self.pr.lg.prog;
    let env = &self.pr.lg.env;
    let mut names = Names::new(prog0, &self.pr.lg);
    for (n, v, t) in &plan.vars {
      if let Some(s) = rp::tree(env, cx, *v, &HashMap::new()).as_sym() {
        names.var(s, n.clone(), t.clone());
      }
    }
    names.template_params(&plan.tparams);
    let mut r = vec![Sexp::sym("stuck"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":code"), Sexp::sym("E021")];
    let recent = &self.pr.recent_rules;
    let mut looped: Vec<String> = vec![];
    for n in recent {
      if !looped.contains(n) && recent.iter().filter(|m| *m == n).count() > 2 {
        looped.push(n.clone());
      }
    }
    if !looped.is_empty() {
      // what each rule of the cycle last rewrote, and to what: in the names
      // of the values they take apart (difficulties item 3)
      let ren: HashMap<E, E> = self.pr.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
      let mut trees = vec![];
      for n in &looped {
        if let Some((_, from, to)) = self.pr.recent_rewrites.iter().rev().find(|(m, _, _)| m == n) {
          trees.push((n, rp::tree(env, cx, *from, &ren), rp::tree(env, cx, *to, &ren)));
        }
      }
      let terms: Vec<Sexp> = trees.iter().flat_map(|(_, a, b)| [a.clone(), b.clone()]).collect();
      let mut fields = HashMap::new();
      let taken: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
      let sh = rp::shape_names(&names, &terms, &mut fields, &taken);
      names.types.extend(sh.types.clone());
      let show = |t: &Sexp| rp::at_patterns(&names.decode(t, &fields), &sh.where_);
      let mut w: Vec<Sexp> = sh.where_.iter().map(|(v, p)| Sexp::list(vec![Sexp::Sym(v.clone()), p.clone()])).collect();
      w.extend(sh.calls.iter().map(|(c, p)| Sexp::list(vec![show(c), p.clone()])));
      if !w.is_empty() {
        r.extend([Sexp::sym(":where"), Sexp::list(w)]);
      }
      r.extend([Sexp::sym(":looped"), Sexp::list(looped.iter().map(|n| Sexp::sym(n)).collect())]);
      // (each term capped: below depth 6, a subterm is `...`)
      let rw: Vec<Sexp> = trees.iter().map(|(n, a, b)| Sexp::list(vec![Sexp::sym(n), cap_depth(&show(a), 6), Sexp::sym(":to"), cap_depth(&show(b), 6)])).collect();
      if !rw.is_empty() {
        r.extend([Sexp::sym(":rewrites"), Sexp::list(rw)]);
      }
    } else {
      r.extend([Sexp::sym(":message"), Sexp::str(msg)]);
      let mut opened: Vec<(u32, usize)> = self.pr.open_counts.iter().map(|(&t, &n)| (t, n)).collect();
      opened.sort_by(|a, b| b.1.cmp(&a.1));
      let canon_name = |t: u32| -> Sexp {
        match self.pr.lg.defs.iter().find(|(_, d)| d.term == t) {
          Some((n, _)) => Sexp::Sym(n.clone()),
          None => Sexp::sym(&env.terms[t as usize].name.to_lowercase()),
        }
      };
      let top: Vec<Sexp> = opened.iter().filter(|(t, _)| !env.terms[*t as usize].name.starts_with("p_")).take(4).map(|&(t, n)| Sexp::list(vec![canon_name(t), Sexp::num(n as u64)])).collect();
      if !top.is_empty() {
        r.extend([Sexp::sym(":opened"), Sexp::list(top)]);
      }
      r.extend([Sexp::sym(":splits"), Sexp::num(self.pr.split_count as u64)]);
    }
    Sexp::list(r)
  }

  /// The stuck report of a goal the closing step could not prove: in Canon
  /// syntax, with the case's destructured variables as patterns, its
  /// hypotheses, the calls that cannot open, a counterexample search and
  /// suggestions (as the JS `stuck` and `report`).
  pub(crate) fn stuck(&mut self, cx: &Ctx, plan: &Plan, goal: E, at: &At, ind: Option<&(u32, Vec<E>)>, inducting: bool) -> Sexp {
    use crate::report as rp;
    let env = &self.pr.lg.env;
    let ren: HashMap<E, E> = self.pr.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    // the hypotheses: what the case assumed (the conjuncts of its context's G)
    let mut htrees = vec![];
    if let Some((_, _, c)) = self.pr.stuck_at.as_ref().filter(|(id, g, _)| *id == cx.id && *g == goal) {
      let mut hs = vec![];
      rp::conjuncts(env, cx, c.g, &mut hs);
      for h in hs {
        if let Some(t) = rp::hyp_tree(env, cx, h, &ren) {
          if !htrees.contains(&t) {
            htrees.push(t);
          }
        }
      }
    }
    let gtree = rp::tree(env, cx, goal, &ren);
    let near: Vec<(String, Sexp, Sexp)> = self.pr.near.iter().filter(|(id, ..)| *id == cx.id).map(|(_, r, at_t, needs, _)| (r.clone(), rp::tree(env, cx, *at_t, &ren), rp::tree(env, cx, *needs, &ren))).collect();
    let head = vec![Sexp::sym("stuck"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":code"), Sexp::sym("E021")];
    self.case_report(head, cx, plan, (&htrees, &gtree, &near), 4, at, ind, inducting)
  }

  /// A failed `defthm`'s key checkpoints (ADR 0003 decision 7, plan M4.2), as
  /// ACL2 prints them: the one at the top level (the clause simplification
  /// left before induction) and those under the theorem's own induction.
  pub(crate) fn checkpoints(&mut self, cx: &Ctx, plan: &Plan, ind: Option<&(u32, Vec<E>)>) -> Vec<Sexp> {
    let mut cps: Vec<(crate::waterfall::Checkpoint, bool)> = self.pr.wf.top.iter().map(|c| (c.clone(), false)).collect();
    cps.extend(self.pr.wf.failed.iter().filter(|c| c.depth == 0).map(|c| (c.clone(), true)));
    let mut out = vec![];
    for (cp, under) in cps {
      let head = vec![Sexp::sym("checkpoint"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":goal-name"), Sexp::str(&cp.name)];
      out.push(self.case_report(head, cx, plan, (&cp.hyps, &cp.goal, &cp.near), NEAR_MISSES, &At::default(), if under { ind } else { None }, under));
    }
    out
  }

  /// The body of a stuck report or a checkpoint, after `head`: a case given
  /// by its hypotheses, goal and near-misses as logic trees, in Canon syntax.
  #[allow(clippy::too_many_arguments)]
  fn case_report(&mut self, head: Vec<Sexp>, cx: &Ctx, plan: &Plan, (htrees, gtree, near_trees): (&[Sexp], &Sexp, &[(String, Sexp, Sexp)]), cap: usize, at: &At, ind: Option<&(u32, Vec<E>)>, inducting: bool) -> Sexp {
    use crate::report::{self as rp, Names};
    let prog0: &Program = self.pr.lg.prog;
    let env = &self.pr.lg.env;
    let ren: HashMap<E, E> = self.pr.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    let mut names = Names::new(prog0, &self.pr.lg);
    for (n, v, t) in &plan.vars {
      if let Some(s) = rp::tree(env, cx, *v, &HashMap::new()).as_sym() {
        names.var(s, n.clone(), t.clone());
      }
    }
    names.template_params(&plan.tparams);
    // the fields named by the case patterns, then as the followed def's first pattern
    let mut fields: HashMap<String, Sexp> = HashMap::new();
    for (n, e, ty) in &at.binds {
      let t = rp::tree(env, cx, *e, &ren);
      if t.as_list().is_some() {
        fields.insert(t.to_string(), Sexp::Sym(n.clone()));
        names.types.insert(t.to_string(), self.prog.metas.zonk(ty, false));
      }
    }
    if let Some((f, args)) = ind {
      if let Some((dn, _)) = self.pr.lg.defs.iter().find(|(_, d)| d.term == *f) {
        let d = &prog0.defs[dn];
        let nf = self.pr.lg.nfun.get(f).copied().unwrap_or(0);
        let pos = rp::scrut_param(prog0, dn).and_then(|sv| d.params.iter().filter(|p| !p.ty.is_template()).position(|p| p.name == sv));
        let cl = d.body.as_ref().and_then(|b| match &b.k {
          ExprK::Match { clauses, .. } => clauses.iter().find(|c| matches!(&c.pat, crate::elab::Pat::Ctor(_, a, _) if !a.is_empty())),
          _ => None,
        });
        if let (Some(pos), Some(cl)) = (pos, cl) {
          if let Some(&a) = args.get(nf + pos) {
            let base = rp::tree(env, cx, a, &ren);
            // (a pattern name the theorem uses for a variable of its own is
            // not taken: `t` in `(cons h t)` for a theorem about `t`, H14)
            fn go(prog: &Program, p: &crate::elab::Pat, path: Sexp, m: &mut HashMap<String, Sexp>, own: &HashSet<Sym>) {
              match p {
                crate::elab::Pat::Var(n, _) if !own.contains(n) => {
                  m.entry(path.to_string()).or_insert(Sexp::Sym(n.clone()));
                }
                crate::elab::Pat::Ctor(c, ps, _) => {
                  for (k, q) in ps.iter().enumerate() {
                    go(prog, q, rp::field_path(prog, c, k, &path), m, own);
                  }
                }
                _ => {}
              }
            }
            let own: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
            if base.as_sym().is_some() {
              go(prog0, &cl.pat, base, &mut fields, &own);
            }
          }
        }
      }
    }
    let mut terms = htrees.to_vec();
    terms.push(gtree.clone());
    let taken: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).chain(at.binds.iter().map(|(n, _, _)| n.clone())).collect();
    let sh = rp::shape_names(&names, &terms, &mut fields, &taken);
    names.types.extend(sh.types.clone());
    let mut nats = sh.nats.clone();
    nats.extend(plan.vars.iter().filter(|(_, _, t)| t.is_con("Nat")).map(|(n, _, _)| n.clone()));
    nats.extend(at.binds.iter().filter(|(_, _, t)| t.is_con("Nat")).map(|(n, _, _)| n.clone()));
    let mut hyps: Vec<Sexp> = vec![];
    for t in htrees {
      if sh.implied.contains(&t.to_string()) {
        continue;
      }
      // (a variable the case takes apart is written as its pattern, as in the goal)
      let d = rp::tidy(&rp::at_patterns(&names.decode(t, &fields), &sh.where_), &nats);
      if !d.is_sym("true") && !hyps.contains(&d) {
        hyps.push(d);
      }
    }
    let goal_c = rp::tidy(&rp::at_patterns(&names.decode(gtree, &fields), &sh.where_), &nats);
    let where_ = sh.where_.clone();
    // (the parts of calls taken apart: the call, its pattern)
    let calls: Vec<(Sexp, Sexp)> = sh.calls.iter().map(|(c, p)| (rp::at_patterns(&names.decode(c, &fields), &where_), p.clone())).collect();
    let mut r = head;
    if !where_.is_empty() || !calls.is_empty() {
      let mut w: Vec<Sexp> = where_.iter().map(|(v, p)| Sexp::list(vec![Sexp::Sym(v.clone()), p.clone()])).collect();
      w.extend(calls.iter().map(|(c, p)| Sexp::list(vec![c.clone(), p.clone()])));
      r.extend([Sexp::sym(":where"), Sexp::list(w)]);
    }
    if !hyps.is_empty() {
      r.extend([Sexp::sym(":hyps"), Sexp::list(hyps.clone())]);
    }
    r.extend([Sexp::sym(":goal"), goal_c.clone()]);
    // (a goal false: the hypotheses contradict, and their calls are what is blocked)
    let btarget = if goal_c.is_sym("false") { Sexp::list(std::iter::once(Sexp::sym("and")).chain(hyps.iter().cloned()).collect()) } else { goal_c.clone() };
    let blocked = rp::blocked_calls(prog0, &btarget);
    r.extend([Sexp::sym(":blocked"), Sexp::list(blocked.iter().map(|b| Sexp::list(vec![b.term.clone(), Sexp::sym(":waits-on"), b.waits_on.clone(), Sexp::sym(":because"), b.because.clone()])).collect())]);
    // the cited rules that matched a term still in the case and whose
    // condition did not close: the rule and that condition (at most 4)
    let left: String = std::iter::once(gtree).chain(htrees.iter()).map(|t| t.to_string()).collect::<Vec<_>>().join(" ");
    let mut near: Vec<Sexp> = vec![];
    let mut conds: Vec<Sexp> = vec![];
    // (when none of the terms is left, as when the def in a rule's left side
    // opened after the rule failed, the proof's near-misses all count)
    let any_left = near_trees.iter().any(|(_, at_t, _)| left.contains(&at_t.to_string()));
    for (rule, at_t, needs) in near_trees {
      if near.len() >= cap || (any_left && !left.contains(&at_t.to_string())) {
        continue;
      }
      let cond = rp::tidy(&rp::at_patterns(&names.decode(needs, &fields), &sh.where_), &nats);
      let item = Sexp::list(vec![Sexp::sym(rule), cond.clone()]);
      if !near.contains(&item) {
        near.push(item);
        conds.push(cond);
      }
    }
    r.extend([Sexp::sym(":near-misses"), Sexp::list(near)]);
    let subj = rp::Subject { name: plan.prop.name.clone(), params: &plan.prop.params, body: plan.prop.src.as_list().and_then(|l| l.get(3)).cloned() };
    let hp: Vec<Sexp> = hyps.iter().map(|h| rp::at_patterns(h, &where_)).collect();
    let gp = rp::at_patterns(&goal_c, &where_);
    if calls.is_empty() {
      r.extend([Sexp::sym(":counterexample"), rp::counterexample(&mut self.prog, &subj, &gp, &hp)]);
    } else {
      // (the names of a call's parts are bound by matching the call)
      let term = if hp.is_empty() { gp.clone() } else { Sexp::list(vec![Sexp::sym("implies"), Sexp::list(std::iter::once(Sexp::sym("and")).chain(hp.iter().cloned()).collect()), gp.clone()]) };
      let wrapped = calls.iter().rev().fold(term, |t, (c, p)| rp::match_call(c, p, t));
      r.extend([Sexp::sym(":counterexample"), rp::counterexample(&mut self.prog, &subj, &wrapped, &[])]);
    }
    let np: Vec<Sexp> = conds.iter().map(|c| rp::at_patterns(c, &where_)).collect();
    // (suggestions are terms in the property's variables: none that name a call's parts)
    let bound: Vec<Sym> = calls.iter().flat_map(|(_, p)| rp::pattern_names(p)).collect();
    let free = |x: &Sexp| !rp::mentions_any(x, &bound);
    let hp: Vec<Sexp> = hp.into_iter().filter(|h| free(h)).collect();
    let np: Vec<Sexp> = np.into_iter().filter(|h| free(h)).collect();
    let sug = rp::suggest(&mut self.prog, &subj, if free(&gp) { Some(&gp) } else { None }, &hp, &blocked, &np, &where_, inducting);
    r.extend([Sexp::sym(":suggest"), Sexp::list(sug)]);
    Sexp::list(r)
  }

  // -------------------------------------------------------------------------
  // steps to hints

  fn steps(&mut self, cx: &mut Ctx, plan: &mut Plan, steps: &[Sexp], h: &mut Hints, at: &At) -> R<()> {
    for s in steps {
      if s.is_sym("todo") {
        return Err(Fail::Open("E033"));
      }
      if s.is_sym("?") {
        let mut r = vec![Sexp::sym("goal"), Sexp::Sym(plan.prop.name.clone())];
        if !at.where_.is_empty() {
          r.extend([Sexp::sym(":where"), Sexp::list(at.where_.clone())]);
        }
        if !at.shown.is_empty() {
          r.extend([Sexp::sym(":hyps"), Sexp::list(at.shown.clone())]);
        }
        r.extend([Sexp::sym(":goal"), self.goal_src(plan)]);
        self.reports.push(Sexp::list(r));
        return Err(Fail::Open("E033"));
      }
      let Some(k) = s.head() else { return Err(err(&plan.prop, "E020", format!("bad proof step {}", show(s)))) };
      let a = &s.as_list().unwrap()[1..];
      match k {
        "use" | "auto" => {
          for x in a {
            self.hint(cx, plan, x, h, at)?;
          }
        }
        "induct" => {
          let (arg, rest) = match a.first() {
            Some(x) if x.head() != Some("case") => (Some(x.clone()), &a[1..]),
            _ => (None, a),
          };
          h.induct = Some(arg.clone());
          let on = self.induct_subject(cx, plan, arg.as_ref())?;
          let var = on.as_ref().and_then(|(v, _)| plan.vars.iter().find(|(_, w, _)| w == v)).map(|(n, _, _)| n.clone());
          let src = var.clone().map_or(Sexp::sym("_"), Sexp::Sym);
          // (following a def admitted by a measure, ih may be cited wherever the
          // measure is smaller, not only at subterms: the prover checks that)
          let measured = arg.as_ref().and_then(|a| a.as_list()).and_then(|l| l.first()).and_then(Sexp::as_sym).and_then(|f| self.prog.defs.get(f)).is_some_and(|d| {
            d.measure.is_some() || d.params.iter().any(|p| matches!(&p.ty, Ty::Con(t, a) if a.is_empty() && &**t == "Nat"))
          });
          let var = if measured { None } else { var };
          let lex = arg.as_ref().and_then(|a| a.as_list()).and_then(|l| l.first()).and_then(Sexp::as_sym).and_then(|f| self.pr.lg.defs.get(f)).is_some_and(|d| self.pr.lg.lex.contains_key(&d.term));
          let at2 = At { in_induct: true, induct_var: var, lex, ..at.clone() };
          for c in rest {
            self.case_steps(cx, plan, c, h, &at2, on.clone(), &src)?;
          }
        }
        "cases" => {
          let Some(on) = a.first() else { return Err(err(&plan.prop, "E020", "(cases) needs a term to split")) };
          let (x, ty) = self.canon_term(cx, plan, on, at)?;
          h.splits.extend(self.split_terms(cx, plan, on, x, &ty)?);
          for c in &a[1..] {
            self.case_steps(cx, plan, c, h, at, Some((x, ty.clone())), on)?;
          }
        }
        "have" => {
          let Some(term) = a.first() else { return Err(err(&plan.prop, "E020", "(have) needs a term")) };
          self.have(cx, plan, term, &a[1..], h, at)?;
        }
        "case" => return Err(err(&plan.prop, "E020", "(case ...) goes inside (induct ...) or (cases ...)")),
        _ => return Err(err(&plan.prop, "E020", format!("unknown proof step {k}"))),
      }
    }
    Ok(())
  }

  fn goal_src(&self, plan: &Plan) -> Sexp { plan.prop.src.as_list().and_then(|l| l.get(3)).cloned().unwrap_or(Sexp::sym("?")) }

  /// A hint: a bare name cites a rule; (name args) an instance.
  pub(crate) fn hint(&mut self, cx: &mut Ctx, plan: &mut Plan, x: &Sexp, h: &mut Hints, at: &At) -> R<()> {
    if let Some(n) = x.as_sym() {
      let thm = self.ensure(plan, n)?;
      let Some(rule) = rule_of(&self.pr.lg.env, thm, n) else {
        return Err(err(&plan.prop, "E020", format!("(use {n}): {n} cannot be a rule (its left side does not mention every variable); cite an instance (use ({n} ...)) instead")));
      };
      h.rules.push(rule);
      plan.uses.push(n.into());
      return Ok(());
    }
    let Some(l) = x.as_list() else { return Err(err(&plan.prop, "E020", format!("bad hint {}", show(x)))) };
    let Some(name) = l.first().and_then(Sexp::as_sym) else { return Err(err(&plan.prop, "E020", format!("bad hint {}", show(x)))) };
    let args = &l[1..];
    if name == "ih" {
      if at.in_have {
        return Err(err(&plan.prop, "E022", "(ih ...) cannot be cited inside a have: a have is proved on its own, without the induction hypothesis. Cite (use (ih ...)) in the case's own steps instead, or state the fact as a lemma"));
      }
      if !at.in_induct {
        return Err(err(&plan.prop, "E022", "(ih ...) is only available inside (induct ...)"));
      }
      if at.lex {
        return Err(err(&plan.prop, "E022", "(ih ...): the def followed has an order over several arguments, so its induction hypotheses are at its own recursive calls, which auto uses by itself. Cite lemmas with (use ...) instead"));
      }
      let shown = args.iter().map(show).collect::<Vec<_>>().join(" ");
      if args.len() != plan.vars.len() {
        return Err(err(&plan.prop, "E022", format!("(ih ...) takes {} arguments, one per value parameter", plan.vars.len())));
      }
      if let Some(v) = &at.induct_var {
        let k = plan.vars.iter().position(|(n, _, _)| n == v).unwrap();
        let a = &args[k];
        if !a.as_sym().is_some_and(|n| at.subterms.iter().any(|s| &**s == n)) {
          return Err(err(&plan.prop, "E022", format!("(ih {shown}): {} is not a strict subterm of {v}", show(a))));
        }
      }
      let mut es = vec![];
      for a in args {
        es.push(self.canon_term(cx, plan, a, at)?.0);
      }
      h.ih_cites.push((es, at.tests.clone()));
      return Ok(());
    }
    // an interface law: O.refl
    if let Some((_, lp, vars)) = plan.laws.iter().find(|(n, _, _)| &**n == name).cloned() {
      if args.len() != vars.len() {
        return Err(err(&plan.prop, "E020", format!("(use {}): {name} takes {} arguments", show(x), vars.len())));
      }
      let mut es = vec![];
      for a in args {
        es.push(self.canon_term(cx, plan, a, at)?.0);
      }
      h.law_insts.push((lp, vars, es));
      return Ok(());
    }
    let Some(q) = self.prog.props.get(name).cloned() else { return Err(err(&plan.prop, "E020", format!("(use {}): unknown property {name}", show(x)))) };
    if args.len() != q.params.len() {
      return Err(err(&plan.prop, "E020", format!("(use {}): {name} has {} parameters", show(x), q.params.len())));
    }
    let thm = self.ensure(plan, name)?;
    let (es, hps) = self.prop_instance(cx, plan, &q, thm, args, at)?;
    plan.uses.push(name.into());
    h.insts.push((thm, es, hps, at.tests.clone()));
    Ok(())
  }

  /// The theorem of a cited property, proving it first if needed.
  fn ensure(&mut self, plan: &Plan, name: &str) -> R<u32> {
    if !self.prog.props.contains_key(name) {
      return Err(err(&plan.prop, "E020", format!("(use {name}): {name} is not a property")));
    }
    if let Some(&t) = self.thm_of.get(name) {
      return Ok(t);
    }
    match self.prove_prop(name)? {
      Status::Proven { .. } => Ok(self.thm_of[name]),
      _ => Err(Fail::Blocked(vec![name.into()])),
    }
  }

  /// The substitution of a cited property's theorem at the arguments written
  /// (template arguments as function terms), and proofs of its laws: the
  /// citing theorem's own, or else proved at the impls passed.
  fn prop_instance(&mut self, cx: &mut Ctx, plan: &Plan, q: &Prop, thm: u32, args: &[Sexp], at: &At) -> R<(Vec<E>, Vec<P>)> {
    let n = self.pr.lg.env.thms[thm as usize].args.len();
    let mut sub: Vec<Option<E>> = vec![None; n];
    let nk = self.pr.lg.template_keys(&q.params).len();
    let (mut fi, mut vi) = (0, nk);
    for (prm, a) in q.params.iter().zip(args) {
      if prm.ty.is_template() {
        for f in self.targ_of_sexp(cx, plan, a, &prm.ty)? {
          sub[fi] = Some(f);
          fi += 1;
        }
      } else {
        sub[vi] = Some(self.canon_term(cx, plan, a, at)?.0);
        vi += 1;
      }
    }
    let hyps = self.pr.lg.env.thms[thm as usize].hyps.clone();
    let mut hps = vec![];
    for (k, hy) in hyps.iter().enumerate() {
      // the citing theorem's own law
      let mut found = None;
      for &(st, p) in &plan.law_hyps {
        let mut s2 = sub.clone();
        if cx.match_tmpl(hy, st, &mut s2) {
          sub = s2;
          found = Some(p);
          break;
        }
      }
      if let Some(p) = found {
        hps.push(p);
        continue;
      }
      // else: at fresh bound variables, by the closing step from the impls' laws
      let mut vs = vec![];
      tmpl_bound_vars(hy, &self.pr.lg.env.thms[thm as usize].args, &mut vs);
      for v in vs {
        if sub[v as usize].is_none() {
          sub[v as usize] = Some(cx.dummy(self.pr.lg.obj()));
        }
      }
      let full: Vec<E> = sub.iter().map(|e| e.unwrap_or_else(|| cx.var(0))).collect();
      let st = cx.inst(&self.pr.lg.env, hy, &full, &[])?;
      match self.discharge_law(cx, st)? {
        Some(p) => hps.push(p),
        None => {
          let what = format!("{} (law {})", q.name, k + 1);
          return Err(err(&plan.prop, "E021", format!("(use ({} ..)): could not show the interface law {what} for the arguments given", q.name)));
        }
      }
    }
    crate::prover::fill_bound(&self.pr.lg.env, cx, thm, &mut sub);
    if sub.iter().any(Option::is_none) {
      return Err(Fail::Kernel(KernelError(format!("internal: the instance of {} is incomplete", q.name))));
    }
    Ok((sub.into_iter().map(Option::unwrap).collect(), hps))
  }

  /// `A. x .. holds b`, a law at impls' methods: `holds b` by the closing step
  /// with the impls' proven obligations as rules, then generalized.
  fn discharge_law(&mut self, cx: &mut Ctx, st: E) -> R<Option<P>> {
    let env = &self.pr.lg.env;
    let (al, holds_t) = (env.term_id("al"), env.term_id("holds"));
    let mut vs = vec![];
    let mut b = st;
    while let Node::App(t, xs) = cx.node(b).clone() {
      if t != al {
        break;
      }
      vs.push(xs[0]);
      b = xs[1];
    }
    let Node::App(t, xs) = cx.node(b).clone() else { return Ok(None) };
    if t != holds_t {
      return Ok(None);
    }
    let goal = xs[0];
    let mut rules = vec![];
    for imp in self.prog.impls.values().cloned().collect::<Vec<_>>() {
      for l in self.prog.ifaces[&imp.iface].props.clone() {
        let name = format!("{}.{}", imp.name, l.short);
        if let Ok(Some(Status::Proven { .. })) = self.prove_impl(&imp.name, &l.name).map(Some) {
          if let Some(&t) = self.thm_of.get(&*name) {
            if let Some(r) = rule_of(&self.pr.lg.env, t, &name) {
              rules.push(r);
            }
          }
        }
      }
    }
    let saved = (std::mem::take(&mut self.pr.rules), std::mem::take(&mut self.pr.insts), std::mem::take(&mut self.pr.splits), std::mem::take(&mut self.pr.law_insts), self.pr.budget);
    if std::env::var("CANON_DEBUG").is_ok() {
      eprintln!("[discharge] {} rules: {:?}", rules.len(), rules.iter().map(|r| r.name.clone()).collect::<Vec<_>>());
    }
    self.pr.set_rules(rules);
    self.pr.budget = 100_000;
    let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
    let c0 = Context::of(&self.pr.lg.env, cx, tru)?;
    let r = self.pr.prove_leaf(cx, &c0, goal);
    (self.pr.rules, self.pr.insts, self.pr.splits, self.pr.law_insts, self.pr.budget) = saved;
    let mut p = match r? {
      Ok(p) => self.pr.lg.env.use_thm(cx, "trud", &[p], &[], None)?,
      Err(_) => return Ok(None),
    };
    for &v in vs.iter().rev() {
      p = self.pr.lg.env.use_thm(cx, "ax_gen", &[p], &[("x", v)], None)?;
    }
    Ok(Some(p))
  }

  /// The function terms of a template argument written in a proof: an impl,
  /// a def, or one of the property's own function or interface parameters.
  fn targ_of_sexp(&mut self, cx: &mut Ctx, plan: &Plan, a: &Sexp, pty: &Ty) -> R<Vec<E>> {
    use crate::elab::Targ;
    let Some(n) = a.as_sym() else { return Err(err(&plan.prop, "E020", format!("{}: a function argument here must be a name (lambdas are not in the Rust prover yet)", show(a)))) };
    let ta = if self.prog.impls.contains_key(n) {
      Targ::Impl(n.into())
    } else if plan.tparams.iter().any(|(m, t)| &**m == n && matches!(t, Ty::Iface(..))) {
      Targ::IParam(n.into())
    } else if plan.tparams.iter().any(|(m, _)| &**m == n) {
      Targ::TParam(n.into())
    } else if self.prog.defs.contains_key(n) {
      Targ::Def(n.into())
    } else {
      return Err(err(&plan.prop, "E020", format!("{n} is not an impl, a def or a function parameter")));
    };
    Ok(self.pr.lg.targ_funs(cx, &ta, pty, &plan.tsc)?)
  }

  /// A Canon term written in the proof, in the property's scope plus the case's bindings.
  pub(crate) fn canon_term(&mut self, cx: &mut Ctx, plan: &Plan, x: &Sexp, at: &At) -> R<(E, Ty)> {
    let mut vars: Vec<(Sym, Ty)> = plan.tparams.clone();
    vars.extend(plan.vars.iter().map(|(n, _, t)| (n.clone(), t.clone())));
    vars.extend(at.binds.iter().map(|(n, _, t)| (n.clone(), t.clone())));
    let e: Expr = self.prog.term(x, &vars, &plan.prop.name)?;
    self.pr.ensure_prims(&e)?;
    let mut calls = vec![];
    crate::elab::walk(&e, &mut |y| {
      if let ExprK::Call { name, .. } = &y.k {
        calls.push(name.clone());
      }
    });
    for c in calls {
      self.admit(&c)?;
    }
    self.pr.refresh_defs();
    let mut sc: Vec<(Sym, E)> = plan.tsc.clone();
    sc.extend(plan.vars.iter().map(|(n, v, _)| (n.clone(), *v)));
    sc.extend(at.binds.iter().map(|(n, v, _)| (n.clone(), *v)));
    let t = self.pr.lg.term(cx, &e, &sc, &[])?;
    Ok((t, e.ty.clone()))
  }

  /// The terms `(cases e)` splits on: e itself for a Bool, else the tests of all but the last constructor.
  pub(crate) fn split_terms(&mut self, cx: &mut Ctx, plan: &Plan, on: &Sexp, x: E, ty: &Ty) -> R<Vec<E>> {
    let t = self.prog.metas.zonk(ty, false);
    match &t {
      Ty::Con(n, _) if &**n == "Bool" => Ok(vec![x]),
      Ty::Con(n, _) if self.prog.types.get(n).is_some_and(|d| !d.opaque) => {
        let ctors = self.prog.types[n].ctors.clone();
        let mut out = vec![];
        for c in &ctors[..ctors.len() - 1] {
          out.push(self.pr.lg.ctor_test(cx, c, x)?);
        }
        Ok(out)
      }
      _ => Err(err(&plan.prop, "E020", format!("(cases {}): only values of a datatype and Bool terms can be split", show(on)))),
    }
  }

  /// The value and type an induction's `(case ...)` patterns take apart.
  fn induct_subject(&mut self, cx: &mut Ctx, plan: &Plan, arg: Option<&Sexp>) -> R<Option<(E, Ty)>> {
    match arg {
      Some(a) if a.as_sym().is_some() => {
        let n = a.as_sym().unwrap();
        Ok(plan.vars.iter().find(|(m, _, _)| &**m == n).map(|(_, v, t)| (*v, t.clone())))
      }
      Some(a) => {
        let (t, _) = self.canon_term(cx, plan, a, &At::default())?;
        let Node::App(f, args) = cx.node(t).clone() else { return Ok(None) };
        let k = match self.pr.lg.measured.get(&f) {
          Some(&k) => k,
          // (a lexicographic order: the parameter its body first matches on)
          None if self.pr.lg.lex.contains_key(&f) || self.pr.lg.explicit.contains_key(&f) => {
            let Some(d) = self.prog.defs.values().find(|d| self.pr.lg.defs.get(&d.name).is_some_and(|i| i.term == f)) else { return Ok(None) };
            let Some(ExprK::Match { scrut, .. }) = d.body.as_ref().map(|b| &b.k) else { return Ok(None) };
            let ExprK::Var(n) = &scrut.k else { return Ok(None) };
            let Some(k) = d.params.iter().position(|p| &p.name == n) else { return Ok(None) };
            k
          }
          None => return Ok(None),
        };
        Ok(plan.vars.iter().find(|(_, v, _)| *v == args[k]).map(|(_, v, t)| (*v, t.clone())))
      }
      None => self.default_var(plan),
    }
  }

  fn case_steps(&mut self, cx: &mut Ctx, plan: &mut Plan, c: &Sexp, h: &mut Hints, at: &At, on: Option<(E, Ty)>, src: &Sexp) -> R<()> {
    let Some(l) = c.as_list().filter(|l| l.first().is_some_and(|x| x.is_sym("case")) && l.len() >= 2) else {
      let name = &plan.prop.name;
      let more = if c.is_sym("?") || c.is_sym("todo") || c.head().is_some() {
        format!("; steps for one case go inside its (case pattern step ...), and `canon ask FILE '(plan {name})'` lists the cases, as (induct x (case (cons h t) {})); steps for every case go before the induct", show(c))
      } else {
        String::new()
      };
      return Err(err(&plan.prop, "E020", format!("expected (case pattern step ...), got {}{more}", show(c))));
    };
    let Some((x, ty)) = on else { return Err(err(&plan.prop, "E020", "(case ...) needs an induction on a variable or a call that matches on one")) };
    let pat = &l[1];
    let mut rest = &l[2..];
    let mut at2 = at.clone();
    if pat.is_sym("true") || pat.is_sym("false") {
      let t = if pat.is_sym("true") { x } else { cx.app_n(&self.pr.lg.env, "NOT", &[x])? };
      at2.tests.push(t);
      at2.shown.push(if pat.is_sym("true") { src.clone() } else { Sexp::list(vec![Sexp::sym("not"), src.clone()]) });
    } else {
      self.pat_bind(cx, plan, pat, x, &ty, &mut at2)?;
      if !pat.is_sym("_") {
        at2.where_.push(Sexp::list(vec![src.clone(), pat.clone()]));
      }
    }
    if rest.first().is_some_and(|s| s.is_sym(":if")) && rest.len() >= 2 {
      let (g, _) = self.canon_term(cx, plan, &rest[1], &at2)?;
      at2.tests.push(g);
      at2.shown.push(rest[1].clone());
      rest = &rest[2..];
    }
    self.steps(cx, plan, rest, h, &at2)
  }

  /// Bind a pattern's variables to the fields of x; its constructor tests go to the case's tests.
  fn pat_bind(&mut self, cx: &mut Ctx, plan: &Plan, p: &Sexp, x: E, ty: &Ty, at: &mut At) -> R<()> {
    if p.is_sym("_") {
      return Ok(());
    }
    if let Some(n) = p.as_sym() {
      if !self.prog.ctors.contains_key(n) {
        at.binds.push((n.into(), x, ty.clone()));
        at.subterms.push(n.into());
        return Ok(());
      }
    }
    let (cn, ps): (&str, &[Sexp]) = match p {
      Sexp::Sym(n) => (n, &[]),
      Sexp::List(l) if !l.is_empty() && l[0].as_sym().is_some() => (l[0].as_sym().unwrap(), &l[1..]),
      _ => return Err(err(&plan.prop, "E020", format!("bad pattern {}", show(p)))),
    };
    if !self.prog.ctors.contains_key(cn) {
      return Err(err(&plan.prop, "E020", format!("unknown constructor {cn} in a case")));
    }
    let (result, fields) = self.prog.ctor_type(cn);
    self.prog.metas.unify(&result, ty);
    if ps.len() != fields.len() {
      return Err(err(&plan.prop, "E020", format!("{cn} has {} fields", fields.len())));
    }
    let t = self.pr.lg.ctor_test(cx, cn, x)?;
    at.tests.push(t);
    for (k, q) in ps.iter().enumerate() {
      let y = self.pr.lg.field(cx, cn, k, x)?;
      let fty = self.prog.metas.zonk(&fields[k], false);
      self.pat_bind(cx, plan, q, y, &fty, at)?;
    }
    Ok(())
  }

  /// (have term step ...): a lemma under the case's tests, then an instance of it.
  fn have(&mut self, cx: &mut Ctx, plan: &mut Plan, term: &Sexp, sub: &[Sexp], h: &mut Hints, at: &At) -> R<()> {
    let (t, _) = self.canon_term(cx, plan, term, at)?;
    let mut hyps = at.tests.clone();
    hyps.extend(plan.hyps.iter().copied());
    // (and the property's own hypotheses: a have is proved under the case's
    // hypotheses, which include `h` of `(implies h c)`)
    let mut body = plan.prop.body.clone();
    while let ExprK::Prim { op: Prim::Implies, args, .. } = &body.k {
      let a = args[0].clone();
      hyps.push(self.canon_term_expr(cx, plan, &a)?);
      body = args[1].clone();
    }
    let goal = self.implies(cx, &hyps, t)?;
    plan.lemmas += 1;
    let name = format!("t_{}_have{}", mangle(&plan.prop.name), plan.lemmas);
    let inherit = Hints { rules: h.rules.clone(), ..Hints::default() };
    let at2 = At { in_induct: false, in_have: at.in_induct || at.in_have, ..at.clone() };
    // (the outer proof's hints are its own)
    let saved = (self.pr.rules.clone(), self.pr.insts.clone(), self.pr.splits.clone());
    let p = self.prove_goal(cx, plan, goal, sub, &at2, &inherit);
    (self.pr.rules, self.pr.insts, self.pr.splits) = saved;
    let id = self.pr.lg.env.add_thm(&name, cx, p?, false)?;
    // (the lemma is over all of the theorem's variables, its laws its hypotheses)
    let args: Vec<E> = (0..cx.vars.len()).map(|i| cx.var(i)).collect();
    let hps: Vec<P> = plan.law_hyps.iter().map(|(_, p)| *p).collect();
    h.insts.push((id, args, hps, at.tests.clone()));
    Ok(())
  }

  // -------------------------------------------------------------------------
  // induction

  /// The first call in the property's conclusion of a recursive def, whose measured argument is a variable.
  fn default_call(&mut self, plan: &Plan) -> R<Option<(Expr, Option<usize>)>> {
    let body = match &plan.prop.body.k {
      ExprK::Prim { op: Prim::Implies, args, .. } => &args[1],
      _ => &plan.prop.body,
    };
    let mut cands = vec![];
    crate::elab::walk(body, &mut |x| {
      if let ExprK::Call { name, .. } = &x.k {
        cands.push((name.clone(), x.clone()));
      }
    });
    for (n, x) in cands {
      let Some(d) = self.prog.defs.get(&n) else { continue };
      if d.self_calls == 0 {
        continue;
      }
      let info = self.admit(&n)?;
      if self.pr.lg.lex.contains_key(&info.term) || self.pr.lg.explicit.contains_key(&info.term) {
        // (a lexicographic order: on all the arguments, distinct variables)
        if let ExprK::Call { args, .. } = &x.k {
          let vs: Vec<&Sym> = args.iter().filter_map(|a| if let ExprK::Var(v) = &a.k { Some(v) } else { None }).collect();
          if vs.len() == args.len() && vs.iter().enumerate().all(|(i, v)| !vs[..i].contains(v)) {
            return Ok(Some((x, None)));
          }
        }
        continue;
      }
      let Some(&k) = self.pr.lg.measured.get(&info.term) else { continue };
      // (the measured position counts the function arguments; the call's are its values)
      let k = k - self.pr.lg.nfun.get(&info.term).copied().unwrap_or(0);
      if let ExprK::Call { args, .. } = &x.k {
        if matches!(args.get(k).map(|a| &a.k), Some(ExprK::Var(_))) {
          return Ok(Some((x, Some(k))));
        }
      }
    }
    Ok(None)
  }

  fn default_var(&mut self, plan: &Plan) -> R<Option<(E, Ty)>> {
    let Some((x, Some(k))) = self.default_call(plan)? else { return Ok(None) };
    let ExprK::Call { args, .. } = &x.k else { return Ok(None) };
    let ExprK::Var(n) = &args[k].k else { return Ok(None) };
    Ok(plan.vars.iter().find(|(m, _, _)| m == n).map(|(_, v, t)| (*v, t.clone())))
  }

  /// The induction asked for: variable, def followed, its arguments, measured position.
  pub(crate) fn induction(&mut self, cx: &mut Ctx, plan: &Plan, arg: Option<&Sexp>, _goal: E) -> R<(E, u32, Vec<E>, usize)> {
    let call: E = match arg {
      Some(a) if a.as_sym().is_some() => {
        let n = a.as_sym().unwrap();
        let Some((_, v, t)) = plan.vars.iter().find(|(m, _, _)| &**m == n).cloned() else {
          return Err(err(&plan.prop, "E020", format!("(induct {n}): {n} is not a parameter")));
        };
        // induction on a datatype: following its type predicate
        let Some(p) = self.pr.lg.type_hyp(cx, &t, v)? else {
          return Err(err(&plan.prop, "E020", format!("(induct {n}): {n} is not of a recursive datatype")));
        };
        self.pr.refresh_defs();
        p
      }
      Some(a) => {
        let (t, _) = self.canon_term(cx, plan, a, &At::default())?;
        if let Node::App(f, _) = cx.node(t) {
          if let Some((dn, _)) = self.pr.lg.defs.iter().find(|(_, d)| d.term == *f && !d.recursive) {
            return Err(err(&plan.prop, "E020", format!("(induct {}): {dn} is not recursive, so it gives no induction; split its cases with (cases ...) instead", show(a))));
          }
        }
        if !matches!(cx.node(t), Node::App(f, _) if self.pr.lg.measured.contains_key(f) || self.pr.lg.lex.contains_key(f) || self.pr.lg.explicit.contains_key(f)) {
          return Err(err(&plan.prop, "E020", format!("(induct {}): expected a call of a recursive def", show(a))));
        }
        t
      }
      None => {
        let Some((x, _)) = self.default_call(plan)? else {
          return Err(Fail::Kernel(KernelError("there is no recursive call on a variable to induct on".into())));
        };
        self.canon_term_expr(cx, plan, &x)?
      }
    };
    let Node::App(f, args) = cx.node(call).clone() else { unreachable!() };
    if self.pr.lg.lex.contains_key(&f) || self.pr.lg.explicit.contains_key(&f) {
      return Ok((args[0], f, args.to_vec(), 0));
    }
    let Some(&k) = self.pr.lg.measured.get(&f) else {
      let what = arg.map_or("(induct)".to_string(), |a| format!("(induct {})", show(a)));
      return Err(err(&plan.prop, "E020", format!("{what}: no recursion to follow")));
    };
    let v = args[k];
    if !matches!(cx.node(v), Node::Var(_)) {
      let what = arg.map_or("(induct)".to_string(), |a| format!("(induct {})", show(a)));
      return Err(err(&plan.prop, "E020", format!("{what}: the argument the def recurses on must be a variable")));
    }
    Ok((v, f, args.to_vec(), k))
  }

  fn canon_term_expr(&mut self, cx: &mut Ctx, plan: &Plan, e: &Expr) -> R<E> {
    let mut sc: Vec<(Sym, E)> = plan.tsc.clone();
    sc.extend(plan.vars.iter().map(|(n, v, _)| (n.clone(), *v)));
    Ok(self.pr.lg.term(cx, e, &sc, &[])?)
  }
}

/// The theorems a proof applies (its whole DAG).
/// `s` with every list nested deeper than `d` replaced by `...`.
fn cap_depth(s: &Sexp, d: usize) -> Sexp {
  match s.as_list() {
    Some(_) if d == 0 => Sexp::sym("..."),
    Some(l) => Sexp::list(l.iter().map(|x| cap_depth(x, d - 1)).collect()),
    None => s.clone(),
  }
}

pub(crate) fn used_thms(cx: &Ctx, p: P, out: &mut HashSet<u32>) {
  let mut seen = HashSet::new();
  let mut todo = vec![p];
  while let Some(q) = todo.pop() {
    if !seen.insert(q) {
      continue;
    }
    match cx.pnode(q) {
      crate::kernel::PNode::Thm { thm, hyps, .. } => {
        out.insert(*thm);
        todo.extend(hyps.iter().copied());
      }
      crate::kernel::PNode::Conv { p, .. } => todo.push(*p),
      crate::kernel::PNode::Hyp(_) => {}
    }
  }
}

/// The bound variables (by index) in a template.
fn tmpl_bound_vars(t: &crate::kernel::Tmpl, args: &[crate::kernel::ArgTy], out: &mut Vec<u32>) {
  match t {
    crate::kernel::Tmpl::Var(v) => {
      if args[*v as usize].bound && !out.contains(v) {
        out.push(*v);
      }
    }
    crate::kernel::Tmpl::App(_, xs) => xs.iter().for_each(|x| tmpl_bound_vars(x, args, out)),
    _ => {}
  }
}
