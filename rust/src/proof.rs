//! Proving the gate's items: a `defthm` by the waterfall (`waterfall.rs`,
//! ADR 0003), an impl's obligation for an interface law by the closing step,
//! a def's measure obligations with the theorems proved before as rules.
//!
//! A property is a theorem `holds (IMPLIES (type hyps) body)` over its value
//! parameters; mm0-c checks it with the rest of the program's theorems.

use crate::elab::{Expr, ExprK, Program, Prop};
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
  /// What the session has proved (cloned for the incremental checker's marks).
  pub st: SessionState,
}

/// A session's results: owned, so that a clone is a complete snapshot (the
/// incremental checker, `gate::Stepper`).
#[derive(Clone, Default)]
pub struct SessionState {
  results: HashMap<Sym, Status>,
  pub(crate) thm_of: HashMap<Sym, u32>,
  stack: Vec<Sym>,
  pub(crate) reports: Vec<Sexp>,
  /// Every proven property that can be a rule, in the order proved, and the
  /// enabled set (ADR 0003: rules are global).
  pub(crate) global_rules: crate::rules::RuleBase,
  /// Record each proved theorem's steps (`--steps`, the editor), and the records, by theorem.
  pub record_steps: bool,
  pub(crate) steps: Vec<(Sym, Sexp)>,
  /// How much of the suggestion pipeline a failed theorem's checkpoints run
  /// (`suggest.rs`): the fast steps, those and what the full check needs, or none (a trial).
  pub suggest: crate::suggest::Mode,
  /// Properties taken as proved, without a proof: the candidate lemma of a
  /// suggestion trial (`suggest.rs`), on a session that is rolled back after it.
  pub(crate) assume: HashSet<Sym>,
}

/// What a theorem's hints (`:use`, `:cases`) ask for.
#[derive(Default, Clone)]
pub(crate) struct Hints {
  /// Cited instances: theorem, full substitution, proofs of its hypotheses
  /// (laws), and the tests of the case that cites it (none: a hint is on a goal).
  pub(crate) insts: Vec<(u32, Vec<E>, Vec<P>, Vec<E>)>,
  /// Cited instances of interface laws: the law's hypothesis proof, its bound variables, the arguments.
  pub(crate) law_insts: Vec<(P, Vec<E>, Vec<E>)>,
  pub(crate) splits: Vec<E>,
}

/// One proof: its property, variables and statement.
pub(crate) struct Plan {
  pub(crate) prop: Prop,
  /// The value parameters: name, variable, type.
  pub(crate) vars: Vec<(Sym, E, Ty)>,
  pub(crate) hyps: Vec<E>,
  pub(crate) uses: Vec<Sym>,
  /// The function and interface parameters, and the terms of their keys (`f`, `O.le` ..).
  pub(crate) tparams: Vec<(Sym, Ty)>,
  pub(crate) tsc: Vec<(Sym, E)>,
  /// The interface laws, hypotheses of the theorem: `O.refl`, its proof, its bound variables.
  pub(crate) laws: Vec<(Sym, P, Vec<E>)>,
  pub(crate) law_hyps: Vec<(E, P)>,
  /// The theorems the proof used.
  pub(crate) used: HashSet<u32>,
}

/// How many near-misses a checkpoint lists.
pub(crate) const NEAR_MISSES: usize = 8;

fn err(p: &Prop, code: &'static str, msg: impl Into<String>) -> Fail { Fail::Canon(CanonError::new(&*p.name, code, msg)) }
/// [`err`], about the form `x` of the theorem's hints (its `:at`).
fn err_at(p: &Prop, code: &'static str, msg: impl Into<String>, x: &Sexp) -> Fail { Fail::Canon(CanonError::new(&*p.name, code, msg).about(x)) }

/// Where a checkpoint's hints go (`hgoal`) and the names they may use: the
/// theorem's variables, and on a case of the induction the case's; `split`,
/// the variables not to split.
fn hint_site<'b>(plan: &Plan, hgoal: Option<String>, iv: &crate::report::Induction, split: &'b HashSet<Sym>) -> crate::report::HintSite<'b> {
  let mut names: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
  if hgoal.as_deref().is_some_and(|g| g != "Goal") {
    names.extend(iv.case_vars.iter().cloned());
  }
  crate::report::HintSite { goal: hgoal, names, split }
}

impl<'a, 'p> Session<'a, 'p> {
  pub fn new(lg: &'a mut Logic<'p>) -> Session<'a, 'p> {
    let prog = lg.prog.clone();
    Session { pr: Prover::new(lg), prog, st: SessionState::default() }
  }

  /// A session from its parts: the logic, the prover's and the session's own
  /// state, and the program copy (the incremental checker, `gate::Stepper`).
  pub fn from_parts(lg: &'a mut Logic<'p>, pst: crate::prover::ProverState, prog: Program, st: SessionState) -> Session<'a, 'p> { Session { pr: Prover { lg, st: pst }, prog, st } }

  /// The parts of [`Session::from_parts`].
  pub fn into_parts(self) -> (crate::prover::ProverState, Program, SessionState) { (self.pr.st, self.prog, self.st) }

  pub fn take_reports(&mut self) -> Vec<Sexp> { std::mem::take(&mut self.st.reports) }

  /// Forget the result of a property, so that the next `prove_prop` proves it again (a suggestion trial).
  pub(crate) fn forget(&mut self, name: &str) { self.st.results.remove(name); }

  /// The proof records made since the last call (`steps.rs`).
  pub fn take_steps(&mut self) -> Vec<(Sym, Sexp)> { std::mem::take(&mut self.st.steps) }

  /// The measure items of a def: `f.measure.1` ..
  fn measure_items(&self, def: &str) -> Vec<Sym> {
    let n = self.prog.defs.get(def).map_or(1, |d| d.self_calls.max(1));
    (1..=n).map(|k| format!("{def}.measure.{k}").into()).collect()
  }

  /// Admit a def and what it calls. A def with its own `:measure` has its
  /// obligations proved with the theorems proved so far as rules (in the
  /// gate's order, those before it). Blocked, on its measure items, when it
  /// cannot be shown to terminate.
  pub(crate) fn admit(&mut self, name: &str) -> R<crate::logic::DefInfo> {
    if let Some(i) = self.pr.lg.st.defs.get(name) {
      return Ok(i.clone());
    }
    let Some(d) = self.prog.defs.get(name).cloned() else { return Ok(self.pr.admit(name)?) };
    // (a lambda capturing a value of the def, or of a def of its group: E016 at the lambda)
    for g in std::iter::once(&d.name).chain(d.group.iter()) {
      if let Some(e) = self.prog.capture_errors.get(g) {
        return Err(Fail::Canon(e.clone()));
      }
    }
    for c in crate::prover::callees(&d) {
      self.admit(&c)?;
    }
    if d.measure.is_some() && d.self_calls > 0 && !self.pr.st.measure_rules.contains_key(name) {
      let rules = self.st.global_rules.enabled_rules(&Default::default());
      self.pr.st.measure_rules.insert(name.into(), rules);
    }
    match self.pr.admit(name) {
      Ok(i) => Ok(i),
      Err(_) if self.pr.st.unadmitted.contains_key(name) => Err(Fail::Blocked(self.measure_items(name))),
      Err(e) => Err(Fail::Kernel(e)),
    }
  }

  /// The status of a def's measure items: proven when it is admitted (listed
  /// only for a def with its own `:measure`), open when it cannot be shown
  /// to terminate.
  pub fn prove_measure(&mut self, def: &str) -> Result<Option<Status>, CanonError> {
    let has = self.prog.defs.get(def).is_some_and(|d| d.measure.is_some());
    match self.admit(def) {
      Ok(_) if has => Ok(Some(Status::Proven { uses: vec![] })),
      Ok(_) => Ok(None),
      // (a lambda capturing a value: a structural recursion is not in question)
      Err(Fail::Canon(e)) if e.code == "E016" && !has => Ok(None),
      Err(Fail::Canon(e)) => Err(e),
      Err(_) if self.pr.st.unadmitted.contains_key(def) || has => Ok(Some(Status::Open { code: "E030" })),
      Err(_) => Ok(None),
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
    let lams = Logic::lam_var_infos(crate::elab::lam_depth(body), obj);
    let nl = lams.len();
    vinfo.extend(lams);
    let mut cx = Ctx::new(&self.pr.lg.env, vinfo);
    let saved_lam = self.pr.lg.set_lam(&cx, nl);
    let r = self.simp_query1(&mut cx, params, body);
    self.pr.lg.restore_lam(saved_lam);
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
    self.pr.set_global_rules(self.st.global_rules.enabled_rules(theory));
    let env = &self.pr.lg.env;
    self.pr.st.disabled = theory.iter().filter(|n| self.prog.defs.contains_key(n.as_str())).map(|n| format!("c_{}", mangle(n))).filter(|t| env.has_term(t)).map(|t| env.term_id(&t)).collect();
    self.pr.st.insts = vec![];
    self.pr.st.law_insts = vec![];
    self.pr.st.splits = vec![];
    self.pr.st.ih_cites = vec![];
    self.pr.st.budget = 200_000;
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
    let mut rules: Vec<Sexp> = prog0.def_order.iter().filter(|n| self.pr.lg.st.defs.get(*n).is_some_and(|d| opened.contains(&env.terms[d.term as usize].name))).map(|n| Sexp::Sym(n.clone())).collect();
    // (and the theorems whose rules it used, oldest first)
    rules.extend(self.st.global_rules.enabled_rules(&self.prog.theory).iter().rev().filter(|r| used.contains(&r.thm)).map(|r| Sexp::sym(&r.name)));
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
    if let Some(r) = self.st.results.get(name) {
      return Ok(r.clone());
    }
    // a theorem of a mutual group: the group, proved together (each member's status)
    if let Some(group) = self.prog.thm_group.get(name).cloned() {
      let saved = (std::mem::take(&mut self.pr.st.rules), std::mem::take(&mut self.pr.st.insts), std::mem::take(&mut self.pr.st.splits), self.pr.st.budget);
      let r = self.prove_group(&group);
      (self.pr.st.rules, self.pr.st.insts, self.pr.st.splits, self.pr.st.budget) = saved;
      let st = match r {
        Ok(uses) => Status::Proven { uses },
        Err(Fail::Open(code)) => Status::Open { code },
        Err(Fail::Blocked(w)) => Status::Blocked { waits_on: w },
        Err(Fail::Kernel(e)) => {
          self.st.reports.push(Sexp::list(vec![Sexp::sym("stuck"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("E021"), Sexp::sym(":message"), Sexp::str(&e.0)]));
          Status::Open { code: "E021" }
        }
        Err(Fail::Canon(e)) => {
          for g in &group {
            self.st.results.insert(g.clone(), Status::Open { code: e.code });
          }
          return Err(e);
        }
      };
      for g in &group {
        self.st.results.insert(g.clone(), st.clone());
      }
      return Ok(st);
    }
    if self.st.stack.iter().any(|n| &**n == name) {
      let mut cycle: Vec<Sym> = self.st.stack.iter().skip_while(|n| &***n != name).cloned().collect();
      cycle.push(name.into());
      let text = cycle.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(" -> ");
      return Err(CanonError::new(&*cycle[0], "E013", format!("circular citation: {text}")).with_extra(vec![Sexp::sym(":cycle"), Sexp::list(cycle.iter().map(|s| Sexp::Sym(s.clone())).collect())]));
    }
    self.st.stack.push(name.into());
    // (a cited proof runs inside another: keep the outer one's hints)
    let saved = (std::mem::take(&mut self.pr.st.rules), std::mem::take(&mut self.pr.st.insts), std::mem::take(&mut self.pr.st.splits), self.pr.st.budget);
    let r = self.prove_prop1(name, prop, self_impl);
    (self.pr.st.rules, self.pr.st.insts, self.pr.st.splits, self.pr.st.budget) = saved;
    self.st.stack.pop();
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
          for n in &self.pr.st.recent_rules {
            if !looped.contains(n) && self.pr.st.recent_rules.iter().filter(|m| *m == n).count() > 2 {
              looped.push(n.clone());
            }
          }
        }
        if looped.is_empty() {
          r.extend([Sexp::sym(":message"), Sexp::str(&e.0)]);
        } else {
          r.extend([Sexp::sym(":looped"), Sexp::list(looped.iter().map(|n| Sexp::sym(n)).collect())]);
        }
        self.st.reports.push(Sexp::list(r));
        Status::Open { code: "E021" }
      }
      Err(Fail::Canon(e)) => {
        self.st.results.insert(name.into(), Status::Open { code: e.code });
        return Err(e);
      }
    };
    self.st.results.insert(name.into(), st.clone());
    Ok(st)
  }

  fn prove_prop1(&mut self, name: &str, prop: Prop, self_impl: Option<Sym>) -> R<Vec<Sym>> {
    // (a defthm whose options are in error is open with that error)
    if let Some(e) = self.prog.thm_errors.get(name) {
      return Err(Fail::Canon(e.clone()));
    }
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
    // (one more per level of lambdas nested in lambdas)
    let lams = Logic::lam_var_infos(crate::elab::lam_depth(&prop.body), obj);
    let nl = lams.len();
    vinfo.extend(lams);
    let mut cx = Ctx::new(&self.pr.lg.env, vinfo);
    let saved_lam = self.pr.lg.set_lam(&cx, nl);
    let saved_impl = std::mem::replace(&mut self.pr.lg.st.self_impl, self_impl.clone());
    let r = self.prove_prop2(name, prop, &mut cx, keys, vals, tparams, lawspecs);
    self.pr.lg.restore_lam(saved_lam);
    self.pr.lg.st.self_impl = saved_impl;
    r
  }

  #[allow(clippy::too_many_arguments)]
  fn prove_prop2(&mut self, name: &str, prop: Prop, cx: &mut Ctx, keys: Vec<Sym>, vals: Vec<crate::elab::Param>, tparams: Vec<(Sym, Ty)>, lawspecs: Vec<(Sym, Sym, Prop)>) -> R<Vec<Sym>> {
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
    let mut plan = Plan { prop, vars, hyps, uses: vec![], tparams, tsc, laws, law_hyps, used: HashSet::new() };
    // (a defthm by the waterfall; an impl obligation, which has no hints, too)
    let spec = self.prog.thms.get(name).cloned();
    // (a property assumed for a suggestion trial: its statement, with no
    // proof, and its rule; the session is rolled back after the trial)
    if self.st.assume.contains(name) {
      let concl = crate::proofs::holds(&self.pr.lg.env, cx, goal)?;
      let id = self.pr.lg.env.add_assumed(&format!("t_{}", mangle(name)), cx, concl)?;
      self.st.thm_of.insert(name.into(), id);
      if spec.as_ref().map_or(true, |s| s.rule_classes.contains(&crate::hints::RuleClass::Rewrite)) {
        self.add_rule(id, name);
      }
      return Ok(vec![]);
    }
    let p = self.waterfall(cx, &mut plan, goal, spec.as_ref().unwrap_or(&Default::default()))?;
    // (its uses are also the theorems whose rules its proof used, oldest first)
    let mut used = HashSet::new();
    used_thms(cx, p, &mut used);
    plan.uses.extend(self.st.global_rules.enabled_rules(&Default::default()).iter().rev().filter(|r| used.contains(&r.thm)).map(|r| Sym::from(r.name.as_str())));
    let id = self.pr.lg.env.add_thm(&format!("t_{}", mangle(name)), cx, p, false)?;
    self.st.thm_of.insert(name.into(), id);
    // (a :linear rule, T5: a fact of the arithmetic, no rewrite)
    if spec.as_ref().is_some_and(|s| s.rule_classes.contains(&crate::hints::RuleClass::Linear)) {
      match crate::rules::linear_rule_of(&self.pr.lg.env, id, name) {
        Ok(r) => self.st.global_rules.add(r),
        Err(why) => {
          let msg = format!("{why}, so the theorem is no :linear rule");
          self.st.reports.push(Sexp::list(vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W003"), Sexp::str(&msg)]));
        }
      }
    }
    if spec.as_ref().map_or(true, |s| s.rule_classes.contains(&crate::hints::RuleClass::Rewrite)) {
      self.add_rule(id, name);
      // (a defthm that is no rule because a variable is bound neither by the
      // left side nor by a hypothesis, R3, says so)
      let free: Vec<String> = crate::rules::unbound_vars(&self.pr.lg.env, id).into_iter().map(|k| plan.prop.params.iter().find(|q| format!("v_{}", mangle(&q.name)) == k).map_or(k, |q| q.name.to_string())).collect();
      if spec.is_some() && !free.is_empty() {
        let msg = format!("neither the rule's left side nor a hypothesis mentions {}, so the theorem is no rule; give an instance with :use, or state it with {} in the left side or a hypothesis", free.join(", "), if free.len() == 1 { "it" } else { "them" });
        let w = vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W003"), Sexp::str(&msg), Sexp::sym(":vars"), Sexp::list(free.iter().map(|v| Sexp::sym(v)).collect())];
        self.st.reports.push(Sexp::list(w));
      }
      if spec.is_some() && crate::rules::constant_concl(&self.pr.lg.env, id) {
        let msg = "the conclusion is about constants only, so its rule would rewrite a constant and the theorem is no rule";
        self.st.reports.push(Sexp::list(vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W003"), Sexp::str(msg)]));
      }
      if let (Some(_), Some(vs)) = (&spec, crate::rules::equated_vars(&self.pr.lg.env, id)) {
        let vs: Vec<String> = vs.iter().map(|k| plan.prop.params.iter().find(|q| format!("v_{}", mangle(&q.name)) == *k).map_or(k.clone(), |q| q.name.to_string())).collect();
        let msg = format!("the conclusion equates the variables {} and {}, so the rule would rewrite a variable and the theorem is no rule; give an instance with :use", vs[0], vs[1]);
        let w = vec![Sexp::sym("warning"), Sexp::sym(name), Sexp::sym(":code"), Sexp::sym("W003"), Sexp::str(&msg), Sexp::sym(":vars"), Sexp::list(vs.iter().map(|v| Sexp::sym(v)).collect())];
        self.st.reports.push(Sexp::list(w));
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
    let recent = &self.pr.st.recent_rules;
    let mut looped: Vec<String> = vec![];
    for n in recent {
      if !looped.contains(n) && recent.iter().filter(|m| *m == n).count() > 2 {
        looped.push(n.clone());
      }
    }
    if !looped.is_empty() {
      // what each rule of the cycle last rewrote, and to what: in the names
      // of the values they take apart (difficulties item 3)
      let ren: HashMap<E, E> = self.pr.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
      let mut trees = vec![];
      for n in &looped {
        if let Some((_, from, to)) = self.pr.st.recent_rewrites.iter().rev().find(|(m, _, _)| m == n) {
          trees.push((n, rp::tree(env, cx, *from, &ren), rp::tree(env, cx, *to, &ren)));
        }
      }
      let terms: Vec<Sexp> = trees.iter().flat_map(|(_, a, b)| [a.clone(), b.clone()]).collect();
      let mut fields = HashMap::new();
      let taken: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
      let sh = rp::shape_names(&names, &terms, None, &mut fields, &taken);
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
      let mut opened: Vec<(u32, usize)> = self.pr.st.open_counts.iter().map(|(&t, &n)| (t, n)).collect();
      opened.sort_by(|a, b| b.1.cmp(&a.1));
      let canon_name = |t: u32| -> Sexp {
        match self.pr.lg.st.defs.iter().find(|(_, d)| d.term == t) {
          Some((n, _)) => Sexp::Sym(n.clone()),
          None => Sexp::sym(&env.terms[t as usize].name.to_lowercase()),
        }
      };
      let top: Vec<Sexp> = opened.iter().filter(|(t, _)| !env.terms[*t as usize].name.starts_with("p_")).take(4).map(|&(t, n)| Sexp::list(vec![canon_name(t), Sexp::num(n as u64)])).collect();
      if !top.is_empty() {
        r.extend([Sexp::sym(":opened"), Sexp::list(top)]);
      }
      r.extend([Sexp::sym(":splits"), Sexp::num(self.pr.st.split_count as u64)]);
    }
    Sexp::list(r)
  }

  /// The stuck report of a goal the closing step could not prove: in Canon
  /// syntax, with the case's destructured variables as patterns, its
  /// hypotheses, the calls that cannot open, a counterexample search and
  /// suggestions (as the JS `stuck` and `report`).
  pub(crate) fn stuck(&mut self, cx: &Ctx, plan: &Plan, goal: E, ind: Option<&(u32, Vec<E>)>, inducting: bool, iv: &crate::report::Induction) -> Sexp {
    use crate::report as rp;
    let env = &self.pr.lg.env;
    let ren: HashMap<E, E> = self.pr.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    // the hypotheses: what the case assumed (the conjuncts of its context's G)
    let mut htrees = vec![];
    if let Some((_, _, c)) = self.pr.st.stuck_at.as_ref().filter(|(id, g, _)| *id == cx.id && *g == goal) {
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
    let near: Vec<(String, Sexp, Sexp)> = self.pr.st.near.iter().filter(|(id, ..)| *id == cx.id).map(|(_, r, at_t, needs, _)| (r.clone(), rp::tree(env, cx, *at_t, &ren), rp::tree(env, cx, *needs, &ren))).collect();
    let head = vec![Sexp::sym("stuck"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":code"), Sexp::sym("E021")];
    // (a hint goes on the case last begun, or on Goal)
    let hgoal = if inducting { rp::hint_goal(&self.pr.st.wf.case) } else { Some("Goal".into()) };
    let empty = HashSet::new();
    let site = hint_site(plan, hgoal, iv, &empty);
    self.case_report(head, cx, plan, (&htrees, &gtree, &near), 4, ind, inducting, &site)
  }

  /// A failed `defthm`'s key checkpoints (ADR 0003 decision 7, plan M4.2), as
  /// ACL2 prints them: the one at the top level (the clause simplification
  /// left before induction) and those under the theorem's own induction.
  ///
  /// `iv` is what the induction on the original goal took apart, if there
  /// was one (`ind`). The checkpoint at Goal of a theorem then inducted on
  /// suggests no split of those variables; left with no suggestion, it
  /// points to the induction's checkpoints with `:see`.
  pub(crate) fn checkpoints(&mut self, cx: &Ctx, plan: &Plan, ind: Option<&(u32, Vec<E>)>, iv: &crate::report::Induction) -> Vec<Sexp> {
    let mut cps: Vec<(crate::waterfall::Checkpoint, bool)> = self.pr.st.wf.top.iter().map(|c| (c.clone(), false)).collect();
    cps.extend(self.pr.st.wf.failed.iter().filter(|c| c.depth == 0).map(|c| (c.clone(), true)));
    let unders: Vec<Sexp> = cps.iter().filter(|(_, u)| *u).map(|(c, _)| Sexp::str(&c.name)).collect();
    let empty = HashSet::new();
    let mut out = vec![];
    for (cp, under) in cps {
      let head = vec![Sexp::sym("checkpoint"), Sexp::Sym(plan.prop.name.clone()), Sexp::sym(":goal-name"), Sexp::str(&cp.name)];
      let split = if !under && ind.is_some() { &iv.split } else { &empty };
      let site = hint_site(plan, crate::report::hint_goal(&cp.name), iv, split);
      let r = self.case_report(head, cx, plan, (&cp.hyps, &cp.goal, &cp.near), NEAR_MISSES, if under { ind } else { None }, under, &site);
      let r = match r.as_list() {
        Some(l) if !under && !unders.is_empty() && l.iter().position(|y| y.is_sym(":suggest")).and_then(|i| l.get(i + 1)).is_some_and(|x| x.as_list().is_some_and(|v| v.is_empty())) => {
          let mut v = l.to_vec();
          v.extend([Sexp::sym(":see"), Sexp::list(unders.clone())]);
          Sexp::list(v)
        }
        _ => r,
      };
      out.push(r);
    }
    out
  }

  /// The body of a stuck report or a checkpoint, after `head`: a case given
  /// by its hypotheses, goal and near-misses as logic trees, in Canon syntax.
  #[allow(clippy::too_many_arguments)]
  fn case_report(&mut self, head: Vec<Sexp>, cx: &Ctx, plan: &Plan, (htrees, gtree, near_trees): (&[Sexp], &Sexp, &[(String, Sexp, Sexp)]), cap: usize, ind: Option<&(u32, Vec<E>)>, inducting: bool, site: &crate::report::HintSite<'_>) -> Sexp {
    use crate::report::{self as rp, Names};
    let prog0: &Program = self.pr.lg.prog;
    let env = &self.pr.lg.env;
    let ren: HashMap<E, E> = self.pr.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    let mut names = Names::new(prog0, &self.pr.lg);
    names.eq_ty = rp::eq_ty_of(&plan.prop.body);
    for (n, v, t) in &plan.vars {
      if let Some(s) = rp::tree(env, cx, *v, &HashMap::new()).as_sym() {
        names.var(s, n.clone(), t.clone());
      }
    }
    names.template_params(&plan.tparams);
    // the fields named as the followed def's patterns name them, by constructor
    let mut fields: HashMap<String, Sexp> = HashMap::new();
    if let Some((f, args)) = ind {
      if let Some((dn, _)) = self.pr.lg.st.defs.iter().find(|(_, d)| d.term == *f) {
        let d = &prog0.defs[dn];
        let nf = self.pr.lg.st.nfun.get(f).copied().unwrap_or(0);
        let pos = rp::scrut_param(prog0, dn).and_then(|sv| d.params.iter().filter(|p| !p.ty.is_template()).position(|p| p.name == sv));
        let cls: Vec<&crate::elab::Pat> = d.body.as_ref().map(|b| match &b.k {
          ExprK::Match { clauses, .. } => clauses.iter().map(|c| &c.pat).filter(|p| matches!(p, crate::elab::Pat::Ctor(_, a, _) if !a.is_empty())).collect(),
          _ => vec![],
        }).unwrap_or_default();
        if let Some(pos) = pos {
          if let Some(&a) = args.get(nf + pos) {
            let base = rp::tree(env, cx, a, &ren);
            // (a pattern name the theorem uses for a variable of its own is
            // not taken: `t` in `(cons h t)` for a theorem about `t`, H14)
            // (each name keyed by its constructor and path: a case of
            // another constructor gets its own fields' names, H18)
            fn go(prog: &Program, p: &crate::elab::Pat, path: Sexp, m: &mut HashMap<String, Sym>, own: &HashSet<Sym>) {
              if let crate::elab::Pat::Ctor(c, ps, _) = p {
                for (k, q) in ps.iter().enumerate() {
                  let fp = rp::field_path(prog, c, k, &path);
                  match q {
                    crate::elab::Pat::Var(n, _) if !own.contains(n) => {
                      m.entry(format!("{c}|{fp}")).or_insert(n.clone());
                    }
                    _ => go(prog, q, fp, m, own),
                  }
                }
              }
            }
            let own: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
            if base.as_sym().is_some() {
              for p in cls {
                go(prog0, p, base.clone(), &mut names.pat_names, &own);
              }
            }
          }
        }
      }
    }
    let mut terms = htrees.to_vec();
    terms.push(gtree.clone());
    let taken: HashSet<Sym> = plan.prop.params.iter().map(|q| q.name.clone()).collect();
    let sh = rp::shape_names(&names, &terms, Some(htrees.len()), &mut fields, &taken);
    names.types.extend(sh.types.clone());
    let mut nats = sh.nats.clone();
    nats.extend(plan.vars.iter().filter(|(_, _, t)| t.is_con("Nat")).map(|(n, _, _)| n.clone()));
    let mut hyps: Vec<Sexp> = vec![];
    for t in htrees {
      if std::env::var_os("CANON_REPORT_DEBUG").is_some() {
        eprintln!("[report] hyp {t} implied {:?}", rp::implied_value(t, &sh.implied));
      }
      if rp::implied_value(t, &sh.implied) == Some(true) {
        continue;
      }
      // (a variable the case takes apart is written as its pattern, as in the goal)
      let d = rp::tidy(&rp::at_patterns(&names.decode(t, &fields), &sh.where_), &nats);
      if !d.is_sym("true") && !hyps.contains(&d) {
        hyps.push(d);
      }
    }
    if std::env::var_os("CANON_REPORT_DEBUG").is_some() {
      eprintln!("[report] goal {gtree}");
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
    // (a suggestion trial wants only where the proof is stuck)
    let mode = self.st.suggest;
    if mode == crate::suggest::Mode::Quiet {
      r.extend([Sexp::sym(":suggest"), Sexp::list(vec![])]);
      return Sexp::list(r);
    }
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
    let full = mode == crate::suggest::Mode::Full;
    let sug = rp::suggest(&mut self.prog, &subj, if free(&gp) { Some(&gp) } else { None }, &hp, &blocked, &np, &where_, inducting, site, full);
    // (the fast steps' lemmas; for the full check, its hints to verify too,
    // and where each lemma came from, which it takes out again)
    r.extend([Sexp::sym(":suggest"), Sexp::list(sug.lemmas)]);
    if full {
      r.extend([Sexp::sym(":unchecked-hints"), Sexp::list(sug.hints)]);
    }
    Sexp::list(r)
  }

  /// A `:use` instance `(name args)` (`waterfall::use_instance` writes it):
  /// an interface law of the theorem's own, or a theorem.
  pub(crate) fn hint(&mut self, cx: &mut Ctx, plan: &mut Plan, x: &Sexp, h: &mut Hints) -> R<()> {
    let Some(l) = x.as_list() else { return Err(err_at(&plan.prop, "E020", format!("bad hint {}", show(x)), x)) };
    let Some(name) = l.first().and_then(Sexp::as_sym) else { return Err(err_at(&plan.prop, "E020", format!("bad hint {}", show(x)), x)) };
    let args = &l[1..];
    // an interface law: O.refl
    if let Some((_, lp, vars)) = plan.laws.iter().find(|(n, _, _)| &**n == name).cloned() {
      if args.len() != vars.len() {
        return Err(err_at(&plan.prop, "E020", format!("(use {}): {name} takes {} arguments", show(x), vars.len()), x));
      }
      let mut es = vec![];
      for a in args {
        es.push(self.canon_term(cx, plan, a)?.0);
      }
      h.law_insts.push((lp, vars, es));
      return Ok(());
    }
    let Some(q) = self.prog.props.get(name).cloned() else { return Err(err_at(&plan.prop, "E020", format!("(use {}): unknown property {name}", show(x)), x)) };
    if args.len() != q.params.len() {
      return Err(err_at(&plan.prop, "E020", format!("(use {}): {name} has {} parameters", show(x), q.params.len()), x));
    }
    let thm = self.ensure(plan, name)?;
    let (es, hps) = self.prop_instance(cx, plan, &q, thm, args)?;
    plan.uses.push(name.into());
    h.insts.push((thm, es, hps, vec![]));
    Ok(())
  }

  /// The theorem of a cited property, proving it first if needed.
  fn ensure(&mut self, plan: &Plan, name: &str) -> R<u32> {
    if !self.prog.props.contains_key(name) {
      return Err(err(&plan.prop, "E020", format!("(use {name}): {name} is not a property")));
    }
    if let Some(&t) = self.st.thm_of.get(name) {
      return Ok(t);
    }
    match self.prove_prop(name)? {
      Status::Proven { .. } => Ok(self.st.thm_of[name]),
      _ => Err(Fail::Blocked(vec![name.into()])),
    }
  }

  /// The substitution of a cited property's theorem at the arguments written
  /// (template arguments as function terms), and proofs of its laws: the
  /// citing theorem's own, or else proved at the impls passed.
  fn prop_instance(&mut self, cx: &mut Ctx, plan: &Plan, q: &Prop, thm: u32, args: &[Sexp]) -> R<(Vec<E>, Vec<P>)> {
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
        sub[vi] = Some(self.canon_term(cx, plan, a)?.0);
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
          if let Some(&t) = self.st.thm_of.get(&*name) {
            if let Some(r) = rule_of(&self.pr.lg.env, t, &name) {
              rules.push(r);
            }
          }
        }
      }
    }
    let saved = (std::mem::take(&mut self.pr.st.rules), std::mem::take(&mut self.pr.st.insts), std::mem::take(&mut self.pr.st.splits), std::mem::take(&mut self.pr.st.law_insts), self.pr.st.budget);
    if std::env::var("CANON_DEBUG").is_ok() {
      eprintln!("[discharge] {} rules: {:?}", rules.len(), rules.iter().map(|r| r.name.clone()).collect::<Vec<_>>());
    }
    self.pr.set_rules(rules);
    self.pr.st.budget = 100_000;
    let tru = cx.app_n(&self.pr.lg.env, "tru", &[])?;
    let c0 = Context::of(&self.pr.lg.env, cx, tru)?;
    let r = self.pr.prove_leaf(cx, &c0, goal);
    (self.pr.st.rules, self.pr.st.insts, self.pr.st.splits, self.pr.st.law_insts, self.pr.st.budget) = saved;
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
    let Some(n) = a.as_sym() else { return Err(err_at(&plan.prop, "E020", format!("{}: a function argument here must be a name (lambdas are not in the Rust prover yet)", show(a)), a)) };
    let ta = if self.prog.impls.contains_key(n) {
      Targ::Impl(n.into())
    } else if plan.tparams.iter().any(|(m, t)| &**m == n && matches!(t, Ty::Iface(..))) {
      Targ::IParam(n.into())
    } else if plan.tparams.iter().any(|(m, _)| &**m == n) {
      Targ::TParam(n.into())
    } else if self.prog.defs.contains_key(n) {
      Targ::Def(n.into())
    } else {
      return Err(err_at(&plan.prop, "E020", format!("{n} is not an impl, a def or a function parameter"), a));
    };
    Ok(self.pr.lg.targ_funs(cx, &ta, pty, &plan.tsc)?)
  }

  /// A Canon term written in the proof, in the property's scope plus the case's bindings.
  pub(crate) fn canon_term(&mut self, cx: &mut Ctx, plan: &Plan, x: &Sexp) -> R<(E, Ty)> {
    let mut vars: Vec<(Sym, Ty)> = plan.tparams.clone();
    vars.extend(plan.vars.iter().map(|(n, _, t)| (n.clone(), t.clone())));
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
      _ => Err(err_at(&plan.prop, "E020", format!("(cases {}): only values of a datatype and Bool terms can be split", show(on)), on)),
    }
  }

  // -------------------------------------------------------------------------
  // induction

  /// The induction an `:induct` hint asks for (a variable, or a call of a
  /// recursive def): variable, def followed, its arguments, measured position.
  pub(crate) fn induction(&mut self, cx: &mut Ctx, plan: &Plan, a: &Sexp) -> R<(E, u32, Vec<E>, usize)> {
    let call: E = match a.as_sym() {
      Some(n) => {
        let Some((_, v, t)) = plan.vars.iter().find(|(m, _, _)| &**m == n).cloned() else {
          return Err(err_at(&plan.prop, "E020", format!(":induct {n}: {n} is not a parameter"), a));
        };
        // induction on a datatype: following its type predicate
        let Some(p) = self.pr.lg.type_hyp(cx, &t, v)? else {
          return Err(err_at(&plan.prop, "E020", format!(":induct {n}: {n} is not of a recursive datatype"), a));
        };
        self.pr.refresh_defs();
        p
      }
      None => {
        let (t, _) = self.canon_term(cx, plan, a)?;
        if let Node::App(f, _) = cx.node(t) {
          if let Some((dn, _)) = self.pr.lg.st.defs.iter().find(|(_, d)| d.term == *f && !d.recursive) {
            return Err(err_at(&plan.prop, "E020", format!(":induct {}: {dn} is not recursive, so it gives no induction; split its cases with :cases instead", show(a)), a));
          }
        }
        if !matches!(cx.node(t), Node::App(f, _) if self.pr.lg.st.measured.contains_key(f) || self.pr.lg.st.lex.contains_key(f) || self.pr.lg.st.explicit.contains_key(f)) {
          return Err(err_at(&plan.prop, "E020", format!(":induct {}: expected a call of a recursive def", show(a)), a));
        }
        t
      }
    };
    let Node::App(f, args) = cx.node(call).clone() else { unreachable!() };
    if self.pr.lg.st.lex.contains_key(&f) || self.pr.lg.st.explicit.contains_key(&f) {
      return Ok((args[0], f, args.to_vec(), 0));
    }
    let Some(&k) = self.pr.lg.st.measured.get(&f) else {
      return Err(err_at(&plan.prop, "E020", format!(":induct {}: no recursion to follow", show(a)), a));
    };
    let v = args[k];
    if !matches!(cx.node(v), Node::Var(_)) {
      return Err(err_at(&plan.prop, "E020", format!(":induct {}: the argument the def recurses on must be a variable", show(a)), a));
    }
    Ok((v, f, args.to_vec(), k))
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
