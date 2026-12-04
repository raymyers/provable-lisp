//! Proof records (`provable check --steps`): how the waterfall proved a theorem,
//! step by step, in Provable Lisp syntax, as ACL2 prints a proof and its summary.
//!
//! While a `defthm` is proved with recording on ([`Rec::on`]), the waterfall
//! appends events ([`Ev`]) at the points where `PROVABLE_WF_DEBUG` logs: the
//! simplification of each goal (with the theorems its proof used), each
//! induction (its scheme and candidates), each case (its hypotheses, the
//! induction hypotheses among them, and its goal), each push and the lossy
//! steps on the pushed clause. Terms are kept as logic trees over the
//! theorem's own variables: a pushed clause's variables are mapped back to
//! the terms they stand for, as a checkpoint's are, and a generalized term's
//! variable gets a name of its own. When the theorem is proved, the events
//! are nested and decoded into a `(proof NAME ..)` s-expression
//! ([`Session::proof_record`]); a failed theorem's events are dropped.
//!
//! With recording off nothing is kept, and the waterfall only tests the flag.

use crate::kernel::{Ctx, E, P};
use crate::proof::{used_thms, Session};
use crate::proofs::Context;
use crate::prover::Prover;
use crate::report::{self as rp, Names};
use crate::syntax::{Sexp, Sym};
use crate::types::Ty;
use std::collections::{BTreeSet, HashMap, HashSet};

/// A clause: its hypotheses and conclusion, as logic trees.
pub type Clause = (Vec<Sexp>, Sexp);

/// One step of a proof, as it happens.
#[derive(Clone, Debug)]
pub enum Ev {
  /// The hints given for a goal, applied there: `(:key value ..)`.
  Hints { goal: String, hints: Vec<Sexp> },
  /// A goal's simplification: the theorems its proof used, or (not proved)
  /// the clause it left.
  Simp { goal: String, used: Vec<u32>, unfolded: Vec<u32>, left: Option<(String, Clause)> },
  /// An induction begins (`*1`, `*1.1` ..): the call its scheme follows, the
  /// calls merged into it, the candidates, the clause it is on; or a mutual
  /// group's defs.
  Induct { label: String, call: Option<Sexp>, merged: Vec<Sexp>, cands: Vec<Sexp>, goal: Option<Sexp>, group: Vec<String>, hint: bool },
  InductEnd { label: String },
  /// A case of an induction: its name, hypotheses, induction hypotheses and goal.
  Case { name: String, hyps: Vec<Sexp>, ihs: Vec<Sexp>, goal: Sexp, hints: Option<Vec<Sexp>> },
  /// The case is proved: what its simplification used, and how many case splits it made.
  CaseEnd { used: Vec<u32>, unfolded: Vec<u32>, splits: usize },
  /// A clause pushed for a proof of its own (`*1.1` from `Subgoal *1/1'`).
  Push { label: String, from: String, clause: Clause },
  PushEnd,
  /// Destructor elimination: `x` is `(cons a d)`.
  Elim { x: Sexp, a: Sexp, d: Sexp },
  /// Two variables equal: `v` replaced by `t`.
  Subst { v: Sexp, t: Sexp },
  /// Fertilization: `x` replaced by `y` in the conclusion, by the hypothesis `h`, then dropped.
  Fert { x: Sexp, y: Sexp, h: Sexp },
  /// Fertilization that only drops the hypothesis (simplification used it).
  FertDrop { h: Sexp },
  /// Generalization: the term `t` becomes the variable `v` (a key of [`Rec::gens`]).
  Gen { t: Sexp, v: Sexp },
  /// Irrelevance elimination: the hypotheses dropped.
  Irr { drop: Vec<Sexp> },
}

/// The recorder, in the waterfall's state (`Pool::rec`).
#[derive(Clone, Default)]
pub struct Rec {
  pub on: bool,
  pub evs: Vec<Ev>,
  /// The variables of each pushed clause in progress, innermost last: each
  /// to the term (over the theorem's variables) it stands for.
  maps: Vec<HashMap<String, Sexp>>,
  /// The generalized variables: key, the term generalized, its type.
  pub gens: Vec<(String, Sexp, Ty)>,
  /// The next induction's event, set by the driver that chose its scheme.
  pub pending: Option<Ev>,
  /// The hints of the case about to be recorded.
  pub case_hints: Option<Vec<Sexp>>,
  /// For each case in progress: the split count when it began, the splits
  /// made inside pushes so far (not the case's own), and where its
  /// non-recursive defs opened begin in `unfolded`.
  pub cases: Vec<(usize, usize, usize)>,
  pub pushed_splits: usize,
  /// The non-recursive defs opened (by the kernel's unfolding, which leaves
  /// no theorem in the proof), since the goal being simplified began.
  pub unfolded: Vec<u32>,
}

fn subst(x: &Sexp, m: &HashMap<String, Sexp>) -> Sexp {
  match x {
    Sexp::Sym(s) => m.get(&**s).cloned().unwrap_or_else(|| x.clone()),
    Sexp::List(l) => Sexp::list(l.iter().map(|y| subst(y, m)).collect()),
    _ => x.clone(),
  }
}

impl Ev {
  /// A lossy step's event (`lossy.rs`, over a pushed clause's variables) over the theorem's.
  pub fn mapped(self, rec: &Rec) -> Ev {
    let m = |x: Sexp| rec.map(x);
    match self {
      Ev::Subst { v, t } => Ev::Subst { v: m(v), t: m(t) },
      Ev::Fert { x, y, h } => Ev::Fert { x: m(x), y: m(y), h: m(h) },
      Ev::FertDrop { h } => Ev::FertDrop { h: m(h) },
      Ev::Gen { t, v } => Ev::Gen { t: m(t), v: m(v) },
      Ev::Irr { drop } => Ev::Irr { drop: drop.into_iter().map(m).collect() },
      e => e,
    }
  }
}

impl Rec {
  /// A fresh recorder, on or off.
  pub fn new(on: bool) -> Rec { Rec { on, ..Default::default() } }

  /// The non-recursive defs opened since position `from` of `unfolded`, once each.
  pub fn unfolded_since(&self, from: usize) -> Vec<u32> {
    let mut v: Vec<u32> = self.unfolded[from.min(self.unfolded.len())..].to_vec();
    v.sort();
    v.dedup();
    v
  }

  /// A tree of the current clause's context, over the theorem's variables.
  pub fn map(&self, x: Sexp) -> Sexp {
    match self.maps.last() {
      Some(m) => subst(&x, m),
      None => x,
    }
  }

  /// A pushed clause begins: its variables (`s0` ..) to the terms they stand for.
  pub fn enter(&mut self, m: HashMap<String, Sexp>) { self.maps.push(m); }
  pub fn leave(&mut self) { self.maps.pop(); }

  /// A generalized term becomes a variable of the current clause, named `kname` there.
  pub fn generalize(&mut self, kname: &str, t: Sexp, ty: Ty) -> Sexp {
    let key = format!("g!{}", self.gens.len() + 1);
    self.gens.push((key.clone(), t, ty));
    let k = Sexp::sym(&key);
    if self.maps.is_empty() {
      self.maps.push(HashMap::new());
    }
    self.maps.last_mut().unwrap().insert(kname.into(), k.clone());
    k
  }
}

impl<'a, 'p> Prover<'a, 'p> {
  /// Whether proof steps are being recorded.
  pub(crate) fn rec_on(&self) -> bool { self.st.wf.rec.on }

  /// `e` of `cx` as a tree over the theorem's variables.
  pub(crate) fn rec_tree(&self, cx: &Ctx, e: E) -> Sexp {
    let ren: HashMap<E, E> = self.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    self.st.wf.rec.map(rp::tree(&self.lg.env, cx, e, &ren))
  }

  /// The call `(f args)` as a tree.
  pub(crate) fn rec_call(&self, cx: &Ctx, f: u32, args: &[E]) -> Sexp {
    let mut v = vec![Sexp::sym(&self.lg.env.terms[f as usize].name)];
    v.extend(args.iter().map(|&a| self.rec_tree(cx, a)));
    Sexp::list(v)
  }

  /// The theorems a proof uses (the steps of pushed clauses, theorems of their own, not counted).
  pub(crate) fn rec_used(&self, cx: &Ctx, p: P) -> Vec<u32> {
    let mut u = HashSet::new();
    used_thms(cx, p, &mut u);
    let mut v: Vec<u32> = u.into_iter().collect();
    v.sort();
    v
  }

  /// The clause `g` under `c` as trees (as a checkpoint takes it).
  pub(crate) fn rec_clause(&self, cx: &Ctx, c: &Context, g: E) -> Clause {
    let cp = self.checkpoint(cx, c, g, String::new());
    let rec = &self.st.wf.rec;
    (cp.hyps.into_iter().map(|h| rec.map(h)).collect(), rec.map(cp.goal))
  }

  /// The next induction's scheme: `cand`, chosen among `cands`, on `goal`.
  pub(crate) fn rec_induct(&mut self, cx: &Ctx, goal: E, cand: &crate::induct::Cand, cands: &[crate::induct::Cand], hint: bool) {
    if !self.rec_on() {
      return;
    }
    let call = self.rec_call(cx, cand.f, &cand.args);
    let merged = cand.merged.iter().map(|(g, a)| self.rec_call(cx, *g, a)).collect();
    let cands = cands.iter().map(|c| self.rec_call(cx, c.f, &c.args)).collect();
    let goal = self.rec_tree(cx, goal);
    self.st.wf.rec.pending = Some(Ev::Induct { label: String::new(), call: Some(call), merged, cands, goal: Some(goal), group: vec![], hint });
  }

  /// A case of a named induction: its clause `px` under `c`, with the induction hypotheses `ihs` (facts of `c`).
  pub(crate) fn rec_case(&mut self, cx: &Ctx, c: &Context, px: E, ihs: &[E]) {
    let (hyps, goal) = self.rec_clause(cx, c, px);
    let ren: HashMap<E, E> = self.st.renames.iter().filter(|(id, _, _)| *id == cx.id).map(|&(_, a, b)| (a, b)).collect();
    let ih: Vec<Sexp> = ihs.iter().filter_map(|&h| rp::hyp_tree(&self.lg.env, cx, h, &ren)).map(|t| self.st.wf.rec.map(t)).collect();
    let hyps = hyps.into_iter().filter(|h| !ih.contains(h)).collect();
    let rec = &mut self.st.wf.rec;
    let hints = rec.case_hints.take();
    rec.cases.push((self.st.split_count, rec.pushed_splits, rec.unfolded.len()));
    rec.evs.push(Ev::Case { name: self.st.wf.case.clone(), hyps, ihs: ih, goal, hints });
  }

  /// The case begun last is proved by `p`.
  pub(crate) fn rec_case_end(&mut self, cx: &Ctx, p: P) {
    let used = self.rec_used(cx, p);
    let rec = &mut self.st.wf.rec;
    let (s0, x0, u0) = rec.cases.pop().unwrap_or((self.st.split_count, rec.pushed_splits, rec.unfolded.len()));
    let splits = (self.st.split_count - s0).saturating_sub(rec.pushed_splits - x0);
    let unfolded = rec.unfolded_since(u0);
    rec.evs.push(Ev::CaseEnd { used, unfolded, splits });
  }
}

/// A node of the nested record: an event, the events inside it, and how it ended.
struct Node1 {
  ev: Option<Ev>,
  kids: Vec<Node1>,
  end: Option<Ev>,
}

fn nest(evs: Vec<Ev>) -> Node1 {
  let mut stack = vec![Node1 { ev: None, kids: vec![], end: None }];
  for ev in evs {
    let opens = matches!(ev, Ev::Induct { .. } | Ev::Case { .. } | Ev::Push { .. });
    let closes = matches!(ev, Ev::InductEnd { .. } | Ev::CaseEnd { .. } | Ev::PushEnd);
    if opens {
      stack.push(Node1 { ev: Some(ev), kids: vec![], end: None });
    } else if closes && stack.len() > 1 {
      let mut n = stack.pop().unwrap();
      n.end = Some(ev);
      stack.last_mut().unwrap().kids.push(n);
    } else {
      stack.last_mut().unwrap().kids.push(Node1 { ev: Some(ev), kids: vec![], end: None });
    }
  }
  while stack.len() > 1 {
    let n = stack.pop().unwrap();
    stack.last_mut().unwrap().kids.push(n);
  }
  stack.pop().unwrap()
}

fn sym(s: &str) -> Sexp { Sexp::sym(s) }
fn list(v: Vec<Sexp>) -> Sexp { Sexp::list(v) }

/// A type fact of the logic, `(p_List__ x)`.
fn is_type_lit(t: &Sexp) -> bool { t.head().is_some_and(|h| h.starts_with("p_")) && t.as_list().is_some_and(|l| l.len() == 2) }

/// A term without its type hypotheses: `(IMPLIES (p_T x) b)` is `b`.
fn strip_types(t: &Sexp) -> Sexp {
  match t.as_list() {
    Some([h, a, b]) if h.is_sym("IMPLIES") && is_type_lit(a) => strip_types(b),
    _ => t.clone(),
  }
}

/// `(implies (and hs ..) g)`, or `g`.
fn implies(mut hs: Vec<Sexp>, g: Sexp) -> Sexp {
  match hs.len() {
    0 => g,
    1 => list(vec![sym("implies"), hs.pop().unwrap(), g]),
    _ => list(vec![sym("implies"), list(std::iter::once(sym("and")).chain(hs).collect()), g]),
  }
}

/// A short variable name for a generalized call: `(rev t)` is `rv`.
fn gen_base(decoded: &Sexp) -> String {
  let Some(h) = decoded.head() else { return "x".into() };
  let letters: Vec<char> = h.chars().filter(|c| c.is_ascii_alphabetic()).map(|c| c.to_ascii_lowercase()).collect();
  let Some(&first) = letters.first() else { return "x".into() };
  let mut s = first.to_string();
  if let Some(&c) = letters[1..].iter().find(|c| !"aeiou".contains(**c) && **c != first) {
    s.push(c);
  } else if let Some(&c) = letters.get(1) {
    s.push(c);
  }
  s
}

/// The decoder: names for the logic's terms, shared by the whole record so
/// that a field keeps its name from step to step.
struct Dec<'a> {
  prog: &'a crate::elab::Program,
  names: Names<'a>,
  fields: HashMap<String, Sexp>,
  taken: HashSet<Sym>,
  nats: HashSet<Sym>,
  /// Theorem ids to the names of the theorems they prove (rules, `:use`).
  thms: HashMap<u32, Sym>,
  thm_names: Vec<String>,
  term_names: Vec<String>,
  /// What the whole proof used: definitions opened, rules, type facts, and the defs inducted on.
  defs: BTreeSet<Sym>,
  rules: Vec<Sym>,
  types: BTreeSet<Sym>,
  inducted: Vec<Sym>,
  linear: bool,
  /// Function arguments of a def term (`nfun`), by term name.
  nfun: HashMap<String, usize>,
}

impl Dec<'_> {
  fn used(&self, x: &Sexp) -> bool { x.as_sym().is_some_and(|s| self.taken.contains(s) || self.fields.values().any(|v| v.as_sym() == Some(s))) }

  fn fresh(&self, base: &str) -> Sym {
    let mut n = base.to_string();
    let mut i = 1;
    while self.used(&sym(&n)) {
      i += 1;
      n = format!("{base}{i}");
    }
    n.into()
  }

  /// A term, decoded: type facts as `(: x T)`, the case's variables as their patterns.
  fn term(&self, t: &Sexp, where_: &[(Sym, Sexp)]) -> Sexp {
    if is_type_lit(t) {
      let l = t.as_list().unwrap();
      let x = self.term(&l[1], where_);
      let ty = self.names.var_ty(&l[1]).cloned();
      let ty = match ty {
        Some(ty) => rp::ty_sexp(self.prog, &ty, &mut HashMap::new(), &mut BTreeSet::new()),
        None => sym(l[0].as_sym().unwrap().trim_start_matches("p_").trim_end_matches('_')),
      };
      return list(vec![sym(":"), x, ty]);
    }
    rp::tidy(&rp::at_patterns(&self.names.decode(&strip_types(t), &self.fields), where_), &self.nats)
  }

  /// Name the parts of the terms' destructured values (`report::shape_names`).
  fn shapes(&mut self, terms: &[Sexp]) -> rp::Shapes {
    let ts: Vec<Sexp> = terms.iter().map(strip_types).collect();
    let sh = rp::shape_names(&self.names, &ts, None, &mut self.fields, &self.taken);
    self.names.types.extend(sh.types.clone());
    self.nats.extend(sh.nats.clone());
    sh
  }

  fn hyps(&self, hs: &[Sexp], implied: &HashSet<String>, where_: &[(Sym, Sexp)]) -> Vec<Sexp> {
    let mut out = vec![];
    for h in hs {
      if is_type_lit(h) || rp::implied_value(h, implied) == Some(true) {
        continue;
      }
      let d = self.term(h, where_);
      if !d.is_sym("true") && !out.contains(&d) {
        out.push(d);
      }
    }
    out
  }

  /// What a proof step used: `:opened`, `:rules`, `:type-facts`, `:linear`.
  fn simp(&mut self, used: &[u32], unfolded: &[u32], splits: usize) -> Sexp {
    let mut opened: Vec<Sym> = vec![];
    for &t in unfolded {
      if let Some(d) = self.term_names.get(t as usize).and_then(|n| self.names.def_of(n)) {
        if !opened.contains(d) {
          opened.push(d.clone());
        }
      }
    }
    let mut rules: Vec<Sym> = vec![];
    let mut types: Vec<Sym> = vec![];
    let mut linear = false;
    for &id in used {
      let n = &self.thm_names[id as usize];
      if let Some(r) = self.thms.get(&id) {
        if !rules.contains(r) {
          rules.push(r.clone());
        }
      } else if let Some(d) = n.strip_suffix("_def").and_then(|t| self.names.def_of(t)) {
        if !opened.contains(d) {
          opened.push(d.clone());
        }
      } else if let Some(d) = n.find("_tyw").and_then(|k| self.names.def_of(&n[..k])) {
        if !types.contains(d) {
          types.push(d.clone());
        }
      } else if n.starts_with("lin_") {
        linear = true;
      }
    }
    let order = |v: &mut Vec<Sym>, prog: &crate::elab::Program| v.sort_by_key(|d| prog.def_order.iter().position(|x| x == d));
    order(&mut opened, self.prog);
    order(&mut types, self.prog);
    let mut out = vec![sym("simplify")];
    for (k, v) in [(":opened", &opened), (":rules", &rules), (":type-facts", &types)] {
      if !v.is_empty() {
        out.extend([sym(k), list(v.iter().map(|s| Sexp::Sym(s.clone())).collect())]);
      }
    }
    if linear {
      out.extend([sym(":linear"), sym("t")]);
      self.linear = true;
    }
    if splits > 0 {
      out.extend([sym(":splits"), Sexp::num(splits as u64)]);
    }
    self.defs.extend(opened);
    self.types.extend(types);
    for r in rules {
      if !self.rules.contains(&r) {
        self.rules.push(r);
      }
    }
    list(out)
  }

  /// Name the parts of the value an induction on `call` takes apart by the
  /// followed def's pattern (`(cons h t)` for `rev`), as a checkpoint does.
  fn seed(&mut self, call: &Sexp) {
    let Some(l) = call.as_list() else { return };
    let Some(head) = l[0].as_sym() else { return };
    let Some(dn) = self.names.def_of(head).cloned() else { return };
    let prog = self.prog;
    let Some(d) = prog.defs.get(&dn) else { return };
    let nf = self.nfun.get(head).copied().unwrap_or(0);
    let Some(pos) = rp::scrut_param(prog, &dn).and_then(|sv| d.params.iter().filter(|p| !p.ty.is_template()).position(|p| p.name == sv)) else { return };
    let cl = d.body.as_ref().and_then(|b| match &b.k {
      crate::elab::ExprK::Match { clauses, .. } => clauses.iter().find(|c| matches!(&c.pat, crate::elab::Pat::Ctor(_, a, _) if !a.is_empty())),
      _ => None,
    });
    let (Some(cl), Some(base)) = (cl, l.get(1 + nf + pos)) else { return };
    if base.as_sym().is_none() {
      return;
    }
    fn go(dec: &mut Dec<'_>, p: &crate::elab::Pat, path: Sexp) {
      match p {
        crate::elab::Pat::Var(n, _) if &**n != "_" => {
          let k = path.to_string();
          if !dec.fields.contains_key(&k) {
            let n = dec.fresh(n);
            dec.fields.insert(k, Sexp::Sym(n));
          }
        }
        crate::elab::Pat::Ctor(c, ps, _) => {
          for (k, q) in ps.iter().enumerate() {
            let fp = rp::field_path(dec.prog, c, k, &path);
            go(dec, q, fp);
          }
        }
        _ => {}
      }
    }
    go(self, &cl.pat, base.clone());
  }

  /// The steps of node `n` (and those inside it), in an induction on the
  /// variables `ind`, in a case whose variables are the patterns `wh`.
  fn node(&mut self, n: &Node1, ind: &[Sym], wh: &[(Sym, Sexp)]) -> Vec<Sexp> {
    let Some(ev) = &n.ev else { return n.kids.iter().flat_map(|k| self.node(k, ind, wh)).collect() };
    let mut out = vec![];
    match ev {
      Ev::Hints { goal, hints } => {
        let mut v = vec![sym("hints"), Sexp::str(goal)];
        v.extend(hints.iter().cloned());
        out.push(list(v));
      }
      Ev::Simp { goal, used, unfolded, left } => match left {
        None => {
          let mut s = self.simp(used, unfolded, 0).as_list().unwrap().to_vec();
          s.insert(1, Sexp::str(goal));
          out.push(list(s));
          out.push(list(vec![sym("qed"), Sexp::str(goal)]));
        }
        Some((to, _)) if to == goal => out.push(list(vec![sym("simplify"), Sexp::str(goal), sym(":no-change")])),
        Some((to, (hs, g))) => {
          let mut terms = hs.clone();
          terms.push(g.clone());
          let sh = self.shapes(&terms);
          let mut v = vec![sym("simplify"), Sexp::str(goal), sym(":to"), Sexp::str(to)];
          // (the values the clause takes apart, as a checkpoint's :where)
          let wh = sh.where_.clone();
          if !wh.is_empty() {
            v.extend([sym(":where"), list(wh.iter().map(|(x, p)| list(vec![Sexp::Sym(x.clone()), p.clone()])).collect())]);
          }
          let hd = self.hyps(hs, &sh.implied, &wh);
          let gd = self.term(g, &wh);
          v.push(implies(hd, gd));
          out.push(list(v));
        }
      },
      Ev::Induct { label, call, merged, cands, goal, group, hint } => {
        let mut v = vec![sym("induct"), Sexp::str(label)];
        let mut vars: Vec<Sym> = vec![];
        if let Some(c) = call {
          self.seed(c);
          if let Some(d) = c.head().and_then(|h| self.names.def_of(h)) {
            if !self.inducted.contains(d) {
              self.inducted.push(d.clone());
            }
          }
          for a in &c.as_list().unwrap()[1..] {
            if let Some(s) = self.term(a, &[]).as_sym() {
              vars.push(s.into());
            }
          }
          v.extend([sym(":on"), self.term(c, &[])]);
          if *hint {
            v.extend([sym(":hint"), sym("t")]);
          }
          let ms: Vec<Sexp> = merged.iter().filter(|m| !is_type_lit(m)).map(|m| self.term(m, &[])).collect();
          if !ms.is_empty() {
            v.extend([sym(":merged"), list(ms)]);
          }
          let mut cs: Vec<Sexp> = vec![];
          for c in cands.iter().map(|c| self.term(c, &[])) {
            if !cs.contains(&c) {
              cs.push(c);
            }
          }
          if cs.len() > 1 {
            v.extend([sym(":candidates"), list(cs)]);
          }
        }
        if !group.is_empty() {
          let gs: Vec<Sexp> = group.iter().map(|t| match self.names.def_of(t) {
            Some(d) => Sexp::Sym(d.clone()),
            None => sym(t),
          }).collect();
          v.extend([sym(":mutual"), list(gs)]);
        }
        if let Some(g) = goal {
          let (mut hs, mut c) = (vec![], strip_types(g));
          while let Some([h, a, b]) = c.as_list().map(|l| l.to_vec()).as_deref() {
            if !h.is_sym("IMPLIES") {
              break;
            }
            hs.push(a.clone());
            c = strip_types(b);
          }
          let mut terms = hs.clone();
          terms.push(c.clone());
          let sh = self.shapes(&terms);
          let hd = self.hyps(&hs, &sh.implied, &[]);
          let gd = self.term(&c, &[]);
          v.extend([sym(":goal"), implies(hd, gd)]);
        }
        for k in &n.kids {
          v.extend(self.node(k, &vars, wh));
        }
        if n.end.is_some() {
          v.push(list(vec![sym("qed"), Sexp::str(label)]));
        }
        out.push(list(v));
      }
      Ev::Case { name, hyps, ihs, goal, hints } => {
        let mut terms = hyps.clone();
        terms.extend(ihs.iter().cloned());
        terms.push(goal.clone());
        let sh = self.shapes(&terms);
        // (not a variable the case says is no constructor of fields: `(NOT (CONSP t))`)
        fn negated_consp(x: &Sexp, under: bool, out: &mut Vec<Sexp>) {
          match x.as_list() {
            Some([h, a]) if h.is_sym("CONSP") && under => out.push(a.clone()),
            Some([h, a]) if h.is_sym("NOT") => negated_consp(a, !under, out),
            Some(l) => l.iter().skip(1).for_each(|y| negated_consp(y, under, out)),
            None => {}
          }
        }
        let mut not_cons = vec![];
        for h in hyps {
          negated_consp(h, false, &mut not_cons);
        }
        let not_cons: Vec<Sexp> = not_cons.iter().map(|x| self.term(x, &[])).collect();
        let mut where_: Vec<(Sym, Sexp)> = sh.where_.iter().filter(|(v, _)| (ind.is_empty() || ind.contains(v)) && !not_cons.contains(&Sexp::Sym(v.clone()))).cloned().collect();
        // (a base case: a variable of the induction equal to a constant constructor, `(= xs nil)`)
        let mut hd = vec![];
        for h in self.hyps(hyps, &sh.implied, &[]) {
          match h.as_list() {
            Some([e, a, c]) if e.is_sym("=") && a.as_sym().is_some_and(|x| ind.is_empty() || ind.iter().any(|v| &**v == x)) && c.as_sym().is_some_and(|k| self.prog.ctors.get(k).is_some_and(|ct| ct.fields.is_empty())) && !where_.iter().any(|(x, _)| Some(&**x) == a.as_sym()) => {
              where_.push((a.as_sym().unwrap().into(), c.clone()));
            }
            _ => hd.push(h),
          }
        }
        let ihd: Vec<Sexp> = self.hyps(ihs, &sh.implied, &[]).iter().map(|h| rp::at_patterns(h, &where_)).collect();
        let hd: Vec<Sexp> = hd.iter().map(|h| rp::at_patterns(h, &where_)).filter(|h| !ihd.contains(h)).collect();
        let mut v = vec![sym("case"), Sexp::str(name)];
        if !where_.is_empty() {
          v.extend([sym(":where"), list(where_.iter().map(|(x, p)| list(vec![Sexp::Sym(x.clone()), p.clone()])).collect())]);
        }
        if !hd.is_empty() {
          v.extend([sym(":hyps"), list(hd)]);
        }
        if !ihd.is_empty() {
          v.extend([sym(":ih"), list(ihd)]);
        }
        v.extend([sym(":goal"), self.term(goal, &where_)]);
        if let Some(h) = hints {
          let mut x = vec![sym("hints"), Sexp::str(name)];
          x.extend(h.iter().cloned());
          v.push(list(x));
        }
        if let Some(Ev::CaseEnd { used, unfolded, splits }) = &n.end {
          v.push(self.simp(used, unfolded, *splits));
        }
        for k in &n.kids {
          v.extend(self.node(k, ind, &where_));
        }
        if n.end.is_some() {
          v.push(list(vec![sym("qed"), Sexp::str(name)]));
        }
        out.push(list(v));
      }
      Ev::Push { label, from, clause: (hs, g) } => {
        let mut terms = hs.clone();
        terms.push(g.clone());
        let sh = self.shapes(&terms);
        let mut v = vec![sym("push"), Sexp::str(label), sym(":from"), Sexp::str(from)];
        let hd = self.hyps(hs, &sh.implied, wh);
        if !hd.is_empty() {
          v.extend([sym(":hyps"), list(hd)]);
        }
        v.extend([sym(":goal"), self.term(g, wh)]);
        let mut inducted = false;
        for k in &n.kids {
          inducted |= matches!(k.ev, Some(Ev::Induct { .. }));
          v.extend(self.node(k, ind, &[]));
        }
        if n.end.is_some() && !inducted {
          v.push(list(vec![sym("qed"), Sexp::str(label)]));
        }
        out.push(list(v));
      }
      Ev::Elim { x, a, d } => {
        let cons = list(vec![sym("CONS"), a.clone(), d.clone()]);
        self.shapes(&[x.clone(), cons.clone()]);
        // (decoded as one equation, so that the cons is a value of x's type: `(succ n)` for a MyNat)
        let eq = self.term(&list(vec![sym("EQUAL"), x.clone(), cons]), &[]);
        out.push(list(vec![sym("eliminate-destructors"), eq]));
      }
      Ev::Subst { v, t } => out.push(list(vec![sym("substitute"), self.term(v, &[]), sym(":by"), self.term(t, &[])])),
      Ev::Fert { x, y, h } => out.push(list(vec![sym("fertilize"), sym(":use"), self.term(h, &[]), sym(":replace"), self.term(x, &[]), sym(":by"), self.term(y, &[])])),
      Ev::FertDrop { h } => out.push(list(vec![sym("fertilize"), sym(":drop"), self.term(h, &[])])),
      Ev::Gen { t, v } => {
        let ty = self.names.var_ty(v).cloned();
        let mut x = vec![sym("generalize"), self.term(t, &[]), sym(":to"), self.term(v, &[])];
        if let Some(ty) = ty {
          x.extend([sym(":type"), rp::ty_sexp(self.prog, &ty, &mut HashMap::new(), &mut BTreeSet::new())]);
        }
        out.push(list(x));
      }
      Ev::Irr { drop } => out.push(list(vec![sym("eliminate-irrelevance"), sym(":drop"), list(drop.iter().map(|h| self.term(h, &[])).collect())])),
      Ev::InductEnd { .. } | Ev::CaseEnd { .. } | Ev::PushEnd => {}
    }
    out
  }
}

impl<'a, 'p> Session<'a, 'p> {
  /// The proof record of the theorem (or mutual group `mutual`) just proved:
  /// the events recorded, nested and in Provable Lisp syntax. `vars` are the
  /// theorem's variables, `goals` its statements as written, `used` what its
  /// own proof used, `steps` the simplifier steps it took.
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn proof_record(&mut self, rec: Rec, cx: &Ctx, name: &Sym, vars: &[(Sym, E, Ty)], tparams: &[(Sym, Ty)], goals: &[Sexp], mutual: &[Sym], used: &HashSet<u32>) -> Sexp {
    let prog0: &crate::elab::Program = self.pr.lg.prog;
    let env = &self.pr.lg.env;
    let mut names = Names::new(prog0, &self.pr.lg);
    names.eq_ty = prog0.props.get(name).and_then(|p| rp::eq_ty_of(&p.body));
    let mut taken: HashSet<Sym> = HashSet::new();
    for (n, v, t) in vars {
      if let Some(s) = rp::tree(env, cx, *v, &HashMap::new()).as_sym() {
        names.var(s, n.clone(), t.clone());
      }
      taken.insert(n.clone());
    }
    names.template_params(tparams);
    let thms: HashMap<u32, Sym> = self.st.thm_of.iter().map(|(n, &id)| (id, n.clone())).collect();
    let nfun = self.pr.lg.st.nfun.iter().map(|(&t, &k)| (env.terms[t as usize].name.clone(), k)).collect();
    let thm_names = env.thms.iter().map(|t| t.name.clone()).collect();
    let term_names = env.terms.iter().map(|t| t.name.clone()).collect();
    let mut dec = Dec { prog: prog0, names, fields: HashMap::new(), taken, nats: HashSet::new(), thms, thm_names, term_names, defs: BTreeSet::new(), rules: vec![], types: BTreeSet::new(), inducted: vec![], linear: false, nfun };
    dec.nats.extend(vars.iter().filter(|(_, _, t)| t.is_con("Nat")).map(|(n, _, _)| n.clone()));
    // the generalized variables, named after the call they replace
    for (key, t, ty) in &rec.gens {
      let base = gen_base(&dec.names.decode(t, &dec.fields));
      let n = dec.fresh(&base);
      dec.names.var(key, n.clone(), ty.clone());
      dec.taken.insert(n.clone());
      if ty.is_con("Nat") {
        dec.nats.insert(n);
      }
    }
    let tree = nest(rec.evs);
    let mut out = vec![sym("proof"), Sexp::Sym(name.clone())];
    if mutual.len() > 1 {
      out.extend([sym(":mutual"), list(mutual.iter().map(|m| Sexp::Sym(m.clone())).collect())]);
    }
    for g in goals {
      out.push(list(vec![sym("goal"), Sexp::str("Goal"), g.clone()]));
    }
    out.extend(dec.node(&tree, &[], &[]));
    out.push(list(vec![sym("qed")]));
    // the summary: what the whole proof used, as ACL2's
    let mut all: Vec<u32> = used.iter().copied().collect();
    all.sort();
    dec.simp(&all, &[], 0);
    let me: Vec<Sym> = std::iter::once(name.clone()).chain(mutual.iter().cloned()).collect();
    let rules: Vec<Sexp> = dec.rules.iter().filter(|r| !me.contains(r)).map(|r| Sexp::Sym(r.clone())).collect();
    let mut sm = vec![sym("summary")];
    sm.extend([sym(":rules"), list(rules)]);
    let mut defs: Vec<Sym> = dec.defs.iter().cloned().collect();
    defs.sort_by_key(|d| prog0.def_order.iter().position(|x| x == d));
    sm.extend([sym(":definitions"), list(defs.iter().map(|d| Sexp::Sym(d.clone())).collect())]);
    if !dec.inducted.is_empty() {
      sm.extend([sym(":induction"), list(dec.inducted.iter().map(|d| Sexp::Sym(d.clone())).collect())]);
    }
    if !dec.types.is_empty() {
      let mut ts: Vec<Sym> = dec.types.iter().cloned().collect();
      ts.sort_by_key(|d| prog0.def_order.iter().position(|x| x == d));
      sm.extend([sym(":type-facts"), list(ts.iter().map(|d| Sexp::Sym(d.clone())).collect())]);
    }
    if dec.linear {
      sm.extend([sym(":linear"), sym("t")]);
    }
    sm.extend([sym(":steps"), Sexp::num(self.pr.st.wf.steps as u64)]);
    out.push(list(sm));
    Sexp::list(out)
  }
}
