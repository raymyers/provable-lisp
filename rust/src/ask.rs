//! `canon ask`: queries.

use crate::elab::{Def, Expr, FileId, ItemKind, Program, Prop};
use crate::logic::Logic;
use crate::proof::Session;
use crate::syntax::Sym;
use std::collections::{HashMap, HashSet};
use crate::eval::{value_sexp, Interp};
use crate::syntax::{CanonError, Result, Sexp};
use crate::testing::{Options, Tester};
use num_bigint::BigInt;
use std::rc::Rc;

/// The answers to a query: s-expressions, or (`Err` side of each) raw text lines.
pub enum Answer {
  Sexp(Sexp),
  Text(String),
}

pub fn ask(prog: &mut Program, _file: FileId, q: &Sexp) -> Result<Vec<Answer>> {
  let Some(l) = q.as_list().filter(|l| l.first().and_then(Sexp::as_sym).is_some()) else {
    return Err(CanonError::new("query", "E001", format!("unknown query {q}")));
  };
  let kind = l[0].as_sym().unwrap();
  let arg = l.get(1).cloned().unwrap_or(Sexp::sym("?"));
  match kind {
    "eval" => {
      let e = prog.term(&arg, &[], "query")?;
      let prog: &Program = prog;
      let v = Interp::new(prog).ev(&e, &Rc::new(vec![]), &Rc::new(vec![]))?;
      Ok(vec![Answer::Sexp(value_sexp(&v))])
    }
    "test" => {
      let (params, body, name) = match arg.as_sym().filter(|s| prog.props.contains_key(*s)) {
        Some(n) => {
          let p = prog.props[n].clone();
          (p.params, p.body, Some(p.name))
        }
        None => {
          let (params, body) = prog.term_free(&arg, "query")?;
          (params, body, None)
        }
      };
      let prog: &Program = prog;
      let r = Tester::new(prog).test(&params, &body, Options::default())?;
      let mut v = vec![Sexp::sym(if r.ok { "pass" } else { "fail" })];
      if let Some(n) = name {
        v.push(Sexp::Sym(n));
      }
      if r.ok {
        v.push(Sexp::sym(":tested"));
        v.push(Sexp::Num(BigInt::from(r.tested)));
      } else {
        v.push(Sexp::sym(":counterexample"));
        v.push(Sexp::list(r.counterexample.iter().map(|(n, x)| Sexp::list(vec![Sexp::Sym(n.clone()), x.clone()])).collect()));
      }
      Ok(vec![Answer::Sexp(Sexp::list(v))])
    }
    "simp" => {
      let (params, body) = prog.term_free(&arg, "query")?;
      let body = Expr { ty: prog.metas.zonk(&body.ty, false), ..body };
      let prog: &Program = prog;
      let mut lg = Logic::new(prog).map_err(|e| CanonError::new("query", "E021", e.0))?;
      let mut sess = Session::new(&mut lg);
      // (the file's theorems, tested and proved first in file order, silently,
      // as `check --only` does: their rules are the query's)
      for it in prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop) && prog.thms.contains_key(&it.name)) {
        let p = &prog.props[&it.name];
        if matches!(Tester::new(prog).test(&p.params, &p.body, Options::default()), Ok(t) if t.ok) {
          let _ = sess.prove_prop(&it.name);
        }
        let _ = sess.take_reports();
      }
      Ok(vec![Answer::Sexp(sess.simp_query(&params, &body)?)])
    }
    "plan" => {
      let Some(p) = arg.as_sym().and_then(|n| prog.props.get(n)) else {
        return Err(CanonError::new("query", "E002", format!("unknown property {arg}")));
      };
      Ok(vec![Answer::Sexp(plan(prog, p))])
    }
    "rules" => {
      let Some(f) = arg.as_sym().filter(|n| prog.defs.contains_key(*n)) else {
        return Err(CanonError::new("query", "E002", format!("unknown function {arg}")));
      };
      let mut out = vec![Sexp::sym("rules"), arg.clone(), Sexp::list(vec![Sexp::sym("defun"), arg.clone()])];
      for it in prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop)) {
        let p = &prog.props[&it.name];
        let mut c = p.src.as_list().and_then(|l| l.get(3)).cloned().unwrap_or(Sexp::sym("?"));
        while c.head() == Some("implies") {
          c = c.as_list().unwrap().get(2).cloned().unwrap_or(Sexp::sym("?"));
        }
        let lhs = if c.head() == Some("=") { c.as_list().unwrap().get(1).cloned().unwrap_or(c.clone()) } else { c };
        if lhs.head() == Some(f) {
          let mut d = vec![Sexp::sym(if prog.thms.contains_key(&p.name) { "defthm" } else { "defprop" }), Sexp::Sym(p.name.clone())];
          if p.simp {
            d.push(Sexp::sym(":simp"));
          }
          out.push(Sexp::list(d));
        }
      }
      Ok(vec![Answer::Sexp(Sexp::list(out))])
    }
    _ => Err(CanonError::new("query", "E016", format!("query {kind} is not implemented yet"))),
  }
}

fn subst(x: &Sexp, m: &HashMap<Sym, Sexp>) -> Sexp {
  match x {
    Sexp::Sym(s) => m.get(s).cloned().unwrap_or_else(|| x.clone()),
    Sexp::List(l) => Sexp::list(l.iter().map(|y| subst(y, m)).collect()),
    _ => x.clone(),
  }
}

fn nth(x: &Sexp, k: usize) -> Sexp { x.as_list().and_then(|l| l.get(k)).cloned().unwrap_or(Sexp::sym("?")) }

/// The induction `(induct)` would choose for a property, and the goal of each
/// case (in source syntax), as the JS `plan`.
fn plan(prog: &Program, p: &Prop) -> Sexp {
  let src = nth(&p.src, 3);
  let concl = if src.head() == Some("implies") { nth(&src, 2) } else { src.clone() };
  let is_var = |x: &Sexp| x.as_sym().is_some_and(|s| p.params.iter().any(|q| &*q.name == s));
  // the first call in the conclusion of a recursive def whose value arguments are variables
  fn visit<'a>(prog: &'a Program, x: &Sexp, is_var: &dyn Fn(&Sexp) -> bool, found: &mut Option<(Sexp, &'a Def, Vec<Sym>, Vec<Sexp>)>) {
    let Some(l) = x.as_list() else { return };
    if found.is_some() {
      return;
    }
    if let Some(d) = l.first().and_then(Sexp::as_sym).and_then(|n| prog.defs.get(n)) {
      if d.self_calls > 0 && d.src_body.is_some() {
        let vals: Vec<Sym> = d.value_params().map(|q| q.name.clone()).collect();
        let args: Vec<Sexp> = l[1..].iter().skip((l.len() - 1).saturating_sub(vals.len())).cloned().collect();
        let sv = crate::report::scrut_param(prog, &d.name);
        let k = sv.as_ref().and_then(|sv| vals.iter().position(|q| q == sv));
        let ok = match (k, &sv) {
          (Some(k), _) => args.get(k).is_some_and(is_var),
          (None, None) => args.iter().all(is_var),
          _ => false,
        };
        if ok && args.len() == vals.len() {
          *found = Some((x.clone(), d, vals, args));
          return;
        }
      }
    }
    for y in &l[1..] {
      visit(prog, y, is_var, found);
    }
  }
  let mut found = None;
  visit(prog, &concl, &is_var, &mut found);
  let Some((call, d, vals, args)) = found else {
    return Sexp::list(vec![Sexp::sym("plan"), Sexp::Sym(p.name.clone()), Sexp::sym(":no-induction"), Sexp::str("no recursive call on variables; (defproof name) uses auto")]);
  };
  // the def's parameters as the call's arguments
  let to_prop: HashMap<Sym, Sexp> = vals.iter().cloned().zip(args.iter().cloned()).collect();
  struct Pl<'a> {
    d: &'a Def,
    nv: usize,
    args: Vec<Sexp>,
    src: Sexp,
    used: HashSet<Sym>,
    cases: Vec<Sexp>,
    is_var: &'a dyn Fn(&Sexp) -> bool,
  }
  impl Pl<'_> {
    // the recursive calls of a body, with the if tests that lead to each
    fn rec_calls(&self, x: &Sexp, when: &[Sexp], out: &mut Vec<(Sexp, Vec<Sexp>)>) {
      let Some(l) = x.as_list() else { return };
      if x.head() == Some("if") && l.len() == 4 {
        self.rec_calls(&l[1], when, out);
        let mut w = when.to_vec();
        w.push(l[1].clone());
        self.rec_calls(&l[2], &w, out);
        let mut w = when.to_vec();
        w.push(Sexp::list(vec![Sexp::sym("not"), l[1].clone()]));
        self.rec_calls(&l[3], &w, out);
        return;
      }
      if x.head() == Some(&*self.d.name) {
        out.push((x.clone(), when.to_vec()));
      }
      for y in &l[1..] {
        self.rec_calls(y, when, out);
      }
    }
    // the property at a recursive call: the call's variables replaced by the arguments there
    fn ih_at(&self, call: &Sexp, when: &[Sexp], m: &HashMap<Sym, Sexp>) -> Sexp {
      let l = call.as_list().unwrap();
      let ra: Vec<Sexp> = l[1..].iter().skip((l.len() - 1).saturating_sub(self.nv)).map(|y| subst(y, m)).collect();
      let mut at = HashMap::new();
      for (k, a) in self.args.iter().enumerate() {
        if let (Some(s), Some(r)) = (a.as_sym().filter(|_| (self.is_var)(a)), ra.get(k)) {
          at.insert(Sym::from(s), r.clone());
        }
      }
      let ih = subst(&self.src, &at);
      let when: Vec<Sexp> = when.iter().map(|w| subst(w, m)).collect();
      match when.len() {
        0 => ih,
        1 => Sexp::list(vec![Sexp::sym("implies"), when[0].clone(), ih]),
        _ => Sexp::list(vec![Sexp::sym("implies"), Sexp::list(std::iter::once(Sexp::sym("and")).chain(when).collect()), ih]),
      }
    }
    fn fresh(&mut self) -> Sexp {
      let mut k = 1;
      while self.used.contains(&*format!("x{k}")) {
        k += 1;
      }
      let n: Sym = format!("x{k}").into();
      self.used.insert(n.clone());
      Sexp::Sym(n)
    }
    fn named(&mut self, pat: &Sexp) -> Sexp {
      match pat {
        Sexp::Sym(s) if &**s == "_" => self.fresh(),
        Sexp::List(l) if !l.is_empty() => Sexp::list(std::iter::once(l[0].clone()).chain(l[1..].iter().map(|q| self.named(q))).collect()),
        _ => pat.clone(),
      }
    }
    fn walk_pat(&mut self, pat: &Sexp) {
      match pat {
        Sexp::Sym(s) => {
          self.used.insert(s.clone());
        }
        Sexp::List(l) => l.iter().skip(1).for_each(|q| self.walk_pat(q)),
        _ => {}
      }
    }
    // a match on a parameter splits (nested matches too, each a :where binding
    // of the property's variable); _ in a pattern gets a name, so the goal is a term
    // does x contain a match on a parameter of the def (through m)?
    fn has_match(&self, x: &Sexp, m: &HashMap<Sym, Sexp>) -> bool {
      let Some(l) = x.as_list() else { return false };
      if x.head() == Some("match") && l.get(1).and_then(Sexp::as_sym).and_then(|s| m.get(s)).is_some_and(|v| (self.is_var)(v)) {
        return true;
      }
      l.iter().any(|y| self.has_match(y, m))
    }
    // `guards`: the tests of the ifs passed on the way (the case's :if);
    // `label`: the def's top-level pattern, once a top-level match chose it
    fn split(&mut self, x: &Sexp, m: &HashMap<Sym, Sexp>, where_: &[(Sexp, Sexp)], guards: &[Sexp], label: Option<&Sexp>) {
      // an if on the way to a match splits too, its test the case's :if:
      // (take n xs) tests (= n 0) before it matches on xs
      if x.head() == Some("if") {
        let l = x.as_list().unwrap();
        if l.len() == 4 && (self.has_match(&l[2], m) || self.has_match(&l[3], m)) {
          let test = subst(&l[1], m);
          let mut g = guards.to_vec();
          g.push(test.clone());
          self.split(&l[2], m, where_, &g, label);
          let mut g = guards.to_vec();
          g.push(Sexp::list(vec![Sexp::sym("not"), test]));
          self.split(&l[3], m, where_, &g, label);
          return;
        }
      }
      if x.head() == Some("match") {
        let l = x.as_list().unwrap();
        if let Some(pv) = l.get(1).and_then(Sexp::as_sym).and_then(|s| m.get(s)).filter(|v| (self.is_var)(v)).cloned() {
          let sv: Sym = l[1].as_sym().unwrap().into();
          for cl in &l[2..] {
            let (Some(pat0), Some(rhs)) = (cl.as_list().and_then(|c| c.first()), cl.as_list().and_then(|c| c.get(1))) else { continue };
            let wild = pat0.is_sym("_");
            let pat = if wild { pat0.clone() } else { self.named(pat0) };
            self.walk_pat(&pat);
            let mut m2 = m.clone();
            let mut w2 = where_.to_vec();
            if !wild {
              m2.insert(sv.clone(), pat.clone());
              w2.push((pv.clone(), pat.clone()));
            }
            let top = where_.is_empty() && guards.is_empty();
            let lab = if top && !wild { Some(&pat) } else { label };
            self.split(rhs, &m2, &w2, guards, lab);
          }
          return;
        }
      }
      let mut rcs = vec![];
      self.rec_calls(x, &[], &mut rcs);
      let ihs: Vec<Sexp> = rcs.iter().map(|(c, w)| self.ih_at(c, w, m)).collect();
      let at: HashMap<Sym, Sexp> = where_.iter().filter_map(|(v, p)| Some((Sym::from(v.as_sym()?), p.clone()))).collect();
      let lab = label.cloned().unwrap_or(Sexp::sym("_"));
      let mut c = vec![Sexp::sym("case"), lab];
      match guards.len() {
        0 => {}
        1 => c.extend([Sexp::sym(":if"), guards[0].clone()]),
        _ => c.extend([Sexp::sym(":if"), Sexp::list(std::iter::once(Sexp::sym("and")).chain(guards.iter().cloned()).collect())]),
      }
      if where_.len() > 1 || (label.is_none() && !where_.is_empty()) {
        c.push(Sexp::sym(":where"));
        c.push(Sexp::list(where_.iter().map(|(v, p)| Sexp::list(vec![v.clone(), p.clone()])).collect()));
      }
      if !ihs.is_empty() {
        c.push(Sexp::sym(":ih"));
        c.push(Sexp::list(ihs));
      }
      c.push(Sexp::sym(":goal"));
      c.push(subst(&self.src, &at));
      self.cases.push(Sexp::list(c));
    }
  }
  let mut pl = Pl { d, nv: vals.len(), args, src, used: p.params.iter().map(|q| q.name.clone()).collect(), cases: vec![], is_var: &is_var };
  pl.split(d.src_body.as_ref().unwrap(), &to_prop, &[], &[], None);
  let mut out = vec![Sexp::sym("plan"), Sexp::Sym(p.name.clone()), Sexp::list(vec![Sexp::sym("induct"), call])];
  out.extend(pl.cases);
  Sexp::list(out)
}
