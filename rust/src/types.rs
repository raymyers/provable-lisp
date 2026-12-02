//! Canon types and unification.
//!
//! A type is a datatype or base type (`Nat`, `(List A)`), a type variable of
//! a signature (rigid inside its def), an inference variable (a meta, held in
//! [`Metas`]), a function parameter type `(-> A B)`, or an interface
//! parameter type `(Order T)`. A meta may be marked numeric: it then only
//! unifies with `Nat` or `Int`, and defaults to `Nat`.

use crate::syntax::{CanonError, Result, Sexp, Sym};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
  Con(Sym, Rc<[Ty]>),
  Tv(Sym),
  Meta(u32),
  Fn(Rc<[Ty]>, Rc<Ty>),
  Iface(Sym, Rc<[Ty]>),
}

pub fn con(name: &str, args: Vec<Ty>) -> Ty { Ty::Con(name.into(), args.into()) }
pub fn nat() -> Ty { con("Nat", vec![]) }
pub fn int() -> Ty { con("Int", vec![]) }
pub fn bool_() -> Ty { con("Bool", vec![]) }
pub fn unit() -> Ty { con("Unit", vec![]) }
pub fn string() -> Ty { con("String", vec![]) }
pub fn list_of(a: Ty) -> Ty { con("List", vec![a]) }
pub fn maybe_of(a: Ty) -> Ty { con("Maybe", vec![a]) }
pub fn io_of(a: Ty) -> Ty { con("IO", vec![a]) }
pub fn tv(name: &str) -> Ty { Ty::Tv(name.into()) }

impl Ty {
  pub fn is_con(&self, name: &str) -> bool { matches!(self, Ty::Con(n, a) if &**n == name && a.is_empty()) }
  pub fn con_name(&self) -> Option<&str> { if let Ty::Con(n, _) = self { Some(n) } else { None } }
  pub fn is_template(&self) -> bool { matches!(self, Ty::Fn(..) | Ty::Iface(..)) }
}

/// The inference variables of an elaboration.
#[derive(Default, Debug, Clone)]
pub struct Metas {
  refs: Vec<Option<Ty>>,
  num: Vec<bool>,
}

impl Metas {
  pub fn fresh(&mut self, num: bool) -> Ty {
    self.refs.push(None);
    self.num.push(num);
    Ty::Meta((self.refs.len() - 1) as u32)
  }

  /// Follow solved metas at the top.
  pub fn prune(&self, t: &Ty) -> Ty {
    let mut t = t.clone();
    while let Ty::Meta(m) = t {
      match &self.refs[m as usize] {
        Some(u) => t = u.clone(),
        None => break,
      }
    }
    t
  }

  /// Replace solved metas everywhere; with `finish`, numeric metas default to `Nat`.
  pub fn zonk(&mut self, t: &Ty, finish: bool) -> Ty {
    let t = self.prune(t);
    match &t {
      Ty::Meta(m) => {
        if finish && self.num[*m as usize] {
          self.refs[*m as usize] = Some(nat());
          return nat();
        }
        t
      }
      Ty::Con(n, a) if !a.is_empty() => Ty::Con(n.clone(), a.iter().map(|x| self.zonk(x, finish)).collect()),
      Ty::Iface(n, a) if !a.is_empty() => Ty::Iface(n.clone(), a.iter().map(|x| self.zonk(x, finish)).collect()),
      Ty::Fn(a, r) => Ty::Fn(a.iter().map(|x| self.zonk(x, finish)).collect(), Rc::new(self.zonk(r, finish))),
      _ => t,
    }
  }

  pub fn show(&self, t: &Ty) -> String {
    let t = self.prune(t);
    match &t {
      Ty::Con(n, a) | Ty::Iface(n, a) => {
        if a.is_empty() {
          n.to_string()
        } else {
          format!("({n} {})", a.iter().map(|x| self.show(x)).collect::<Vec<_>>().join(" "))
        }
      }
      Ty::Tv(n) => n.to_string(),
      Ty::Meta(m) => {
        // (an unsolved variable: any type; a numeric one defaults to Nat)
        if self.num[*m as usize] {
          "Nat".into()
        } else {
          "_".into()
        }
      }
      Ty::Fn(a, r) => {
        let mut parts: Vec<String> = a.iter().map(|x| self.show(x)).collect();
        parts.push(self.show(r));
        format!("(-> {})", parts.join(" "))
      }
    }
  }

  fn occurs(&self, m: u32, t: &Ty) -> bool {
    match self.prune(t) {
      Ty::Meta(n) => n == m,
      Ty::Con(_, a) | Ty::Iface(_, a) => a.iter().any(|x| self.occurs(m, x)),
      Ty::Fn(a, r) => a.iter().any(|x| self.occurs(m, x)) || self.occurs(m, &r),
      Ty::Tv(_) => false,
    }
  }

  /// Unify, or return false (metas solved along the way stay solved, as in the JS).
  pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
    let a = self.prune(a);
    let b = self.prune(b);
    if a == b {
      return true;
    }
    match (&a, &b) {
      (Ty::Meta(m), Ty::Meta(n)) => {
        if self.num[*m as usize] {
          self.num[*n as usize] = true;
        }
        self.refs[*m as usize] = Some(b.clone());
        true
      }
      (Ty::Meta(m), _) => {
        if self.num[*m as usize] && !is_num(&b) {
          return false;
        }
        if self.occurs(*m, &b) {
          return false;
        }
        self.refs[*m as usize] = Some(b.clone());
        true
      }
      (_, Ty::Meta(_)) => self.unify(&b, &a),
      (Ty::Tv(x), Ty::Tv(y)) => x == y,
      (Ty::Con(n, xs), Ty::Con(m, ys)) | (Ty::Iface(n, xs), Ty::Iface(m, ys)) => {
        n == m && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.unify(x, y))
      }
      (Ty::Fn(xa, xr), Ty::Fn(ya, yr)) => {
        xa.len() == ya.len() && xa.iter().zip(ya.iter()).all(|(x, y)| self.unify(x, y)) && self.unify(xr, yr)
      }
      _ => false,
    }
  }

  pub fn expect(&mut self, name: &str, got: &Ty, want: &Ty, what: &str) -> Result<()> {
    if self.unify(got, want) {
      Ok(())
    } else {
      Err(CanonError::new(name, "E003", format!("{what}: expected {}, got {}", self.show(want), self.show(got))))
    }
  }

  /// Fresh metas for the type variables of a signature.
  pub fn instantiate(&mut self, tvs: &BTreeSet<Sym>) -> HashMap<Sym, Ty> {
    tvs.iter().map(|v| (v.clone(), self.fresh(false))).collect()
  }
}

fn is_num(t: &Ty) -> bool { t.is_con("Nat") || t.is_con("Int") }

/// Substitute type variables by name.
pub fn subst(t: &Ty, m: &HashMap<Sym, Ty>) -> Ty {
  match t {
    Ty::Tv(n) => m.get(n).cloned().unwrap_or_else(|| t.clone()),
    Ty::Con(n, a) if !a.is_empty() => Ty::Con(n.clone(), a.iter().map(|x| subst(x, m)).collect()),
    Ty::Iface(n, a) if !a.is_empty() => Ty::Iface(n.clone(), a.iter().map(|x| subst(x, m)).collect()),
    Ty::Fn(a, r) => Ty::Fn(a.iter().map(|x| subst(x, m)).collect(), Rc::new(subst(r, m))),
    _ => t.clone(),
  }
}

/// The type variables of a type (types here are already zonked where it matters).
/// Whether `t` still has an unsolved inference variable.
pub fn has_meta(t: &Ty) -> bool {
  match t {
    Ty::Meta(_) => true,
    Ty::Con(_, a) | Ty::Iface(_, a) => a.iter().any(has_meta),
    Ty::Fn(a, r) => a.iter().any(has_meta) || has_meta(r),
    Ty::Tv(_) => false,
  }
}

pub fn type_vars(t: &Ty, acc: &mut BTreeSet<Sym>) {
  match t {
    Ty::Tv(n) => {
      acc.insert(n.clone());
    }
    Ty::Con(_, a) | Ty::Iface(_, a) => a.iter().for_each(|x| type_vars(x, acc)),
    Ty::Fn(a, r) => {
      a.iter().for_each(|x| type_vars(x, acc));
      type_vars(r, acc);
    }
    Ty::Meta(_) => {}
  }
}

/// A type variable is written as a single capital letter.
pub fn is_type_var_name(s: &str) -> bool { s.len() == 1 && s.as_bytes()[0].is_ascii_uppercase() }

/// What `parse_type` needs to know about the names in scope.
pub trait TypeScope {
  /// The number of parameters of a datatype, if `name` is one.
  fn type_arity(&self, name: &str) -> Option<usize>;
  /// The number of type parameters of an interface, if `name` is one.
  fn iface_arity(&self, name: &str) -> Option<usize>;
  /// The parameters and expansion of a type alias, if `name` is one (the
  /// expansion has its own aliases expanded already).
  fn alias(&self, _name: &str) -> Option<(&[Sym], &Ty)> { None }
  /// Whether `name` is defined later in the files being loaded (for "used before its definition").
  fn later(&self, _name: &str) -> bool { false }
}

/// An alias applied to `args`: its expansion with its parameters replaced.
fn expand(params: &[Sym], body: &Ty, args: Vec<Ty>) -> Ty {
  let m: HashMap<Sym, Ty> = params.iter().cloned().zip(args).collect();
  subst(body, &m)
}

fn arity_error(head: &str, n: usize, x: &Sexp, got: usize, where_: &str) -> CanonError {
  CanonError::new(where_, "E003", format!("{head} takes {n} type argument{}, but {x} gives it {got}", if n == 1 { "" } else { "s" })).about(x)
}

fn unknown(s: &str, sc: &impl TypeScope, where_: &str, x: &Sexp) -> CanonError {
  if sc.later(s) {
    return CanonError::new(where_, "E006", format!("{s} is used before its definition (definitions come before use)")).about(x);
  }
  CanonError::new(where_, "E002", format!("unknown type {s}")).about(x)
}

/// Parse a type written in source.
pub fn parse_type(x: &Sexp, sc: &impl TypeScope, where_: &str) -> Result<Ty> {
  let bad = || CanonError::new(where_, "E003", format!("bad type {x}")).about(x);
  if let Some(s) = x.as_sym() {
    if let Some((ps, body)) = sc.alias(s) {
      if !ps.is_empty() {
        return Err(arity_error(s, ps.len(), x, 0, where_));
      }
      return Ok(body.clone());
    }
    if let Some(n) = sc.type_arity(s) {
      if n > 0 {
        return Err(arity_error(s, n, x, 0, where_));
      }
      return Ok(con(s, vec![]));
    }
    if is_type_var_name(s) {
      return Ok(tv(s));
    }
    return Err(unknown(s, sc, where_, x));
  }
  let items = x.as_list().filter(|l| !l.is_empty()).ok_or_else(bad)?;
  if !items[0].is_sym("->") && items.iter().any(|y| y.is_sym("->")) {
    return Err(CanonError::new(where_, "E001", format!("a function type has -> first, then the argument types and the result: write (-> A B), not {x}")).about(x));
  }
  let head = items[0].as_sym().ok_or_else(bad)?;
  if head == "->" {
    if items.len() < 3 {
      return Err(bad());
    }
    let ts = items[1..].iter().map(|y| parse_type(y, sc, where_)).collect::<Result<Vec<_>>>()?;
    let (ret, args) = ts.split_last().unwrap();
    return Ok(Ty::Fn(args.into(), Rc::new(ret.clone())));
  }
  let args = items[1..].iter().map(|y| parse_type(y, sc, where_)).collect::<Result<Vec<_>>>()?;
  if let Some((ps, body)) = sc.alias(head) {
    if ps.len() != args.len() {
      return Err(arity_error(head, ps.len(), x, args.len(), where_));
    }
    return Ok(expand(ps, body, args));
  }
  if let Some(n) = sc.iface_arity(head) {
    if n != args.len() {
      return Err(bad());
    }
    return Ok(Ty::Iface(head.into(), args.into()));
  }
  match sc.type_arity(head) {
    None => Err(unknown(head, sc, where_, &items[0])),
    Some(n) if n != args.len() => Err(arity_error(head, n, x, args.len(), where_)),
    Some(_) => Ok(Ty::Con(head.into(), args.into())),
  }
}
