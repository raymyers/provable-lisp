//! Stuck reports (milestone 4f): logic terms decoded back to Provable Lisp syntax,
//! the destructured variables shown as patterns (`:where`), the calls that
//! cannot open (`:blocked`), a counterexample search, and suggestions. The
//! JS references are `src/provable/decode.js` and `src/provable/proof.js` (`stuck`,
//! `report`, `suggest`, `blockedCalls`).
//!
//! Decoding goes in two steps, as the JS: a logic term is first written as an
//! s-expression of the logic's own names ([`tree`]: `(CAR v_xs)`, numerals
//! folded), the variables an induction put in its place renamed back; that is
//! then decoded to Provable Lisp ([`Names::decode`]), with the fields of destructured
//! values by name. Everything after works on Provable Lisp terms.

use crate::elab::{ExprK, Pat, Program};
use crate::kernel::{Ctx, Env, Node, E};
use crate::logic::{mangle, Logic, Shape};
use crate::syntax::{Sexp, Sym};
use crate::testing::{Options, Tester, TESTS};
use crate::types::Ty;
use num_bigint::BigInt;
use std::collections::{HashMap, HashSet};

/// Text of an s-expression, the key of the maps below.
fn key(x: &Sexp) -> String { x.to_string() }

fn list(items: Vec<Sexp>) -> Sexp { Sexp::list(items) }
fn sym(s: &str) -> Sexp { Sexp::sym(s) }
fn app(h: &str, xs: Vec<Sexp>) -> Sexp {
  let mut v = vec![sym(h)];
  v.extend(xs);
  list(v)
}

/// How a datatype's values are represented (as [`Logic::shape`]).
pub fn shape(prog: &Program, tname: &str) -> Shape {
  if tname == "List" {
    return Shape::NilCons;
  }
  let d = &prog.types[tname];
  let nullary = d.ctors.iter().filter(|c| prog.ctors[*c].fields.is_empty()).count();
  if d.ctors.len() == 2 && nullary == 1 { Shape::NilCons } else { Shape::Tagged }
}

/// The name of a constructor's tag in the logic (as [`Logic::tag`]).
fn tag_name(ctor: &str) -> String { format!("Q_{}", mangle(&format!("K-{ctor}").to_uppercase())) }

/// A logic term as an s-expression of the logic's names, each term in
/// `ren` (an induction's generic value, a projection of its tuple) written
/// as the variable it stands for, numerals folded.
pub fn tree(env: &Env, cx: &Ctx, e: E, ren: &HashMap<E, E>) -> Sexp {
  if let Some(&v) = ren.get(&e) {
    if v != e {
      return tree(env, cx, v, ren);
    }
  }
  match cx.node(e) {
    Node::Var(i) => Sexp::Sym(cx.vars[*i as usize].name.as_str().into()),
    Node::Dummy(i, _) => sym(&format!("_{i}")),
    Node::App(t, args) => {
      let name = env.terms[*t as usize].name.as_str();
      let xs: Vec<Sexp> = args.iter().map(|&a| tree(env, cx, a, ren)).collect();
      match (name, &xs[..]) {
        ("ZERO", []) => Sexp::num(0),
        ("ONE", []) => Sexp::num(1),
        ("BINARY_PLUS", [Sexp::Num(a), Sexp::Num(b)]) => Sexp::Num(a + b),
        ("UNARY_MINUS", [Sexp::Num(a)]) => Sexp::Num(-a),
        (_, []) => sym(name),
        _ => app(name, xs),
      }
    }
  }
}

/// A hypothesis of a context (a conjunct of its `G`) as a logic s-expression:
/// `holds a` is `a`, `~ holds a` is `(NOT a)`; None for the others (the
/// induction hypotheses, `A. ..`, and the interface laws).
pub fn hyp_tree(env: &Env, cx: &Ctx, h: E, ren: &HashMap<E, E>) -> Option<Sexp> {
  let Node::App(t, xs) = cx.node(h) else { return None };
  match env.terms[*t as usize].name.as_str() {
    "holds" => Some(tree(env, cx, xs[0], ren)),
    "not" => {
      let Node::App(t2, ys) = cx.node(xs[0]) else { return None };
      if env.terms[*t2 as usize].name != "holds" {
        return None;
      }
      let a = tree(env, cx, ys[0], ren);
      // (NOT (NOT b)) is b
      if let Some([h, b]) = a.as_list() {
        if h.is_sym("NOT") {
          return Some(b.clone());
        }
      }
      Some(app("NOT", vec![a]))
    }
    _ => None,
  }
}

/// The conjuncts of a context's hypothesis `G` (`an` nested to the left), in order.
pub fn conjuncts(env: &Env, cx: &Ctx, g: E, out: &mut Vec<E>) {
  if let Node::App(t, xs) = cx.node(g) {
    match env.terms[*t as usize].name.as_str() {
      "an" => {
        conjuncts(env, cx, xs[0], out);
        conjuncts(env, cx, xs[1], out);
        return;
      }
      "tru" => return,
      _ => {}
    }
  }
  out.push(g);
}

#[derive(Clone, PartialEq)]
enum Want {
  Any,
  Bool,
  /// A value of a datatype (`List` among them) of this type: NIL and conses
  /// are its constructors, decoded by its shape whatever their names in the
  /// logic (`(CONS n NIL)` is `(succ n)` for a `MyNat`, `(some n)` for a `Maybe`).
  Val(Ty),
  /// A number or a string: NIL is none of its values.
  Num,
}

fn want_of(t: Option<&Ty>) -> Want {
  match t {
    Some(Ty::Con(n, _)) if &**n == "Bool" => Want::Bool,
    Some(t @ Ty::Con(n, _)) if !["Nat", "Int", "String", "Unit"].contains(&&**n) => Want::Val(t.clone()),
    Some(Ty::Con(n, _)) if &**n != "Unit" => Want::Num,
    _ => Want::Any,
  }
}

fn list_ty() -> Ty { Ty::Con("List".into(), vec![].into()) }

/// What the logic's names stand for in Provable Lisp.
pub struct Names<'a> {
  prog: &'a Program,
  /// Variables (`v_xs`) to the Provable Lisp variables and their types.
  pub vars: HashMap<String, (Sym, Ty)>,
  /// The variables' logic names in the order given (`vars` is unordered).
  order: Vec<String>,
  /// Function variables (`t_O_le`) to their keys (`O.le`) and arities.
  pub keys: HashMap<String, (Sym, usize)>,
  /// Def terms (`c_len`) to the defs, with their numbers of function arguments.
  defs: HashMap<String, (Sym, usize)>,
  /// Tags (`Q_K_RUN`) to constructors.
  tags: HashMap<String, Sym>,
  /// The types of fields of destructured values (by the text of their logic terms).
  pub types: HashMap<String, Ty>,
  /// The type of the sides of the theorem's equation, if it is one: the type
  /// of an equation between two constructor terms, which say nothing of it.
  pub eq_ty: Option<Ty>,
  /// Names for the fields of a destructured value, from the followed def's
  /// patterns: by constructor and field path (`plus|(CAR (CDR v_s))`).
  pub pat_names: HashMap<String, Sym>,
}

impl<'a> Names<'a> {
  pub fn new(prog: &'a Program, lg: &Logic<'_>) -> Names<'a> {
    let mut defs = HashMap::new();
    for (n, info) in &lg.st.defs {
      let tn = lg.env.terms[info.term as usize].name.clone();
      defs.insert(tn, (n.clone(), lg.st.nfun.get(&info.term).copied().unwrap_or(0)));
    }
    let tags = prog.ctors.keys().map(|c| (tag_name(c), c.clone())).collect();
    Names { prog, vars: HashMap::new(), order: vec![], keys: HashMap::new(), defs, tags, types: HashMap::new(), eq_ty: None, pat_names: HashMap::new() }
  }

  /// A variable of the property: its logic name, Provable Lisp name and type.
  pub fn var(&mut self, lname: &str, name: Sym, ty: Ty) {
    if self.vars.insert(lname.into(), (name, ty)).is_none() {
      self.order.push(lname.into());
    }
  }

  /// The function variables of a property's template parameters.
  pub fn template_params(&mut self, tparams: &[(Sym, Ty)]) {
    for (n, t) in tparams {
      match t {
        Ty::Fn(ps, _) => {
          self.keys.insert(Logic::fun_var_name(n), (n.clone(), ps.len()));
        }
        Ty::Iface(i, _) => {
          for m in &self.prog.ifaces[&**i].methods {
            let k = format!("{n}.{}", m.name);
            self.keys.insert(Logic::fun_var_name(&k), (k.into(), m.params.len()));
          }
        }
        _ => {}
      }
    }
  }

  /// The def a logic term name stands for (`c_len`: `len`).
  pub fn def_of(&self, term: &str) -> Option<&Sym> { self.defs.get(term).map(|(n, _)| n) }

  pub fn var_ty(&self, x: &Sexp) -> Option<&Ty> {
    match x.as_sym().and_then(|s| self.vars.get(s)) {
      Some((_, t)) => Some(t),
      None => self.types.get(&key(x)).or_else(|| {
        // (a call: its def's result type)
        let (n, _) = self.defs.get(x.head()?)?;
        self.prog.defs.get(n).map(|d| &d.ret)
      }),
    }
  }

  /// The type of a logic term, as far as its variables, the fields named and
  /// the defs it calls say: a call's result type at its arguments' types
  /// (`(rv (opts t))` is a `(List (Opt A))` for `t` a `(List A)`).
  pub fn infer(&self, x: &Sexp) -> Option<Ty> {
    if let Some((_, t)) = x.as_sym().and_then(|s| self.vars.get(s)) {
      return Some(t.clone());
    }
    if let Some(t) = self.types.get(&key(x)) {
      return Some(t.clone());
    }
    if matches!(x, Sexp::Num(_)) {
      return Some(Ty::Con("Nat".into(), vec![].into()));
    }
    let l = x.as_list()?;
    let h = l.first()?.as_sym()?;
    if h == "IF" && l.len() == 4 {
      return self.infer(&l[2]).or_else(|| self.infer(&l[3]));
    }
    let (dn, nf) = self.defs.get(h)?;
    let def = self.prog.defs.get(dn)?;
    let sub = self.call_subst(def, l.get(1 + nf..).unwrap_or(&[]));
    Some(subst_ty(&def.ret, &sub))
  }

  /// The type variables of a def at a call: matched against its arguments' types.
  fn call_subst(&self, def: &crate::elab::Def, vals: &[Sexp]) -> HashMap<Sym, Ty> {
    let mut sub = HashMap::new();
    let vparams: Vec<_> = def.params.iter().filter(|p| !p.ty.is_template()).collect();
    for (k, a) in vals.iter().enumerate() {
      if let (Some(p), Some(t)) = (vparams.get(k), self.infer(a)) {
        match_ty(&p.ty, &t, &mut sub);
      }
    }
    sub
  }

  /// A logic s-expression in Provable Lisp syntax; `fields` names accessor terms
  /// (by their text): `(CAR v_xs)` is `h` in the case `(cons h t)`.
  pub fn decode(&self, x: &Sexp, fields: &HashMap<String, Sexp>) -> Sexp { self.dec(x, fields, Want::Bool) }

  /// A logic s-expression for a value of Provable Lisp type `ty`.
  pub fn decode_as(&self, x: &Sexp, ty: &Ty) -> Sexp { self.dec(x, &HashMap::new(), want_of(Some(ty))) }

  fn dec(&self, x: &Sexp, f: &HashMap<String, Sexp>, want: Want) -> Sexp {
    if let Some(v) = f.get(&key(x)) {
      return v.clone();
    }
    let d = |y: &Sexp, w: Want| self.dec(y, f, w);
    let l = match x {
      Sexp::Sym(s) => {
        return match &**s {
          "T" => sym("true"),
          "NIL" => match &want {
            Want::Val(Ty::Con(n, _)) if &**n == "List" => sym("nil"),
            // (NIL where a number or string is wanted is no value of its
            // type: the clause has an ill-typed term, as the field of a call
            // of another constructor, `(CAR none)` simplified; shown as the
            // logic's NIL, not as a value it is not)
            Want::Num => sym("NIL"),
            Want::Val(Ty::Con(n, _)) => self.nil_of(n).unwrap_or_else(|| sym("false")),
            _ => sym("false"),
          },
          _ => {
            if let Some((n, _)) = self.vars.get(&**s) {
              Sexp::Sym(n.clone())
            } else if let Some((k, _)) = self.keys.get(&**s) {
              Sexp::Sym(k.clone())
            } else if let Some(c) = self.tags.get(&**s) {
              Sexp::Sym(c.clone())
            } else if let Some(t) = crate::logic::lit_of_name(s) {
              Sexp::Str(t.into())
            } else {
              sym(s.strip_prefix("v_").unwrap_or(s).to_lowercase().as_str())
            }
          }
        };
      }
      Sexp::List(l) if !l.is_empty() && l[0].as_sym().is_some() => l,
      _ => return x.clone(),
    };
    let h = l[0].as_sym().unwrap();
    let a = &l[1..];
    match (h, a) {
      ("EQUAL", [p, q]) => {
        // NIL beside a variable of a datatype is the empty list (or none), not false
        let w = |y: &Sexp| match self.infer(y) {
          Some(t @ Ty::Con(..)) if !["Bool", "Nat", "Int"].contains(&t.con_name().unwrap()) => match want_of(Some(&t)) {
            Want::Val(v) if self.is_data(&v) => Want::Val(v),
            _ => Want::Val(list_ty()),
          },
          Some(Ty::Con(n, _)) if &*n == "Nat" || &*n == "Int" => Want::Num,
          _ => Want::Any,
        };
        let (mut wp, mut wq) = (w(q), w(p));
        // (two constructor terms: of the type the theorem equates, `eq_ty`)
        if wp == Want::Any && wq == Want::Any {
          if let Some(t) = self.eq_ty.as_ref().filter(|t| self.is_data(t)) {
            (wp, wq) = (Want::Val(t.clone()), Want::Val(t.clone()));
          }
        }
        return app("=", vec![d(p, wp), d(q, wq)]);
      }
      ("CONSP", [y]) => {
        // (consp x) for x of a two-constructor type: x is not its constant one
        if let Some(Ty::Con(n, _)) = self.var_ty(y) {
          if self.prog.types.get(n).is_some_and(|t| !t.opaque) && shape(self.prog, n) == Shape::NilCons {
            let td = &self.prog.types[n];
            if let Some(nul) = td.ctors.iter().find(|c| self.prog.ctors[*c].fields.is_empty()) {
              return app("not", vec![app("=", vec![d(y, Want::Any), Sexp::Sym(nul.clone())])]);
            }
          }
        }
      }
      ("NOT", [y]) => return app("not", vec![d(y, Want::Bool)]),
      ("IMPLIES", [p, q]) => return app("implies", vec![d(p, Want::Bool), d(q, Want::Bool)]),
      ("IF", [c, p, q]) => {
        // Nat subtraction: (IF (LT a b) 0 (a + - b))
        if let (Some([lt, a1, b1]), Sexp::Num(z)) = (c.as_list(), p) {
          if lt.is_sym("LT") && z == &BigInt::from(0) {
            if let Some((a2, b2)) = minus(q) {
              if &a2 == a1 && &b2 == b1 {
                return app("-", vec![d(a1, Want::Any), d(b1, Want::Any)]);
              }
            }
          }
        }
        // a value fixed by its type: (IF (p v) v d)
        if type_test_of(c, p) {
          return d(p, want);
        }
        if q.is_sym("NIL") {
          return app("and", vec![d(c, Want::Bool), d(p, Want::Bool)]);
        }
        if p.is_sym("T") {
          return app("or", vec![d(c, Want::Bool), d(q, Want::Bool)]);
        }
        return app("if", vec![d(c, Want::Bool), d(p, want.clone()), d(q, want)]);
      }
      ("AND", _) => return app("and", a.iter().map(|y| d(y, Want::Bool)).collect()),
      ("OR", _) => return app("or", a.iter().map(|y| d(y, Want::Bool)).collect()),
      ("CONS", [t, rest]) => {
        // a value of a datatype, its fields given or taken from another value
        // of it: (CONS 1 (CDR l)) is (bin 1 ..l's other fields..)
        if let Want::Val(vt @ Ty::Con(n, ta)) = &want {
          // a list: its elements of the element type
          if &**n == "List" {
            return app("cons", vec![d(t, want_of(ta.first())), d(rest, want.clone())]);
          }
          if let Some(r) = self.dec_ctor(x, vt, f) {
            return r;
          }
        }
        // a tagged constructor: (CONS tag (CONS f1 .. NIL)) is (ctor f1 ..)
        if let Some(c) = t.as_sym().and_then(|s| self.tags.get(s)) {
          let ctor = &self.prog.ctors[c];
          let mut fs = vec![];
          let mut y = rest;
          while fs.len() < ctor.fields.len() {
            match y.as_list() {
              Some([h, p, q]) if h.is_sym("CONS") => {
                fs.push(p);
                y = q;
              }
              _ => break,
            }
          }
          if fs.len() == ctor.fields.len() && y.is_sym("NIL") {
            let mut out = vec![Sexp::Sym(c.clone())];
            let tys = self.field_tys(c, &want);
            out.extend(fs.iter().zip(&tys).map(|(v, ft)| d(v, want_of(Some(ft)))));
            return list(out);
          }
        }
        return app("cons", vec![d(t, Want::Any), d(rest, Want::Val(list_ty()))]);
      }
      ("BINARY_PLUS", [p, q]) => {
        if let Some((a1, b1)) = minus(x) {
          return app("-", vec![d(&a1, Want::Any), d(&b1, Want::Any)]);
        }
        return flat("+", vec![d(p, Want::Any), d(q, Want::Any)]);
      }
      ("BINARY_STAR", [p, q]) => return flat("*", vec![d(p, Want::Any), d(q, Want::Any)]),
      ("UNARY_MINUS", [p]) => return app("-", vec![Sexp::num(0), d(p, Want::Any)]),
      ("LT", [p, q]) => return app("<", vec![d(p, Want::Any), d(q, Want::Any)]),
      ("ACL2_COUNT", [p]) => return app("size", vec![d(p, Want::Any)]),
      ("NFIX" | "IFIX" | "FIX", [p]) => return d(p, want),
      ("INTEGERP" | "BOOLEANP" | "natp" | "ACL2_NUMBERP" | "STRINGP", _) => return sym("true"),
      ("app", [fv, tup]) => {
        if let Some((k, n)) = fv.as_sym().and_then(|s| self.keys.get(s)) {
          let mut out = vec![Sexp::Sym(k.clone())];
          out.extend(untuple(tup, *n).iter().map(|y| d(y, Want::Any)));
          return list(out);
        }
      }
      _ => {}
    }
    if h.starts_with("p_") {
      return sym("true");
    }
    if h == "c_nat_div" || h == "c_nat_mod" {
      return app(if h == "c_nat_div" { "/" } else { "%" }, a.iter().map(|y| d(y, Want::Any)).collect());
    }
    if h.starts_with("z_") {
      return app("size", vec![d(a.last().unwrap(), Want::Any)]);
    }
    if let Some((dn, nf)) = self.defs.get(h) {
      let def = &self.prog.defs[dn];
      let (funs, vals) = a.split_at((*nf).min(a.len()));
      let vparams: Vec<_> = def.params.iter().filter(|p| !p.ty.is_template()).collect();
      // (each argument of its parameter's type, at the types the others give the def's type variables)
      let sub = self.call_subst(def, vals);
      let vals: Vec<Sexp> = vals.iter().enumerate().map(|(k, y)| d(y, want_of(vparams.get(k).map(|p| subst_ty(&p.ty, &sub)).as_ref()))).collect();
      // template arguments go back to their parameter positions
      let mut out = vec![Sexp::Sym(dn.clone())];
      let (mut fi, mut vi) = (0, 0);
      for p in &def.params {
        match &p.ty {
          Ty::Fn(..) | Ty::Iface(..) => {
            let n = match &p.ty {
              Ty::Iface(i, _) => self.prog.ifaces[&**i].methods.len(),
              _ => 1,
            };
            out.push(funs.get(fi).map_or(sym("_"), |g| self.fun_name(g)));
            fi += n;
          }
          _ => {
            if let Some(v) = vals.get(vi) {
              out.push(v.clone());
            }
            vi += 1;
          }
        }
      }
      return list(out);
    }
    let mut out = vec![sym(&h.to_lowercase())];
    out.extend(a.iter().map(|y| d(y, Want::Any)));
    list(out)
  }

  /// Is `t` a datatype whose values the logic builds of NIL and conses (not an opaque one)?
  fn is_data(&self, t: &Ty) -> bool { t.con_name().is_some_and(|n| n == "List" || self.prog.types.get(n).is_some_and(|d| !d.opaque)) }

  /// The field types of constructor `c`, at the type wanted when it is `c`'s type.
  fn field_tys(&self, c: &str, want: &Want) -> Vec<Ty> {
    let ctor = &self.prog.ctors[c];
    match want {
      Want::Val(t @ Ty::Con(n, _)) if *n == ctor.ty_name => field_types(self.prog, c, t),
      _ => ctor.fields.iter().map(|f| f.ty.clone()).collect(),
    }
  }

  /// The constant constructor that NIL is, for a datatype of shape NilCons.
  fn nil_of(&self, tname: &str) -> Option<Sexp> {
    let td = self.prog.types.get(tname).filter(|t| !t.opaque)?;
    if shape(self.prog, tname) != Shape::NilCons {
      return None;
    }
    td.ctors.iter().find(|c| self.prog.ctors[*c].fields.is_empty()).map(|c| Sexp::Sym(c.clone()))
  }

  /// A cons as a value of datatype `tname`: its constructor and fields, the
  /// fields it does not spell out taken from the value its tail comes from,
  /// as `(CONS 1 (CDR l))` is `(bin 1 ..)` with `l`'s other fields.
  fn dec_ctor(&self, x: &Sexp, vt: &Ty, f: &HashMap<String, Sexp>) -> Option<Sexp> {
    let tname: &str = vt.con_name()?;
    let td = self.prog.types.get(tname).filter(|t| !t.opaque)?;
    let mut elems: Vec<Sexp> = vec![];
    let mut y = x.clone();
    while let Some([h, a, b]) = y.as_list() {
      if !h.is_sym("CONS") {
        break;
      }
      elems.push(a.clone());
      y = b.clone();
    }
    let tail = y;
    // the tail as (CDR^j z)
    let mut j = 0;
    let mut z = tail.clone();
    while let Some([h, a]) = z.as_list() {
      if !h.is_sym("CDR") {
        break;
      }
      j += 1;
      z = a.clone();
    }
    let rebuild = |es: &[Sexp], t: &Sexp| es.iter().rev().fold(t.clone(), |acc, e| app("CONS", vec![e.clone(), acc]));
    let (c, fields): (Sym, Vec<Sexp>) = match shape(self.prog, tname) {
      Shape::NilCons => {
        let c = td.ctors.iter().find(|c| !self.prog.ctors[*c].fields.is_empty())?.clone();
        let n = self.prog.ctors[&c].fields.len();
        // (one field: the value is (CONS field NIL), as `(succ n)` or `(some x)`;
        // a destructor elimination writes it (CONS field (CDR x)), whose
        // tail a value of the type has as NIL)
        if n == 1 {
          if elems.len() != 1 || !(tail.is_sym("NIL") || j > 0) {
            return None;
          }
          let ft = field_types(self.prog, &c, vt);
          return Some(list(vec![Sexp::Sym(c.clone()), self.dec(&elems[0], f, want_of(ft.first()))]));
        }
        let mut fs = vec![];
        for k in 0..n {
          let fk = if k < n - 1 && k < elems.len() {
            elems[k].clone()
          } else if k == n - 1 && elems.len() >= n - 1 {
            rebuild(&elems[n - 1..], &tail)
          } else if j == elems.len() && j > 0 {
            field_path(self.prog, &c, k, &z)
          } else {
            return None;
          };
          fs.push(fk);
        }
        (c, fs)
      }
      Shape::Tagged => {
        let c = elems.first()?.as_sym().and_then(|s| self.tags.get(s))?.clone();
        let n = self.prog.ctors[&c].fields.len();
        if elems.len() == n + 1 && tail.is_sym("NIL") {
          return None; // (the plain case, decoded as before)
        }
        if j != elems.len() || j == 0 || elems.len() > n + 1 {
          return None;
        }
        let mut fs = vec![];
        for k in 0..n {
          fs.push(if k + 1 < elems.len() { elems[k + 1].clone() } else { field_path(self.prog, &c, k, &z) });
        }
        (c, fs)
      }
    };
    let mut out = vec![Sexp::Sym(c.clone())];
    for (v, ft) in fields.iter().zip(&field_types(self.prog, &c, vt)) {
      out.push(self.dec(v, f, want_of(Some(ft))));
    }
    Some(list(out))
  }

  /// A function argument by name: the parameter it is, the def it calls, or the impl whose method it is.
  fn fun_name(&self, g: &Sexp) -> Sexp {
    if let Some((k, _)) = g.as_sym().and_then(|s| self.keys.get(s)) {
      return sym(k.split('.').next().unwrap());
    }
    let mut found = None;
    walk_sexp(g, &mut |y| {
      if found.is_none() {
        if let Some((dn, _)) = y.head().and_then(|h| self.defs.get(h)) {
          let def = &self.prog.defs[dn];
          found = Some(def.impl_of.clone().unwrap_or_else(|| dn.clone()));
        }
      }
    });
    found.map_or(sym("(fn ...)"), Sexp::Sym)
  }
}

/// The value of a hypothesis (a logic term) that the patterns decide: its
/// atoms are facts the patterns say (`implied`, by their text), or their
/// negations, put together with NOT and IF. A hypothesis that is true by
/// this is true of every value of the patterns' types, as the inner cells of
/// a record's encoding (H17), and is not printed.
pub fn implied_value(x: &Sexp, implied: &HashSet<String>) -> Option<bool> {
  // (a value fixed by its type, `(IF (p_Tm v) v d)`, is the value)
  fn unfix(x: &Sexp) -> Sexp {
    match x.as_list() {
      Some([h, c, p, _]) if h.is_sym("IF") && type_test_of(c, p) => unfix(p),
      Some(l) => list(l.iter().map(unfix).collect()),
      None => x.clone(),
    }
  }
  let x = &unfix(x);
  let k = key(x);
  if implied.contains(&k) || x.is_sym("T") {
    return Some(true);
  }
  if x.is_sym("NIL") || implied.contains(&key(&app("NOT", vec![x.clone()]))) {
    return Some(false);
  }
  match x.as_list()? {
    // (a type test, which the printed terms leave out, as `(p_Tm (CAR (CDR v_s)))`)
    [h, _] if h.as_sym().is_some_and(|s| s.starts_with("p_") || s == "INTEGERP") => Some(true),
    // (a cons is not NIL: true as a test)
    [h, _, _] if h.is_sym("CONS") => Some(true),
    [h, a] if h.is_sym("NOT") => implied_value(a, implied).map(|v| !v),
    [h, a, b, c] if h.is_sym("IF") => match implied_value(a, implied) {
      Some(true) => implied_value(b, implied),
      Some(false) => implied_value(c, implied),
      None => implied_value(b, implied).filter(|&v| implied_value(c, implied) == Some(v)),
    },
    _ => None,
  }
}

pub(crate) fn walk_sexp(x: &Sexp, f: &mut impl FnMut(&Sexp)) {
  f(x);
  if let Some(l) = x.as_list() {
    l.iter().for_each(|y| walk_sexp(y, f));
  }
}

/// `(BINARY_PLUS a (UNARY_MINUS b))` as `(a, b)`.
fn minus(x: &Sexp) -> Option<(Sexp, Sexp)> {
  let [h, a, nb] = x.as_list()? else { return None };
  if !h.is_sym("BINARY_PLUS") {
    return None;
  }
  let [m, b] = nb.as_list()? else { return None };
  m.is_sym("UNARY_MINUS").then(|| (a.clone(), b.clone()))
}

/// Whether `c` is a type test of `v`: `(p_T v)`, `(AND (INTEGERP v) ..)`, `(INTEGERP v)`.
fn type_test_of(c: &Sexp, v: &Sexp) -> bool {
  let Some(l) = c.as_list() else { return false };
  match l {
    [h, y] if h.as_sym().is_some_and(|s| s.starts_with("p_") || s == "INTEGERP" || s == "BOOLEANP" || s == "natp") => y == v,
    [h, p, _] if h.is_sym("AND") => type_test_of(p, v),
    _ => false,
  }
}

/// The `n` arguments of a tuple `(CONS a1 (CONS .. an))`.
fn untuple(t: &Sexp, n: usize) -> Vec<Sexp> {
  if n == 0 {
    return vec![];
  }
  let mut out = vec![];
  let mut y = t.clone();
  while out.len() + 1 < n {
    match y.as_list() {
      Some([h, a, b]) if h.is_sym("CONS") => {
        out.push(a.clone());
        y = b.clone();
      }
      _ => break,
    }
  }
  out.push(y);
  out
}

/// Nested sums flattened, constants folded and put first, as written in Provable Lisp: `(+ 2 (ln t))`.
fn flat(op: &str, xs: Vec<Sexp>) -> Sexp {
  let items: Vec<Sexp> = xs.into_iter().flat_map(|y| if y.head() == Some(op) { y.as_list().unwrap()[1..].to_vec() } else { vec![y] }).collect();
  let nums: Vec<BigInt> = items.iter().filter_map(|y| if let Sexp::Num(n) = y { Some(n.clone()) } else { None }).collect();
  let rest: Vec<Sexp> = items.iter().filter(|y| !matches!(y, Sexp::Num(_))).cloned().collect();
  if nums.len() <= 1 {
    let mut out = vec![sym(op)];
    out.extend(nums.into_iter().map(Sexp::Num));
    out.extend(rest);
    return list(out);
  }
  let k = nums.into_iter().reduce(|a, b| if op == "+" { a + b } else { a * b }).unwrap();
  if rest.is_empty() {
    return Sexp::Num(k);
  }
  let mut out = vec![sym(op), Sexp::Num(k)];
  out.extend(rest);
  list(out)
}

// ---------------------------------------------------------------------------
// destructured values as patterns

fn subst_ty(t: &Ty, m: &HashMap<Sym, Ty>) -> Ty {
  match t {
    Ty::Tv(n) => m.get(n).cloned().unwrap_or_else(|| t.clone()),
    Ty::Con(n, a) => Ty::Con(n.clone(), a.iter().map(|x| subst_ty(x, m)).collect()),
    Ty::Fn(a, r) => Ty::Fn(a.iter().map(|x| subst_ty(x, m)).collect(), subst_ty(r, m).into()),
    Ty::Iface(n, a) => Ty::Iface(n.clone(), a.iter().map(|x| subst_ty(x, m)).collect()),
    Ty::Meta(_) => t.clone(),
  }
}

/// Match a declared type (its type variables are the pattern's) against a
/// type: the variables' values in `sub` (the first value of each is kept).
fn match_ty(p: &Ty, t: &Ty, sub: &mut HashMap<Sym, Ty>) {
  match (p, t) {
    (Ty::Tv(n), _) => {
      if !matches!(t, Ty::Meta(_)) {
        sub.entry(n.clone()).or_insert_with(|| t.clone());
      }
    }
    (Ty::Con(a, xs), Ty::Con(b, ys)) | (Ty::Iface(a, xs), Ty::Iface(b, ys)) if a == b && xs.len() == ys.len() => {
      for (x, y) in xs.iter().zip(ys.iter()) {
        match_ty(x, y, sub);
      }
    }
    (Ty::Fn(xs, r), Ty::Fn(ys, q)) if xs.len() == ys.len() => {
      for (x, y) in xs.iter().zip(ys.iter()) {
        match_ty(x, y, sub);
      }
      match_ty(r, q, sub);
    }
    _ => {}
  }
}

/// The type of the two sides of a property's conclusion, when it is an equation.
pub fn eq_ty_of(body: &crate::elab::Expr) -> Option<Ty> {
  // (every equation of the statement, under its connectives: the one type they all equate)
  let mut tys: Vec<Ty> = vec![];
  crate::elab::walk(body, &mut |e| {
    if let ExprK::Prim { op: crate::elab::Prim::Eq, args, .. } = &e.k {
      if args.len() == 2 && !tys.contains(&args[0].ty) {
        tys.push(args[0].ty.clone());
      }
    }
  });
  if tys.len() == 1 { tys.pop() } else { None }
}

/// The field types of constructor `c` at the type `t` of its value.
pub fn field_types(prog: &Program, c: &str, t: &Ty) -> Vec<Ty> {
  let ctor = &prog.ctors[c];
  let td = &prog.types[&ctor.ty_name];
  let args: Vec<Ty> = match t {
    Ty::Con(_, a) => a.to_vec(),
    _ => vec![],
  };
  let m: HashMap<Sym, Ty> = td.params.iter().cloned().zip(args).collect();
  ctor.fields.iter().map(|f| subst_ty(&f.ty, &m)).collect()
}

/// Field `k` of a value `y` built by constructor `c` (as [`Logic::field`]).
pub fn field_path(prog: &Program, c: &str, k: usize, y: &Sexp) -> Sexp {
  let n = prog.ctors[c].fields.len();
  let cdrs = |m: usize, mut z: Sexp| {
    for _ in 0..m {
      z = app("CDR", vec![z]);
    }
    z
  };
  match shape(prog, &prog.ctors[c].ty_name) {
    Shape::NilCons if n == 1 => app("CAR", vec![y.clone()]),
    Shape::NilCons if k + 1 < n => app("CAR", vec![cdrs(k, y.clone())]),
    Shape::NilCons => cdrs(n - 1, y.clone()),
    Shape::Tagged => app("CAR", vec![cdrs(k + 1, y.clone())]),
  }
}

/// The hypotheses that a value `y` was built by constructor `c` says (by their text).
fn ctor_facts(prog: &Program, c: &str, y: &Sexp, out: &mut HashSet<String>) {
  let ctor = &prog.ctors[c];
  let n = ctor.fields.len();
  let consp = app("CONSP", vec![y.clone()]);
  let mut add = |e: Sexp| {
    if let Some([h, p, q]) = e.as_list() {
      if h.is_sym("EQUAL") {
        out.insert(key(&app("EQUAL", vec![q.clone(), p.clone()])));
      }
    }
    out.insert(key(&e));
  };
  let sh = shape(prog, &ctor.ty_name);
  match sh {
    Shape::NilCons => add(consp.clone()),
    Shape::Tagged => {
      let eq = app("EQUAL", vec![app("CAR", vec![y.clone()]), sym(&tag_name(c))]);
      add(app("IF", vec![consp.clone(), eq.clone(), sym("NIL")]));
      add(consp.clone());
      add(eq);
      // (and that it is none of the type's other constructors)
      for o in prog.types[&ctor.ty_name].ctors.iter().filter(|o| &***o != c) {
        let tag = sym(&tag_name(o));
        let eq_o = app("EQUAL", vec![app("CAR", vec![y.clone()]), tag.clone()]);
        add(app("NOT", vec![app("IF", vec![consp.clone(), eq_o.clone(), sym("NIL")])]));
        add(app("NOT", vec![eq_o]));
        add(app("NOT", vec![app("EQUAL", vec![y.clone(), tag])]));
      }
    }
  }
  // (and the inner cells of a value with three or more fields; of a tagged
  // value, the cell of each field, H17)
  let cells = if sh == Shape::NilCons { n.saturating_sub(2) } else { n };
  let mut z = y.clone();
  for _ in 0..cells {
    z = app("CDR", vec![z]);
    add(app("CONSP", vec![z.clone()]));
  }
  // (and the nil at the end of a tagged value, or of a one-field nilcons one)
  let end_at = if sh == Shape::Tagged { n + 1 } else if n == 1 { 1 } else { 0 };
  if end_at > 0 {
    let mut z = y.clone();
    for _ in 0..end_at {
      z = app("CDR", vec![z]);
    }
    add(app("NOT", vec![z.clone()]));
    add(app("EQUAL", vec![z.clone(), sym("NIL")]));
    add(app("NOT", vec![app("CONSP", vec![z])]));
  }
}

/// The destructured values of some terms as patterns.
pub struct Shapes {
  /// `((t (node l v r)) ..)`
  pub where_: Vec<(Sym, Sexp)>,
  /// The hypotheses (by text) that the patterns say: constructor tests.
  pub implied: HashSet<String>,
  /// The names of Nat values.
  pub nats: HashSet<Sym>,
  /// The types of the fields named (by the text of their logic terms).
  pub types: HashMap<String, Ty>,
  /// Calls whose values the terms take apart, as the variables of `where_`:
  /// the call (a logic term) and its pattern.
  pub calls: Vec<(Sexp, Sexp)>,
}

/// For each variable of a datatype whose fields the terms take apart with
/// CAR/CDR: the constructor it was built by and a name for each field
/// (`fields`, logic text to Provable Lisp, is extended in place, keeping the names
/// already in it). Fields that are taken apart in turn become nested patterns.
///
/// `hyps`: how many of the terms, the first ones, are hypotheses (a
/// checkpoint's; None for terms that are no clause). A variable of a type
/// with a constant constructor, as a list, is then shown as its constructor
/// with fields only where a hypothesis says so, `(CONSP x)` or
/// `(NOT (EQUAL x NIL))`. Its fields alone do not: `(CAR x)` in a clause
/// whose shape fact was dropped, or under a test of the shape, would print
/// `:where ((x (cons h t)))` for an x that may be nil.
pub fn shape_names(names: &Names<'_>, terms: &[Sexp], hyps: Option<usize>, fields: &mut HashMap<String, Sexp>, taken: &HashSet<Sym>) -> Shapes {
  let prog = names.prog;
  let mut keys = HashSet::new();
  let mut eqs = vec![];
  // (the tag equations that hold: not those under a negation, as
  // `(not (= (car e) num))` in the case `add`)
  // (only where they hold: a conjunct, an AND's, `(IF a b NIL)`'s; not an
  // implication's hypothesis, as an induction hypothesis `(IMPLIES (= (car s) plus) ..)`)
  fn positive_eqs(x: &Sexp, out: &mut Vec<Sexp>) {
    let Some(l) = x.as_list() else { return };
    match x.head() {
      Some("EQUAL") => out.push(x.clone()),
      Some("AND") => l.iter().skip(1).for_each(|y| positive_eqs(y, out)),
      Some("IF") if l.len() == 4 && l[3].is_sym("NIL") => {
        positive_eqs(&l[1], out);
        positive_eqs(&l[2], out);
      }
      _ => {}
    }
  }
  for t in terms {
    walk_sexp(t, &mut |x| {
      if x.as_list().is_some() {
        keys.insert(key(x));
      }
    });
    positive_eqs(t, &mut eqs);
  }
  // the values a hypothesis says are built by a constructor with fields
  fn conses(x: &Sexp, out: &mut HashSet<String>) {
    let Some(l) = x.as_list() else { return };
    match x.head() {
      Some("CONSP") if l.len() == 2 => {
        out.insert(key(&l[1]));
      }
      Some("NOT") if l.len() == 2 && l[1].head() == Some("EQUAL") => {
        if let Some([_, a, b]) = l[1].as_list() {
          if b.is_sym("NIL") {
            out.insert(key(a));
          } else if a.is_sym("NIL") {
            out.insert(key(b));
          }
        }
      }
      Some("AND") => l.iter().skip(1).for_each(|y| conses(y, out)),
      Some("IF") if l.len() == 4 && l[3].is_sym("NIL") => {
        conses(&l[1], out);
        conses(&l[2], out);
      }
      _ => {}
    }
  }
  let known: Option<HashSet<String>> = hyps.map(|n| {
    let mut out = HashSet::new();
    terms.iter().take(n).for_each(|t| conses(t, &mut out));
    out
  });
  let known = known.as_ref();
  let mut used: HashSet<Sym> = taken.clone();
  for v in fields.values() {
    if let Some(s) = v.as_sym() {
      used.insert(s.into());
    }
  }
  let mut sh = Shapes { where_: vec![], implied: HashSet::new(), nats: HashSet::new(), types: HashMap::new(), calls: vec![] };
  // the variables of the property
  let mut roots: Vec<String> = vec![];
  for t in terms {
    walk_sexp(t, &mut |x| {
      if let Some(s) = x.as_sym() {
        if names.vars.contains_key(s) && !roots.iter().any(|r| r == s) {
          roots.push(s.into());
        }
      }
    });
  }
  // (in the order the variables were given: the map's order differs between runs)
  roots.sort_by_key(|r| names.order.iter().position(|k| k == r));
  for r in &roots {
    let (n, t) = &names.vars[r];
    used.insert(n.clone());
    if t.is_con("Nat") {
      sh.nats.insert(n.clone());
    }
  }
  for r in &roots {
    let (n, t) = names.vars[r].clone();
    if let Some(p) = expand(names, &sym(r), &t, 0, &keys, &eqs, known, fields, &mut used, &mut sh) {
      sh.where_.push((n, p));
    }
  }
  // calls of defs whose parts are taken apart, as `(CAR (CDR (put k v l)))`
  // (difficulties item 3): outermost first, each once
  let mut calls: Vec<Sexp> = vec![];
  for t in terms {
    walk_sexp(t, &mut |x| {
      let call = x.head().is_some_and(|h| names.defs.contains_key(h));
      if call && !calls.contains(x) && (keys.contains(&format!("(CAR {})", key(x))) || keys.contains(&format!("(CDR {})", key(x)))) {
        calls.push(x.clone());
      }
    });
  }
  for c in calls {
    // (inside a part already named, as a call in a field of another)
    if fields.contains_key(&key(&c)) {
      continue;
    }
    let Some(t) = names.var_ty(&c).cloned() else { continue };
    if let Some(p) = expand(names, &c, &t, 0, &keys, &eqs, known, fields, &mut used, &mut sh) {
      sh.calls.push((c, p));
    }
  }
  let _ = prog;
  sh
}

/// The names a pattern binds.
pub fn pattern_names(p: &Sexp) -> Vec<Sym> {
  let mut out = vec![];
  fn go(p: &Sexp, out: &mut Vec<Sym>) {
    match p {
      Sexp::Sym(s) if &**s != "_" => out.push(s.clone()),
      Sexp::List(l) => l.iter().skip(1).for_each(|q| go(q, out)),
      _ => {}
    }
  }
  go(p, &mut out);
  out
}

/// Whether `x` mentions one of the names.
pub fn mentions_any(x: &Sexp, names: &[Sym]) -> bool {
  let mut hit = false;
  walk_sexp(x, &mut |y| {
    if y.as_sym().is_some_and(|s| names.iter().any(|n| &**n == s)) {
      hit = true;
    }
  });
  hit
}

/// `t` with the names of `pattern` bound by matching `call`: `(match call
/// (pattern t) (_ true))`.
pub fn match_call(call: &Sexp, pattern: &Sexp, t: Sexp) -> Sexp {
  app("match", vec![call.clone(), list(vec![pattern.clone(), t]), list(vec![sym("_"), sym("true")])])
}

#[allow(clippy::too_many_arguments)]
fn expand(names: &Names<'_>, y: &Sexp, t: &Ty, depth: usize, keys: &HashSet<String>, eqs: &[Sexp], known: Option<&HashSet<String>>, fields: &mut HashMap<String, Sexp>, used: &mut HashSet<Sym>, sh: &mut Shapes) -> Option<Sexp> {
  let prog = names.prog;
  let Ty::Con(tn, _) = t else { return None };
  if depth > 4 {
    return None;
  }
  let td = prog.types.get(tn).filter(|d| !d.opaque)?;
  let ky = key(y);
  if !keys.contains(&format!("(CAR {ky})")) && !keys.contains(&format!("(CDR {ky})")) {
    return None;
  }
  let with_fields: Vec<&Sym> = td.ctors.iter().filter(|c| !prog.ctors[*c].fields.is_empty()).collect();
  let c: Sym = if with_fields.len() == 1 {
    // (a call of a type with a constant constructor, as `none`: only where
    // the clause tests its shape, `(CONSP y)` or `(EQUAL y NIL)`, as a fact
    // or a branch's test; its fields alone, which a clause could keep after
    // the shape fact is gone, say nothing of its constructor)
    let tested = ["(CONSP {})", "(EQUAL {} NIL)", "(EQUAL NIL {})"].iter().any(|f| keys.contains(&f.replace("{}", &ky)));
    if with_fields.len() < td.ctors.len() && depth == 0 && y.as_sym().is_none() && !tested {
      return None;
    }
    // (in a clause: a variable too, and by a hypothesis)
    if with_fields.len() < td.ctors.len() && depth == 0 && known.is_some_and(|k| !k.contains(&ky)) {
      return None;
    }
    with_fields[0].clone()
  } else {
    // tagged: a hypothesis (EQUAL (CAR y) tag)
    let car = format!("(CAR {ky})");
    let mut hit = None;
    for e in eqs {
      if let Some([_, p, q]) = e.as_list() {
        let tag_of = |z: &Sexp| z.as_sym().and_then(|s| names.tags.get(s)).cloned();
        let h = if key(p) == car { tag_of(q) } else if key(q) == car { tag_of(p) } else { None };
        if h.is_some() {
          hit = h;
          break;
        }
      }
    }
    hit?
  };
  ctor_facts(prog, &c, y, &mut sh.implied);
  let fts = field_types(prog, &c, t);
  let mut pat = vec![Sexp::Sym(c.clone())];
  for (k, fd) in prog.ctors[&c].fields.clone().iter().enumerate() {
    let path = field_path(prog, &c, k, y);
    let kp = key(&path);
    sh.types.insert(kp.clone(), fts[k].clone());
    if let Some(sub) = expand(names, &path, &fts[k], depth + 1, keys, eqs, known, fields, used, sh) {
      fields.insert(kp, sub.clone());
      pat.push(sub);
      continue;
    }
    let own = names.pat_names.get(&format!("{c}|{kp}")).filter(|n| !used.contains(*n)).cloned();
    let name = match fields.get(&kp).and_then(Sexp::as_sym).map(Sym::from).or(own) {
      Some(s) => {
        used.insert(s.clone());
        s
      }
      None => {
        let mut n: Sym = fd.name.clone();
        let mut i = 1;
        while used.contains(&n) {
          i += 1;
          n = format!("{}{i}", fd.name).into();
        }
        used.insert(n.clone());
        n
      }
    };
    fields.insert(kp, Sexp::Sym(name.clone()));
    if fts[k].is_con("Nat") {
      sh.nats.insert(name.clone());
    }
    pat.push(Sexp::Sym(name));
  }
  Some(list(pat))
}

// ---------------------------------------------------------------------------
// Provable Lisp terms

/// A decoded term without the noise of the encoding: `true` dropped from
/// `(and ..)`, nested `and`s flattened, and `(not (< x 0))` dropped for `x` a Nat.
pub fn tidy(x: &Sexp, nats: &HashSet<Sym>) -> Sexp {
  let Some(l) = x.as_list().filter(|l| !l.is_empty()) else { return x.clone() };
  if let [h, inner] = l {
    if h.is_sym("not") {
      if let Some([lt, a, z]) = inner.as_list() {
        if lt.is_sym("<") && matches!(z, Sexp::Num(n) if n == &BigInt::from(0)) && a.as_sym().is_some_and(|s| nats.contains(s)) {
          return sym("true");
        }
      }
    }
  }
  let y: Vec<Sexp> = l.iter().enumerate().map(|(i, a)| if i > 0 { tidy(a, nats) } else { a.clone() }).collect();
  let head = y[0].as_sym().unwrap_or("");
  match head {
    // (if a false true) is (not a)
    "if" if y.len() == 4 && y[2].is_sym("false") && y[3].is_sym("true") => tidy(&app("not", vec![y[1].clone()]), nats),
    // (a type test, decoded as true: (if true a b) is a)
    "if" if y.len() == 4 && y[1].is_sym("true") => y[2].clone(),
    "and" => {
      let items: Vec<Sexp> = y[1..].iter().flat_map(|a| if a.head() == Some("and") { a.as_list().unwrap()[1..].to_vec() } else { vec![a.clone()] }).filter(|a| !a.is_sym("true")).collect();
      if items.iter().any(|a| a.is_sym("false")) {
        return sym("false");
      }
      match items.len() {
        0 => sym("true"),
        1 => items[0].clone(),
        _ => app("and", items),
      }
    }
    "or" => {
      let items: Vec<Sexp> = y[1..].iter().filter(|a| !a.is_sym("false")).cloned().collect();
      if items.iter().any(|a| a.is_sym("true")) {
        return sym("true");
      }
      match items.len() {
        0 => sym("false"),
        1 => items[0].clone(),
        _ => app("or", items),
      }
    }
    "implies" if y[1].is_sym("true") => y[2].clone(),
    // (= false p) and (= p false) for a test p: (not p)
    "=" if y.len() == 3 && (y[1].is_sym("false") || y[2].is_sym("false")) => app("not", vec![if y[1].is_sym("false") { y[2].clone() } else { y[1].clone() }]),
    "not" if y.len() == 2 && y[1].head() == Some("not") => y[1].as_list().unwrap()[1].clone(),
    "not" if y.len() == 2 && y[1].is_sym("true") => sym("false"),
    "not" if y.len() == 2 && y[1].is_sym("false") => sym("true"),
    _ => list(y),
  }
}

/// A call that cannot open: the subterm its match waits on, and why.
pub struct Blocked {
  pub term: Sexp,
  pub waits_on: Sexp,
  pub because: Sexp,
}

/// The variable a def matches on at its top.
pub fn scrut_param(prog: &Program, d: &str) -> Option<Sym> {
  let mut b = prog.defs.get(d)?.body.as_ref()?;
  while let ExprK::Let { body, .. } = &b.k {
    b = body;
  }
  match &b.k {
    ExprK::Match { scrut, .. } => match &scrut.k {
      ExprK::Var(n) => Some(n.clone()),
      _ => None,
    },
    _ => None,
  }
}

/// The subterm a call's match waits on, and why: the def's body is followed
/// with its parameters bound to the call's arguments, through `let`s, both
/// branches of each `if`, and each match whose clause is decided (binding its
/// pattern's names), to the first match that is not.
fn wait_on(prog: &Program, call: &Sexp) -> Option<(Sexp, Sexp)> {
  let l = call.as_list()?;
  let d = prog.defs.get(l[0].as_sym()?)?;
  let body = d.body.as_ref()?;
  let mut env: HashMap<Sym, Sexp> = HashMap::new();
  for (p, a) in d.params.iter().zip(l[1..].iter()) {
    env.insert(p.name.clone(), a.clone());
  }
  wait_in(prog, body, &env, 0)
}

fn is_ctor_value(prog: &Program, y: &Sexp) -> bool {
  y.is_sym("nil") || y.as_sym().is_some_and(|s| prog.ctors.contains_key(s)) || y.head().is_some_and(|h| h == "cons" || prog.ctors.contains_key(h))
}

/// Does `p` match `y`: Ok(true) with its names bound, Ok(false), or Err(z),
/// the subterm whose constructor is unknown.
fn match_pat(prog: &Program, p: &Pat, y: &Sexp, env: &mut HashMap<Sym, Sexp>) -> Result<bool, Sexp> {
  match p {
    Pat::Wild(_) => Ok(true),
    Pat::Var(n, _) => {
      env.insert(n.clone(), y.clone());
      Ok(true)
    }
    Pat::Ctor(name, subs, _) => {
      if !is_ctor_value(prog, y) {
        return Err(y.clone());
      }
      let (h, args): (&str, &[Sexp]) = match y.as_list() {
        Some(l) => (l[0].as_sym().unwrap_or(""), &l[1..]),
        None => (y.as_sym().unwrap_or(""), &[]),
      };
      if h != name.as_ref() || args.len() != subs.len() {
        return Ok(false);
      }
      for (q, a) in subs.iter().zip(args) {
        if !match_pat(prog, q, a, env)? {
          return Ok(false);
        }
      }
      Ok(true)
    }
  }
}

fn wait_in(prog: &Program, e: &crate::elab::Expr, env: &HashMap<Sym, Sexp>, depth: usize) -> Option<(Sexp, Sexp)> {
  if depth > 8 {
    return None;
  }
  match &e.k {
    ExprK::Let { body, .. } => wait_in(prog, body, env, depth),
    ExprK::If(_, a, b) => wait_in(prog, a, env, depth).or_else(|| wait_in(prog, b, env, depth)),
    ExprK::Match { scrut, clauses } => {
      let ExprK::Var(v) = &scrut.k else { return None };
      let y = env.get(v)?;
      for c in clauses {
        let mut env2 = env.clone();
        match match_pat(prog, &c.pat, y, &mut env2) {
          Ok(true) => return wait_in(prog, &c.body, &env2, depth + 1),
          Ok(false) => continue,
          Err(z) => return because(prog, z),
        }
      }
      None
    }
    _ => None,
  }
}

fn because(prog: &Program, z: Sexp) -> Option<(Sexp, Sexp)> {
  if let Some(s) = z.as_sym() {
    if !prog.ctors.contains_key(s) && s != "true" && s != "false" {
      return Some((z.clone(), list(vec![sym("variable"), z.clone()])));
    }
    return None;
  }
  if z.head().is_some_and(|h| prog.defs.contains_key(h)) {
    let b = match wait_on(prog, &z) {
      Some((_, b)) => b,
      None => list(vec![sym("call"), z.as_list().unwrap()[0].clone()]),
    };
    return Some((z, b));
  }
  None
}

/// The calls in a goal (Provable Lisp syntax) of recursive defs that cannot open.
pub fn blocked_calls(prog: &Program, goal: &Sexp) -> Vec<Blocked> {
  let mut out: Vec<Blocked> = vec![];
  fn visit(prog: &Program, x: &Sexp, out: &mut Vec<Blocked>) {
    let Some(l) = x.as_list().filter(|l| !l.is_empty()) else { return };
    l[1..].iter().for_each(|y| visit(prog, y, out));
    let Some(d) = l[0].as_sym().and_then(|h| prog.defs.get(h)) else { return };
    if d.self_calls == 0 {
      return;
    }
    if let Some((w, b)) = wait_on(prog, x) {
      if !out.iter().any(|o| o.term == *x) {
        out.push(Blocked { term: x.clone(), waits_on: w, because: b });
      }
    }
  }
  visit(prog, goal, &mut out);
  // outer calls first (the goal's), as the guide's example
  out.sort_by_key(|b| std::cmp::Reverse(key(&b.term).len()));
  let mut kept: Vec<Blocked> = vec![];
  for b in out {
    if !kept.iter().any(|o| o.waits_on == b.term && o.because == b.because) {
      kept.push(b);
    }
  }
  kept
}

pub(crate) fn replace(x: &Sexp, a: &Sexp, b: &Sexp) -> Sexp {
  if x == a {
    return b.clone();
  }
  match x.as_list() {
    Some(l) => list(l.iter().map(|y| replace(y, a, b)).collect()),
    None => x.clone(),
  }
}

/// `(- (+ k a) j)` with constants `k >= j` folded to `(+ (k-j) a)`.
fn fold_arith(x: &Sexp) -> Sexp {
  let Some(l) = x.as_list() else { return x.clone() };
  let y: Vec<Sexp> = l.iter().map(fold_arith).collect();
  if let [m, p, Sexp::Num(j)] = &y[..] {
    if m.is_sym("-") && p.head() == Some("+") {
      let pl = p.as_list().unwrap();
      if let Some(k) = pl[1..].iter().find_map(|z| if let Sexp::Num(k) = z { Some(k.clone()) } else { None }) {
        if &k >= j {
          let rest: Vec<Sexp> = pl[1..].iter().filter(|z| !matches!(z, Sexp::Num(n) if *n == k)).cloned().collect();
          let r = k - j;
          if r == BigInt::from(0) {
            return if rest.len() == 1 { rest[0].clone() } else { app("+", rest) };
          }
          let mut out = vec![sym("+"), Sexp::Num(r)];
          out.extend(rest);
          return list(out);
        }
      }
    }
  }
  list(y)
}

pub(crate) fn conj(xs: &[Sexp]) -> Sexp { if xs.len() == 1 { xs[0].clone() } else { app("and", xs.to_vec()) } }

/// The property a stuck report is for: what testing a candidate needs.
pub struct Subject<'a> {
  pub name: Sym,
  /// The property's parameters (template ones too), for the types of a term's variables.
  pub params: &'a [crate::elab::Param],
  /// The property's statement in source form.
  pub body: Option<Sexp>,
}

/// Test a Provable Lisp term (2000 cases): the result, or None when it is no term testing can run.
pub fn test_term(prog: &mut Program, s: &Subject<'_>, term: &Sexp) -> Option<crate::testing::TestResult> {
  let known: Vec<(Sym, Ty)> = s.params.iter().map(|q| (q.name.clone(), q.ty.clone())).collect();
  let (params, body) = prog.term_typed(term, &known, &s.name).ok()?;
  let prog: &Program = prog;
  Tester::new(prog).test(&params, &body, Options::default()).ok()
}

/// A candidate lemma that 2000 tests pass (one whose conclusion is trivially
/// true says nothing), with each hypothesis `(= e v)` on a variable `v` not
/// in `e` dropped and `e` put for `v` ([`fertilize`]).
pub(crate) fn tested(prog: &mut Program, s: &Subject<'_>, cand: Sexp) -> Option<Sexp> {
  // (the stronger form first, then the one that says the same)
  let strong = fertilize(prog, cand.clone(), true);
  let weak = fertilize(prog, cand, false);
  let mut tries = vec![strong];
  if weak != tries[0] {
    tries.push(weak);
  }
  for cand in tries {
    let mut c = &cand;
    while c.head() == Some("implies") {
      c = &c.as_list().unwrap()[2];
    }
    if c.is_sym("true") {
      continue;
    }
    if let Some([h, a, b]) = c.as_list() {
      if h.is_sym("=") && a == b {
        continue;
      }
    }
    if test_term(prog, s, &cand).is_some_and(|r| r.ok && r.untestable.is_none()) {
      return Some(cand);
    }
  }
  None
}

/// Is `x` a variable of a term (no constructor, def or constant)?
pub(crate) fn is_var(prog: &Program, x: &Sexp) -> bool { x.as_sym().is_some() && prog.free_names(x).len() == 1 }

/// `(implies (and .. (= e v) ..) c)`, with `v` a variable that `e` does not
/// contain, says the same as `(implies (and ..) c)` with `e` for `v`: the
/// form a rule can use (the generalized induction hypothesis
/// `(= (decode ys) t)` becomes `(decode ys)` in the conclusion).
///
/// With `strong`, a hypothesis `(= e b)` whose term `b`'s variables occur
/// elsewhere only inside `b` goes too, `e` put for `b`: that generalizes `b`
/// first, so the lemma says more, and it must be tested again
/// (`(= (ln ys) (ln t))` with `(+ 1 (ln t))` gives `(+ 1 (ln ys))`).
pub(crate) fn fertilize(prog: &Program, x: Sexp, strong: bool) -> Sexp {
  let Some([_, h, c]) = x.as_list().filter(|_| x.head() == Some("implies")) else { return x };
  let mut hs: Vec<Sexp> = match h.as_list() {
    Some(l) if h.head() == Some("and") => l[1..].to_vec(),
    _ => vec![h.clone()],
  };
  let mut c = c.clone();
  let eq_var = |i: usize, hs: &[Sexp], c: &Sexp| -> Option<(Sexp, Sexp)> {
    let [e, a, b] = hs[i].as_list()? else { return None };
    if !e.is_sym("=") {
      return None;
    }
    let sides = [(b, a), (a, b)];
    if let Some((v, e)) = sides.iter().find(|(v, e)| is_var(prog, v) && !mentions_any(e, &[v.as_sym().unwrap().into()])) {
      return Some(((*v).clone(), (*e).clone()));
    }
    if !strong {
      return None;
    }
    // (b's variables gone from the rest once b is: b generalizes)
    let hole = sym("?hole");
    sides.iter().find(|(v, e)| {
      let vs = prog.free_names(v);
      v.as_list().is_some() && !vs.is_empty() && !contains_term(e, v) && hs.iter().enumerate().filter(|&(j, _)| j != i).map(|(_, q)| q).chain(std::iter::once(c)).all(|q| !mentions_any(&replace(q, v, &hole), &vs))
    }).map(|(v, e)| ((*v).clone(), (*e).clone()))
  };
  while let Some((i, (v, e))) = (0..hs.len()).find_map(|i| eq_var(i, &hs, &c).map(|p| (i, p))) {
    hs.remove(i);
    hs = hs.iter().map(|q| replace(q, &v, &e)).collect();
    c = replace(&c, &v, &e);
  }
  if hs.is_empty() {
    c
  } else {
    app("implies", vec![conj(&hs), c])
  }
}

/// The statement with its conclusion `(= a b)` turned when `b` contains `a`.
fn orient(stmt: &Sexp) -> Sexp {
  match stmt.as_list() {
    Some([h, hy, c]) if h.is_sym("implies") => list(vec![h.clone(), hy.clone(), orient(c)]),
    Some([e, a, b]) if e.is_sym("=") && a != b && contains_term(b, a) => list(vec![e.clone(), b.clone(), a.clone()]),
    _ => stmt.clone(),
  }
}

pub(crate) fn contains_term(x: &Sexp, y: &Sexp) -> bool { x == y || x.as_list().is_some_and(|l| l.iter().any(|z| contains_term(z, y))) }

/// A type in source syntax; an unsolved type is a type variable (`A`, `B` ..).
pub fn ty_sexp(prog: &Program, t: &Ty, tvs: &mut HashMap<u32, String>, used: &mut std::collections::BTreeSet<String>) -> Sexp {
  match prog.metas.prune(t) {
    Ty::Con(n, a) | Ty::Iface(n, a) => {
      if a.is_empty() {
        Sexp::Sym(n)
      } else {
        let mut v = vec![Sexp::Sym(n)];
        v.extend(a.iter().map(|x| ty_sexp(prog, x, tvs, used)));
        Sexp::list(v)
      }
    }
    Ty::Tv(n) => Sexp::Sym(n),
    Ty::Meta(m) => {
      if let Some(n) = tvs.get(&m) {
        return Sexp::sym(n);
      }
      let n = (b'A'..=b'Z').map(|c| (c as char).to_string()).find(|c| !used.contains(c)).unwrap_or_else(|| "T".into());
      used.insert(n.clone());
      tvs.insert(m, n.clone());
      Sexp::sym(&n)
    }
    Ty::Fn(a, r) => {
      let mut v = vec![sym("->")];
      v.extend(a.iter().map(|x| ty_sexp(prog, x, tvs, used)));
      v.push(ty_sexp(prog, &r, tvs, used));
      Sexp::list(v)
    }
  }
}

/// `body` as `(defthm name ((v Type) ..) body opt ..)`, its variables typed
/// by inference (those in `known` keep their types); None when it is no term.
pub fn defthm_of(prog: &mut Program, known: &[(Sym, Ty)], name: &str, body: &Sexp, opts: Vec<Sexp>) -> Option<(Sexp, Vec<crate::elab::Param>, crate::elab::Expr)> {
  let (params, e) = prog.term_typed(body, known, name).ok()?;
  let mut used = std::collections::BTreeSet::new();
  for p in &params {
    let mut tv = std::collections::BTreeSet::new();
    crate::types::type_vars(&p.ty, &mut tv);
    used.extend(tv.iter().map(|s| s.to_string()));
  }
  let mut tvs = HashMap::new();
  let ps: Vec<Sexp> = params.iter().map(|p| list(vec![Sexp::Sym(p.name.clone()), ty_sexp(prog, &p.ty, &mut tvs, &mut used)])).collect();
  let mut d = vec![sym("defthm"), sym(name), list(ps), body.clone()];
  d.extend(opts);
  Some((list(d), params, e))
}

/// The goal name a hint about a checkpoint goes on: "Goal" for the top-level
/// checkpoint, "Subgoal *1/k" for a case of the induction on the original
/// goal (its primes dropped); None for a clause pushed from a case (no hint
/// reaches it yet).
pub fn hint_goal(cp: &str) -> Option<String> {
  let n = cp.trim_end_matches('\'');
  if n.eq_ignore_ascii_case("Goal") {
    return Some("Goal".into());
  }
  n.strip_prefix("Subgoal *1/")?.parse::<usize>().ok()?;
  Some(n.to_string())
}

/// A name for a suggested lemma, from the calls it is about: the def on its
/// left side and the first def (or constant) under it, `decode-push` for
/// `(= (decode (push h ys)) ..)`; else `thm-lemma`. Never a name the program
/// has, nor one another suggestion has taken.
fn lemma_name(prog: &Program, thm: &str, stmt: &Sexp) -> Sym {
  let mut c = stmt;
  while c.head() == Some("implies") {
    c = &c.as_list().unwrap()[2];
  }
  if c.head() == Some("not") {
    c = &c.as_list().unwrap()[1];
  }
  let is_call = |x: &Sexp| x.head().is_some_and(|h| prog.defs.contains_key(h));
  let side = match c.as_list() {
    Some([h, a, b]) if h.is_sym("=") => {
      if is_call(a) || !is_call(b) {
        a
      } else {
        b
      }
    }
    _ => c,
  };
  let mut parts: Vec<String> = vec![];
  if is_call(side) {
    let l = side.as_list().unwrap();
    parts.push(l[0].to_string());
    for a in &l[1..] {
      if is_call(a) {
        parts.push(a.head().unwrap().to_string());
        break;
      }
      if a.as_sym().is_some_and(|n| n == "nil" || n == "true" || n == "false" || prog.ctors.contains_key(n)) {
        parts.push(a.to_string());
        break;
      }
      // (a constructor applied: `add-succ-right` for `(add a (succ b))`)
      if let Some(c) = a.head().filter(|c| prog.ctors.contains_key(*c) && *c != "cons") {
        parts.push(c.to_string());
        if !std::ptr::eq(a, &l[1]) {
          parts.push("right".into());
        }
        break;
      }
    }
  }
  let base = match parts.len() {
    0 => format!("{thm}-lemma"),
    1 => format!("{}-lemma", parts[0]),
    _ => parts.join("-"),
  };
  let taken = |n: &str| prog.name_taken(n) || n == thm || prog.suggested.values().any(|m| &**m == n);
  let mut n = base.clone();
  let mut i = 1;
  while taken(&n) {
    i += 1;
    n = format!("{base}-{i}");
  }
  n.into()
}

/// A tested statement as the `defthm` to add before the theorem, with how
/// many tests it passed: `(lemma (defthm name ((v Type) ..) stmt) :tested 2000)`.
/// A def the theory has disabled at the theorem, and that the statement
/// calls, is enabled for the lemma's proof by a hint (the lemma goes where
/// the theorem is, so it has the same theory).
pub(crate) fn lemma_form(prog: &mut Program, s: &Subject<'_>, stmt: &Sexp) -> Option<Sexp> {
  // (an equation whose right side contains its left is turned, so that its
  // rule does not loop: `(= (append x nil) x)`, not `(= x (append x nil))`)
  let stmt = &orient(stmt);
  let k = key(stmt);
  let name = match prog.suggested.get(&k) {
    Some(n) => n.clone(),
    None => lemma_name(prog, &s.name, stmt),
  };
  let mut dis: Vec<Sexp> = vec![];
  if let Some(spec) = prog.thms.get(&s.name) {
    walk_sexp(stmt, &mut |x| {
      if let Some(n) = x.as_sym() {
        if spec.disabled.contains(n) && prog.defs.contains_key(n) && !dis.contains(x) {
          dis.push(x.clone());
        }
      }
    });
  }
  let opts = if dis.is_empty() {
    vec![]
  } else {
    let mut en = vec![sym("enable")];
    en.extend(dis);
    vec![sym(":hints"), list(vec![list(vec![Sexp::str("Goal"), sym(":in-theory"), list(en)])])]
  };
  let known: Vec<(Sym, Ty)> = s.params.iter().map(|q| (q.name.clone(), q.ty.clone())).collect();
  let (d, _, _) = defthm_of(prog, &known, &name, stmt, opts)?;
  let d = crate::suggest::clean_names(prog, s, d);
  prog.suggested.insert(k, name);
  Some(list(vec![sym("lemma"), d, sym(":tested"), Sexp::num(TESTS as u64)]))
}

/// What the induction on a failed theorem's original goal took apart, for
/// the hints its checkpoints suggest.
#[derive(Default)]
pub struct Induction {
  /// The theorem's variables it takes apart (changed, or measured).
  pub split: HashSet<Sym>,
  /// The names its cases give their parts, as `:where` prints them
  /// (`h`, `t` for `(cons h t)`), which a hint on a case may use.
  pub case_vars: HashSet<Sym>,
}

/// Where the hints a stuck report suggests go, and what they may say.
pub struct HintSite<'a> {
  /// The goal name a hint about this checkpoint goes on ([`hint_goal`]);
  /// None when no hint reaches it (then none is suggested).
  pub goal: Option<String>,
  /// The names a hint's terms may use on that goal: the theorem's
  /// variables, and on a case of the induction the case's.
  pub names: HashSet<Sym>,
  /// The variables not to split: those the induction went on to take apart
  /// (on the checkpoint at "Goal" of a theorem that was then inducted on).
  pub split: &'a HashSet<Sym>,
}

impl HintSite<'_> {
  /// Can a hint on the goal say `x`: is each variable of it one the goal has
  /// (a method `O.le` of an interface parameter `O` counting as `O`)?
  fn says(&self, prog: &Program, x: &Sexp) -> bool {
    prog.free_names(x).iter().all(|n| self.names.contains(n) || n.split_once('.').is_some_and(|(p, _)| self.names.contains(p)))
  }
}

/// The suggestions of a stuck report: the lemmas of the fast steps of the
/// pipeline (`suggest.rs`), each in the form to add to the file,
/// `(lemma (defthm ..) :tested 2000)`, and the hints a full check verifies,
/// `(hint ("Subgoal *1/1" :cases (t)))`, whose entry goes in the theorem's
/// `:hints`. A hint is printed only once a trial shows that it makes the
/// theorem prove, so the fast steps print none.
///
/// `near` holds the conditions of near-misses: a Bool call in one that no
/// hypothesis decides is a split to try, `:cases ((in x t))`, and the
/// condition itself a fact to prove; when a hypothesis is the condition
/// about a different term, the equation between the two terms is a lemma.
/// With `full`, each lemma says where it came from (`:by`), which the full
/// check takes out again.
#[allow(clippy::too_many_arguments)]
pub fn suggest(prog: &mut Program, s: &Subject<'_>, goal: Option<&Sexp>, hyps: &[Sexp], blocked: &[Blocked], near: &[Sexp], where_: &[(Sym, Sexp)], inducting: bool, site: &HintSite<'_>, full: bool) -> Suggestions {
  let add = |v: &mut Vec<Sexp>, x: Sexp| {
    if !v.contains(&x) {
      v.push(x);
    }
  };
  // (`:use` items; `:cases` terms)
  let mut uses: Vec<Sexp> = vec![];
  let mut cases: Vec<Sexp> = vec![];
  // a value already split (a case's variable), or one the induction went on
  // to take apart, is not split again
  let mut seen: HashSet<Sexp> = where_.iter().map(|(v, _)| Sexp::Sym(v.clone())).chain(site.split.iter().map(|v| Sexp::Sym(v.clone()))).collect();
  for b in blocked {
    if let Some([k, v]) = b.because.as_list() {
      if k.is_sym("variable") && seen.insert(v.clone()) {
        cases.push(v.clone());
      }
    }
  }
  let known: HashSet<Sexp> = hyps.iter().flat_map(|h| std::iter::once(h.clone()).chain(h.as_list().filter(|l| l.len() == 2 && l[0].is_sym("not")).map(|l| l[1].clone()))).collect();
  for cond in near {
    let parts: Vec<Sexp> = match cond.as_list() {
      Some(l) if !l.is_empty() && l[0].is_sym("and") => l[1..].to_vec(),
      _ => vec![cond.clone()],
    };
    for q in parts {
      let bool_call = q.head().and_then(|h| prog.defs.get(h)).is_some_and(|d| d.ret.is_con("Bool"));
      if bool_call && !known.contains(&q) {
        add(&mut cases, q.clone());
      }
    }
  }
  if goal.is_some() {
    // the other side of an interface law `(or (m a b) (n c d))` when a
    // hypothesis negates one side: (O.le h x) from (not (O.le x h)), by
    // totality, as a `:use` of the law at those arguments
    for h in hyps {
      if let Some([n, inner]) = h.as_list() {
        if n.is_sym("not") {
          for q in law_instances(prog, inner) {
            add(&mut uses, q);
          }
        }
      }
    }
  }
  let mut lemmas: Vec<Sexp> = vec![];
  let shown = if full { crate::suggest::FULL_SHOWN } else { crate::suggest::SHOWN };
  // (a full check also gets step 2b's lemmas past the others, which have
  // trials of their own)
  let mut more = 0;
  for c in crate::suggest::lemma_candidates(prog, s, goal, hyps, blocked, near, where_, inducting) {
    if full && crate::suggest::is_more(c.by) && lemmas.len() >= shown {
      if more >= crate::suggest::MORE_SHOWN {
        break;
      }
      more += 1;
    } else if lemmas.len() >= shown {
      continue;
    }
    if let Some(mut x) = lemma_form(prog, s, &c.stmt) {
      if full {
        if let Sexp::List(l) = &mut x {
          let mut v = l.to_vec();
          v.extend([sym(":by"), sym(c.by)]);
          x = list(v);
        }
      }
      add(&mut lemmas, x);
    }
  }
  let mut hints = vec![];
  if let Some(g) = &site.goal {
    let hint = |k: &str, x: &Sexp| list(vec![sym("hint"), list(vec![Sexp::str(g), sym(k), list(vec![x.clone()])])]);
    for u in uses.iter().filter(|u| site.says(prog, u)) {
      add(&mut hints, hint(":use", u));
    }
    for c in cases.iter().filter(|c| site.says(prog, c)) {
      add(&mut hints, hint(":cases", c));
    }
  }
  Suggestions { lemmas, hints }
}

/// What [`suggest`] gives a checkpoint.
pub struct Suggestions {
  /// `(lemma (defthm ..) :tested 2000)`, best first.
  pub lemmas: Vec<Sexp>,
  /// `(hint (GOAL key value))`, not verified: a full check tries each.
  pub hints: Vec<Sexp>,
}

/// For a call `(P.m args)` of an interface method: each of the interface's
/// laws `(or (m ..) (k ..))` whose arguments are its parameters, as the
/// `:use` item that gives it at the arguments that make the matched side the
/// call, `(:instance P.law (a x) (b h))`: with the call false, it gives the
/// other side.
fn law_instances(prog: &Program, call: &Sexp) -> Vec<Sexp> {
  let mut out = vec![];
  let Some(l) = call.as_list() else { return out };
  let Some((p, m)) = l.first().and_then(|f| f.as_sym()).and_then(|f| f.split_once('.')) else { return out };
  let args = &l[1..];
  let as_call = |e: &crate::elab::Expr| -> Option<(Sym, Vec<Sym>)> {
    let ExprK::ICall { method, args, .. } = &e.k else { return None };
    let vs: Option<Vec<Sym>> = args.iter().map(|a| match &a.k {
      ExprK::Var(v) => Some(v.clone()),
      _ => None,
    }).collect();
    Some((method.clone(), vs?))
  };
  for iface in prog.ifaces.values() {
    if !iface.methods.iter().any(|x| &*x.name == m) {
      continue;
    }
    for law in &iface.props {
      let ExprK::Prim { op: crate::elab::Prim::Or, args: sides, .. } = &law.body.k else { continue };
      if sides.len() != 2 {
        continue;
      }
      let (Some(x), Some(y)) = (as_call(&sides[0]), as_call(&sides[1])) else { continue };
      for (this, other) in [(&x, &y), (&y, &x)] {
        if &*this.0 != m || this.1.len() != args.len() {
          continue;
        }
        let bind: HashMap<&Sym, &Sexp> = this.1.iter().zip(args).collect();
        if other.1.iter().any(|v| !bind.contains_key(v)) {
          continue;
        }
        let mut q = vec![sym(":instance"), sym(&format!("{p}.{}", law.short))];
        q.extend(law.params.iter().filter_map(|v| bind.get(&v.name).map(|a| list(vec![Sexp::Sym(v.name.clone()), (*a).clone()]))));
        out.push(list(q));
        // (one instance of a law: the other orientation gives the same fact)
        break;
      }
    }
  }
  out
}

/// `(lemma (= a b))` when the condition `c` and a hypothesis have the same
/// form and differ in one place, `a` in the hypothesis and `b` in `c`:
/// proving it turns the hypothesis into the condition. E.g. the hypothesis
/// `(< i (ln (app xs nil)))` and the condition `(< i (ln xs))`.
pub(crate) fn bridge_lemmas(prog: &mut Program, s: &Subject<'_>, c: &Sexp, hyps: &[Sexp]) -> Vec<Sexp> {
  fn diff(x: &Sexp, y: &Sexp, out: &mut Vec<(Sexp, Sexp)>) {
    if x == y {
      return;
    }
    match (x.as_list(), y.as_list()) {
      (Some(a), Some(b)) if a.len() == b.len() && !a.is_empty() && a[0] == b[0] => {
        for k in 1..a.len() {
          diff(&a[k], &b[k], out);
        }
      }
      _ => out.push((x.clone(), y.clone())),
    }
  }
  let mut out = vec![];
  for h in hyps {
    if h.head().is_none() || h.head() != c.head() {
      continue;
    }
    let mut d = vec![];
    diff(h, c, &mut d);
    let [(a, b)] = d.as_slice() else { continue };
    if a.as_list().is_none() && b.as_list().is_none() {
      continue;
    }
    if let Some(cand) = tested(prog, s, app("=", vec![a.clone(), b.clone()])) {
      out.push(cand);
    }
  }
  out
}

/// For a call `(f a ..)` of a def whose body is an if: each branch at the
/// arguments, as `(lemma (= (f a ..) branch))` when testing does not refute it.
pub(crate) fn unfold_lemmas(prog: &mut Program, s: &Subject<'_>, call: &Sexp) -> Vec<Sexp> {
  let Some(l) = call.as_list().filter(|l| !l.is_empty()) else { return vec![] };
  let Some(d) = l[0].as_sym().and_then(|h| prog.defs.get(h)).cloned() else { return vec![] };
  let Some(src) = d.src_body.clone() else { return vec![] };
  let Some(sl) = src.as_list().filter(|sl| sl.len() == 4 && sl[0].is_sym("if")) else { return vec![] };
  if d.params.iter().any(|p| p.ty.is_template()) || l[1..].iter().all(|a| a.as_sym().is_some()) {
    return vec![];
  }
  let m: HashMap<Sym, Sexp> = d.params.iter().map(|p| p.name.clone()).zip(l[1..].iter().cloned()).collect();
  fn sub(x: &Sexp, m: &HashMap<Sym, Sexp>) -> Sexp {
    match x {
      Sexp::Sym(n) => m.get(n).cloned().unwrap_or_else(|| x.clone()),
      Sexp::List(l) => list(l.iter().map(|y| sub(y, m)).collect()),
      _ => x.clone(),
    }
  }
  let mut out = vec![];
  for br in [&sl[2], &sl[3]] {
    let rhs = fold_arith(&sub(br, &m));
    if let Some(c) = tested(prog, s, app("=", vec![call.clone(), rhs])) {
      out.push(c);
    }
  }
  out
}

/// The induction hypothesis's call, generalized: when the goal contains a
/// call `c` that the property at a smaller argument `w` also contains (as
/// `(isort O t)` in `(sorted O (insert O h (isort O t)))`), the lemma
/// `(implies P' goal')` with `c` replaced by a fresh variable in the property
/// `P[v := w]` and in the goal.
pub(crate) fn ih_lemma(prog: &mut Program, s: &Subject<'_>, goal: &Sexp) -> Option<Sexp> {
  let body = s.body.clone()?;
  let vals: Vec<Sym> = s.params.iter().filter(|q| !q.ty.is_template()).map(|q| q.name.clone()).collect();
  let mut atoms: Vec<Sym> = vec![];
  let mut subs: HashSet<Sexp> = HashSet::new();
  fn scan(x: &Sexp, atoms: &mut Vec<Sym>, subs: &mut HashSet<Sexp>) {
    match x {
      Sexp::List(l) => {
        subs.insert(x.clone());
        l[1..].iter().for_each(|y| scan(y, atoms, subs));
      }
      Sexp::Sym(a) => {
        if !atoms.contains(a) {
          atoms.push(a.clone());
        }
      }
      _ => {}
    }
  }
  scan(goal, &mut atoms, &mut subs);
  let mut fresh = String::from("ys");
  while atoms.iter().any(|a| **a == *fresh) || vals.iter().any(|v| **v == *fresh) {
    fresh.push('1');
  }
  let fresh = sym(&fresh);
  for v in &vals {
    for w in &atoms {
      if vals.contains(w) || prog.ctors.contains_key(w) || prog.defs.contains_key(w) || &**w == "nil" || &**w == "true" || &**w == "false" {
        continue;
      }
      let p = replace(&body, &Sexp::Sym(v.clone()), &Sexp::Sym(w.clone()));
      let mut calls = vec![];
      fn walk_p(x: &Sexp, top: &Sexp, w: &Sexp, subs: &HashSet<Sexp>, calls: &mut Vec<Sexp>) {
        if let Some(l) = x.as_list() {
          if x != top && subs.contains(x) && l.iter().any(|y| y == w) {
            calls.push(x.clone());
          }
          l[1..].iter().for_each(|y| walk_p(y, top, w, subs, calls));
        }
      }
      walk_p(&p, &p, &Sexp::Sym(w.clone()), &subs, &mut calls);
      for c in calls {
        let a = replace(&p, &c, &fresh);
        let b = replace(goal, &c, &fresh);
        if a == b {
          continue;
        }
        if let Some(cand) = tested(prog, s, app("implies", vec![a, b])) {
          return Some(cand);
        }
      }
    }
  }
  None
}

/// The goal with a blocked non-variable call generalized, kept if testing does not refute it.
pub(crate) fn blocked_lemma(prog: &mut Program, s: &Subject<'_>, goal: &Sexp, hyps: &[Sexp], blocked: &[Blocked]) -> Option<Sexp> {
  let gens: Vec<&Sexp> = blocked.iter().filter(|b| b.waits_on.as_list().is_some() && !b.because.head().is_some_and(|h| h == "variable")).map(|b| &b.waits_on).collect();
  let terms: Vec<&Sexp> = if gens.is_empty() { blocked.iter().map(|b| &b.waits_on).filter(|w| w.as_list().is_some()).collect() } else { gens };
  let t = (*terms.first()?).clone();
  // (a name neither the theorem's nor the goal's, so that its type is the term's)
  let used: Vec<Sym> = prog.free_names(goal).into_iter().chain(hyps.iter().flat_map(|h| prog.free_names(h))).chain(s.params.iter().map(|q| q.name.clone())).collect();
  let mut fresh = String::from("xs");
  while used.iter().any(|u| **u == *fresh) {
    fresh.push('1');
  }
  let fresh = sym(&fresh);
  let g = replace(goal, &t, &fresh);
  let ft = key(&fresh);
  let tt = key(&t);
  let hs: Vec<Sexp> = hyps.iter().map(|h| replace(h, &t, &fresh)).filter(|h| key(h).contains(&ft) && !key(h).contains(&tt)).collect();
  let cand = if hs.is_empty() { g } else { app("implies", vec![conj(&hs), g]) };
  tested(prog, s, cand)
}

/// The variables of a term that `where_` takes apart, replaced by their patterns.
pub fn at_patterns(x: &Sexp, where_: &[(Sym, Sexp)]) -> Sexp {
  // (a variable is not expanded inside its own expansion: a pattern may name
  // its value's part as the value, `t` as `(cons h t)`, H14)
  fn go(x: &Sexp, where_: &[(Sym, Sexp)], open: &mut Vec<Sym>) -> Sexp {
    match x {
      Sexp::Sym(s) => match where_.iter().find(|(v, _)| v == s) {
        Some((v, p)) if !open.contains(v) => {
          open.push(v.clone());
          let r = go(p, where_, open);
          open.pop();
          r
        }
        _ => x.clone(),
      },
      Sexp::List(l) => list(l.iter().map(|y| go(y, where_, open)).collect()),
      _ => x.clone(),
    }
  }
  go(x, where_, &mut vec![])
}

/// `(none :tested n)` or the counterexample of the stuck goal under its hypotheses.
pub fn counterexample(prog: &mut Program, s: &Subject<'_>, goal: &Sexp, hyps: &[Sexp]) -> Sexp {
  let term = if hyps.is_empty() { goal.clone() } else { app("implies", vec![conj(hyps), goal.clone()]) };
  match test_term(prog, s, &term) {
    Some(r) if !r.ok => list(r.counterexample.iter().map(|(n, v)| list(vec![Sexp::Sym(n.clone()), v.clone()])).collect()),
    Some(r) => list(vec![sym("none"), sym(":tested"), Sexp::num(r.tested as u64)]),
    None => list(vec![sym("none"), sym(":tested"), Sexp::num(TESTS as u64)]),
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::Source;
  use crate::types::con;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  /// NIL is false where a Bool is wanted, the empty list or the constant
  /// constructor where a datatype is, and itself where a number is: a clause
  /// with NIL at a Nat is ill-typed (a field of a call of the other
  /// constructor, `(CAR none)` simplified) and is not shown as `false`.
  #[test]
  fn nil_decodes_by_the_type_wanted() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem("(defun f ((n Nat)) Nat n)".into())).unwrap();
    let lg = Logic::new(&prog).unwrap();
    let mut names = Names::new(&prog, &lg);
    names.var("v_ns", "ns".into(), con("List", vec![con("Nat", vec![])]));
    names.var("v_bs", "bs".into(), con("List", vec![con("Bool", vec![])]));
    names.var("v_m", "m".into(), con("Maybe", vec![con("Nat", vec![])]));
    names.var("v_n", "n".into(), con("Nat", vec![]));
    let dec = |s: &str| names.decode(&crate::syntax::read(s, "t").unwrap()[0], &HashMap::new()).to_string();
    assert_eq!(dec("(EQUAL v_ns (CONS NIL NIL))"), "(= ns (cons NIL nil))");
    assert_eq!(dec("(EQUAL v_bs (CONS NIL NIL))"), "(= bs (cons false nil))");
    assert_eq!(dec("(EQUAL v_m (CONS NIL NIL))"), "(= m (some NIL))");
    assert_eq!(dec("(EQUAL v_n NIL)"), "(= n NIL)");
    assert_eq!(dec("(EQUAL v_m NIL)"), "(= m none)");
  }
}
