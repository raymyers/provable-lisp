//! The evaluator: runs core terms.
//!
//! Values are numbers (`Nat`, `Int`), booleans, strings and constructor
//! values. Canon is first order, so functions are never values: function and
//! interface parameters are bound in a separate template environment.

use crate::elab::{Expr, ExprK, Pat, Prim, Program, Targ};
use crate::syntax::{CanonError, Result, Sexp, Sym};
use crate::types::Ty;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
  Num(BigInt),
  Bool(bool),
  Str(Rc<str>),
  Ctor(Sym, Rc<[Value]>),
}

impl Value {
  pub fn unit() -> Value { Value::Ctor("unit".into(), Rc::new([])) }
  pub fn as_bool(&self) -> bool { matches!(self, Value::Bool(true)) }
}

/// A function given for a function parameter: a table from arguments to
/// results, filled as it is called (testing's random functions).
pub type Native<'p> = Rc<dyn Fn(&[Value]) -> Value + 'p>;

/// What a function or interface parameter is bound to.
#[derive(Clone)]
pub enum Closure<'p> {
  Def(Sym),
  Lam { params: &'p [Sym], body: &'p Expr, env: Env, tenv: TEnv<'p> },
  Impl(Sym),
  Native(Native<'p>),
}

pub type Env = Rc<Vec<(Sym, Value)>>;
pub type TEnv<'p> = Rc<Vec<(Sym, Closure<'p>)>>;

fn lookup<'a, T>(env: &'a [(Sym, T)], n: &str) -> Option<&'a T> { env.iter().rev().find(|(m, _)| &**m == n).map(|(_, v)| v) }

fn bind(env: &Env, n: Sym, v: Value) -> Env {
  let mut e = (**env).clone();
  e.push((n, v));
  Rc::new(e)
}

/// The limit on nested calls, so that deep recursion is an error and not a
/// crash of the process.
pub const MAX_DEPTH: usize = 20_000;

pub struct Interp<'p> {
  pub prog: &'p Program,
  pub fuel: u64,
  depth: usize,
  /// The deepest recursion allowed (the tester's is lower than [`MAX_DEPTH`]).
  pub max_depth: usize,
  pub out: RefCell<Box<dyn FnMut(&str) + 'p>>,
  /// Replacement bodies for defs (the audit's mutants and random functions).
  pub overrides: Vec<(Sym, Override<'p>)>,
}

#[derive(Clone)]
pub enum Override<'p> {
  Body(&'p Expr),
  Native(Native<'p>),
}

impl<'p> Interp<'p> {
  pub fn new(prog: &'p Program) -> Interp<'p> {
    Interp { prog, fuel: 100_000_000, depth: 0, max_depth: MAX_DEPTH, out: RefCell::new(Box::new(|s| print!("{s}"))), overrides: vec![] }
  }
  pub fn quiet(prog: &'p Program) -> Interp<'p> {
    let mut i = Interp::new(prog);
    i.out = RefCell::new(Box::new(|_| {}));
    i
  }

  pub fn call(&mut self, name: &str, args: Vec<Value>, targs: Vec<(Sym, Closure<'p>)>) -> Result<Value> {
    if let Some((_, o)) = self.overrides.iter().rev().find(|(n, _)| &**n == name) {
      match o.clone() {
        Override::Native(f) => return Ok(f(&args)),
        Override::Body(b) => return self.call_body(name, b, args, targs),
      }
    }
    let Some(d) = self.prog.defs.get(name) else { return Err(CanonError::new(name, "E017", format!("{name} is not defined"))) };
    let Some(body) = &d.body else { return Err(CanonError::new(name, "E017", format!("{name} has no definition"))) };
    self.call_body(name, body, args, targs)
  }

  fn call_body(&mut self, name: &str, body: &'p Expr, args: Vec<Value>, targs: Vec<(Sym, Closure<'p>)>) -> Result<Value> {
    let d = &self.prog.defs[name];
    let mut env = vec![];
    let mut vi = args.into_iter();
    for p in &d.params {
      if !p.ty.is_template() {
        env.push((p.name.clone(), vi.next().expect("argument count")));
      }
    }
    self.depth += 1;
    if self.depth > self.max_depth {
      self.depth -= 1;
      return Err(CanonError::new("eval", "E018", "evaluation recursed too deeply"));
    }
    let r = self.ev(body, &Rc::new(env), &Rc::new(targs));
    self.depth -= 1;
    r
  }

  fn closure(&self, t: &'p Targ, env: &Env, tenv: &TEnv<'p>) -> Closure<'p> {
    match t {
      Targ::Def(n) => Closure::Def(n.clone()),
      Targ::Lam { params, body, .. } => Closure::Lam { params, body, env: env.clone(), tenv: tenv.clone() },
      Targ::TParam(n) | Targ::IParam(n) => lookup(tenv, n).cloned().expect("template parameter in scope"),
      Targ::Impl(n) => Closure::Impl(n.clone()),
    }
  }

  fn apply(&mut self, f: &Closure<'p>, args: Vec<Value>) -> Result<Value> {
    match f {
      Closure::Def(n) => self.call(n, args, vec![]),
      Closure::Native(f) => Ok(f(&args)),
      Closure::Lam { params, body, env, tenv } => {
        let mut e = (**env).clone();
        e.extend(params.iter().cloned().zip(args));
        self.ev(body, &Rc::new(e), tenv)
      }
      Closure::Impl(n) => Err(CanonError::new("eval", "E017", format!("{n} is an impl, not a function"))),
    }
  }

  pub fn ev(&mut self, e: &'p Expr, env: &Env, tenv: &TEnv<'p>) -> Result<Value> {
    if self.fuel == 0 {
      return Err(CanonError::new("eval", "E018", "evaluation ran out of steps"));
    }
    self.fuel -= 1;
    Ok(match &e.k {
      ExprK::Num(n) => Value::Num(n.clone()),
      ExprK::Bool(b) => Value::Bool(*b),
      ExprK::Str(s) => Value::Str(s.clone()),
      ExprK::Var(n) => match lookup(env, n) {
        Some(v) => v.clone(),
        None => return Err(CanonError::new("eval", "E002", format!("{n} has no value"))),
      },
      ExprK::Ctor { name, args } => {
        let vs = args.iter().map(|y| self.ev(y, env, tenv)).collect::<Result<Vec<_>>>()?;
        Value::Ctor(name.clone(), vs.into())
      }
      ExprK::If(c, a, b) => {
        if self.ev(c, env, tenv)?.as_bool() {
          self.ev(a, env, tenv)?
        } else {
          self.ev(b, env, tenv)?
        }
      }
      ExprK::Let { name, value, body } => {
        let v = self.ev(value, env, tenv)?;
        self.ev(body, &bind(env, name.clone(), v), tenv)?
      }
      ExprK::Match { scrut, clauses } => {
        let v = self.ev(scrut, env, tenv)?;
        for cl in clauses {
          let mut b = (**env).clone();
          if bind_pat(&cl.pat, &v, &mut b) {
            return self.ev(&cl.body, &Rc::new(b), tenv);
          }
        }
        return Err(CanonError::new("eval", "E004", "no case of a match applies"));
      }
      ExprK::Call { name, targs, args } => {
        let d = &self.prog.defs[name];
        let mut tb = vec![];
        let mut ti = targs.iter();
        for p in &d.params {
          if p.ty.is_template() {
            let t = ti.next().expect("template argument");
            tb.push((p.name.clone(), self.closure(t, env, tenv)));
          }
        }
        let vs = args.iter().map(|y| self.ev(y, env, tenv)).collect::<Result<Vec<_>>>()?;
        self.call(name, vs, tb)?
      }
      ExprK::TCall { param, args } => {
        let f = lookup(tenv, param).cloned().expect("function parameter in scope");
        let vs = args.iter().map(|y| self.ev(y, env, tenv)).collect::<Result<Vec<_>>>()?;
        self.apply(&f, vs)?
      }
      ExprK::ICall { param, method, args, .. } => {
        let imp = match lookup(tenv, param) {
          Some(Closure::Impl(n)) => n.clone(),
          _ => return Err(CanonError::new("eval", "E017", format!("{param}.{method} has no impl here"))),
        };
        let vs = args.iter().map(|y| self.ev(y, env, tenv)).collect::<Result<Vec<_>>>()?;
        self.call(&format!("{imp}.{method}"), vs, vec![])?
      }
      ExprK::Prim { op, args, .. } => self.prim(*op, args, &e.ty, env, tenv)?,
    })
  }

  fn prim(&mut self, op: Prim, args: &'p [Expr], ty: &Ty, env: &Env, tenv: &TEnv<'p>) -> Result<Value> {
    match op {
      Prim::And => return Ok(Value::Bool(self.ev(&args[0], env, tenv)?.as_bool() && self.ev(&args[1], env, tenv)?.as_bool())),
      Prim::Or => return Ok(Value::Bool(self.ev(&args[0], env, tenv)?.as_bool() || self.ev(&args[1], env, tenv)?.as_bool())),
      Prim::Implies => return Ok(Value::Bool(!self.ev(&args[0], env, tenv)?.as_bool() || self.ev(&args[1], env, tenv)?.as_bool())),
      _ => {}
    }
    let a = args.iter().map(|y| self.ev(y, env, tenv)).collect::<Result<Vec<_>>>()?;
    let num = |k: usize| match &a[k] {
      Value::Num(n) => n.clone(),
      _ => BigInt::zero(),
    };
    let nat = ty.is_con("Nat");
    // (arithmetic costs steps by the size of its numbers, in 64-bit words, so
    // that the fuel bounds the time a run takes: a multiplication of two
    // huge numbers is not one step. A test case whose numbers explode runs
    // out of steps instead of stalling the tester.)
    let words = |k: usize| match a.get(k) {
      Some(Value::Num(n)) => n.bits() / 64,
      _ => 0,
    };
    let cost = match op {
      Prim::Mul => words(0).saturating_mul(words(1)),
      Prim::Div | Prim::Mod => words(0).saturating_mul(words(1).max(1)),
      Prim::Add | Prim::Sub | Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge | Prim::Eq => words(0).max(words(1)),
      _ => 0,
    };
    if cost > 0 {
      if cost >= self.fuel {
        self.fuel = 0;
        return Err(CanonError::new("eval", "E018", "evaluation ran out of steps (arithmetic on very large numbers)"));
      }
      self.fuel -= cost;
    }
    Ok(match op {
      Prim::Not => Value::Bool(!a[0].as_bool()),
      Prim::Eq => Value::Bool(a[0] == a[1]),
      Prim::Add => Value::Num(num(0) + num(1)),
      Prim::Mul => Value::Num(num(0) * num(1)),
      Prim::Sub => {
        let r = num(0) - num(1);
        Value::Num(if nat && r.is_negative() { BigInt::zero() } else { r })
      }
      Prim::Div => {
        let (x, y) = (num(0), num(1));
        Value::Num(if y.is_zero() { y } else { x.div_floor(&y) })
      }
      Prim::Mod => {
        let (x, y) = (num(0), num(1));
        Value::Num(if y.is_zero() { x } else { x.mod_floor(&y) })
      }
      Prim::Lt => Value::Bool(num(0) < num(1)),
      Prim::Le => Value::Bool(num(0) <= num(1)),
      Prim::Gt => Value::Bool(num(0) > num(1)),
      Prim::Ge => Value::Bool(num(0) >= num(1)),
      Prim::Default => match &a[0] {
        Value::Ctor(c, xs) if &**c == "some" => xs[0].clone(),
        _ => a[1].clone(),
      },
      Prim::Size => Value::Num(size(&a[0])),
      Prim::Print => {
        let s = match &a[0] {
          Value::Str(s) => s.to_string(),
          v => show_value(v),
        };
        (self.out.borrow_mut())(&format!("{s}\n"));
        Value::unit()
      }
      Prim::And | Prim::Or | Prim::Implies => unreachable!(),
    })
  }
}

fn bind_pat(p: &Pat, v: &Value, env: &mut Vec<(Sym, Value)>) -> bool {
  match p {
    Pat::Wild(_) => true,
    Pat::Var(n, _) => {
      env.push((n.clone(), v.clone()));
      true
    }
    Pat::Ctor(c, args, _) => match v {
      Value::Ctor(d, xs) if d == c => args.iter().zip(xs.iter()).all(|(q, x)| bind_pat(q, x, env)),
      _ => false,
    },
  }
}

/// The built-in size: the number of constructors (numbers, Bools and strings count 0).
pub fn size(v: &Value) -> BigInt {
  match v {
    Value::Ctor(_, xs) => xs.iter().fold(BigInt::from(1), |s, x| s + size(x)),
    _ => BigInt::zero(),
  }
}

/// A value as Canon source: lists as `(list ...)`.
pub fn value_sexp(v: &Value) -> Sexp {
  match v {
    Value::Num(n) => Sexp::Num(n.clone()),
    Value::Bool(b) => Sexp::sym(if *b { "true" } else { "false" }),
    Value::Str(s) => Sexp::Str(s.clone()),
    Value::Ctor(c, _) if &**c == "cons" || &**c == "nil" => {
      let mut items = vec![];
      let mut cur = v;
      while let Value::Ctor(c, xs) = cur {
        if &**c != "cons" {
          break;
        }
        items.push(value_sexp(&xs[0]));
        cur = &xs[1];
      }
      if items.is_empty() {
        Sexp::sym("nil")
      } else {
        let mut l = vec![Sexp::sym("list")];
        l.extend(items);
        Sexp::list(l)
      }
    }
    Value::Ctor(c, xs) if xs.is_empty() => Sexp::Sym(c.clone()),
    Value::Ctor(c, xs) => {
      let mut l = vec![Sexp::Sym(c.clone())];
      l.extend(xs.iter().map(value_sexp));
      Sexp::list(l)
    }
  }
}

pub fn show_value(v: &Value) -> String { value_sexp(v).to_string() }
