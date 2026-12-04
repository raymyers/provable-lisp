//! The encoding of Provable Lisp into the base theory's logic (ACL2 objects, `acl2.mm0`).
//!
//! - **Numbers** are ACL2 integers, written as the paper's numerals:
//!   `'0` is `ZERO`, `'1` is `ONE`, `'(n+1)` is `(BINARY_PLUS ONE 'n)`, and
//!   `'-n` is `(UNARY_MINUS 'n)`.
//! - **Bool** is `T` and `NIL`.
//! - **Constructors** of a type with one nullary and one other constructor
//!   (as `List`) are `NIL` and conses of the fields: one field `f` is
//!   `(CONS f NIL)`, more are `(CONS f1 (CONS .. fn))`. Other constructors are
//!   tagged: a symbol for a nullary one, `(CONS 'tag (CONS f1 .. NIL))` else.
//! - **Tags** are ACL2 symbols, each a named definition `Q_<name>` so that
//!   statements stay readable.
//! - **Defs** are MM0 definitions (`c_<name>`); recursive ones are built with
//!   well-founded recursion (`wfrec`), and their defining equation is proved.
//!
//! See `PORT.md` for what is ported so far.

use crate::elab::{Def, Expr, ExprK, Param, Pat, Prim, Program};
use crate::kernel::{Ctx, Env, KResult, KernelError, Node, VarInfo, E};
use crate::syntax::Sym;
use crate::types::Ty;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use std::collections::HashMap;

fn kerr<T>(msg: impl Into<String>) -> KResult<T> { Err(KernelError(msg.into())) }

/// An MM0 identifier for a Provable Lisp name: letters, digits and `_`, other characters as `_xx_`.
pub fn mangle(s: &str) -> String {
  let mut out = String::new();
  for c in s.chars() {
    if c.is_ascii_alphanumeric() || c == '_' {
      out.push(c);
    } else if c == '-' {
      out.push('_');
    } else {
      out.push_str(&format!("_{:x}_", c as u32));
    }
  }
  out
}

/// The MM0 name of a string literal's definition: `S_` and the string,
/// letters and digits as they are, any other character as `_xx_` (its code
/// in hex), so that different strings have different names.
pub fn lit_name(s: &str) -> String {
  let mut out = String::from("S_");
  for c in s.chars() {
    if c.is_ascii_alphanumeric() {
      out.push(c);
    } else {
      out.push_str(&format!("_{:x}_", c as u32));
    }
  }
  out
}

/// The string whose literal's definition has this MM0 name ([`lit_name`]).
pub fn lit_of_name(n: &str) -> Option<String> {
  let mut rest = n.strip_prefix("S_")?;
  let mut out = String::new();
  while let Some(c) = rest.chars().next() {
    if c == '_' {
      let end = rest[1..].find('_')? + 1;
      out.push(char::from_u32(u32::from_str_radix(&rest[1..end], 16).ok()?)?);
      rest = &rest[end + 1..];
    } else {
      out.push(c);
      rest = &rest[c.len_utf8()..];
    }
  }
  Some(out)
}

/// Is this MM0 name a string literal's definition ([`lit_name`])?
pub fn is_lit_name(n: &str) -> bool { n.starts_with("S_") }

/// How a datatype's values are represented.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
  /// Two constructors, one nullary: `NIL` and conses of the other's fields.
  NilCons,
  /// Tags.
  Tagged,
}

/// A def as admitted in the logic.
#[derive(Clone, Debug)]
pub struct DefInfo {
  /// The MM0 term.
  pub term: u32,
  pub recursive: bool,
}

/// The logic of a Provable Lisp program: the base theory, grown by the program's
/// tags and definitions.
pub struct Logic<'p> {
  pub prog: &'p Program,
  pub env: Env,
  /// Everything else this logic builds (cloned for the incremental
  /// checker's marks, `gate::Stepper`).
  pub st: LogicState,
}

/// The tables a [`Logic`] grows besides its `Env`: owned, so that a clone of
/// it is a complete snapshot (the incremental checker, `gate::Stepper`).
#[derive(Clone, Default)]
pub struct LogicState {
  tags: HashMap<String, u32>,
  /// String literals, each a definition `S_<name>` (by the string).
  lits: HashMap<String, u32>,
  pub defs: HashMap<Sym, DefInfo>,
  /// The measured argument of each recursive def (by MM0 term).
  pub measured: HashMap<u32, usize>,
  /// The binder of function terms (`\ w, ..`) in a theorem's context: one of
  /// its bound variables, as a statement has no dummies (by context id).
  pub lam_var: Option<(u64, E)>,
  /// The binders of function terms nested in another (`(fn (x) .. (fn (y) ..))`),
  /// by depth from 1, in the context of `lam_var` (a statement's bound
  /// variables `w1`, `w2` ..; [`Logic::lam_binder`]).
  pub lam_more: Vec<E>,
  /// The nesting depth of the function term being built.
  lam_depth: usize,
  /// Outside `lam_var`'s context (a def's body): the dummies binding
  /// function terms, by depth (one per depth, so that building a term again
  /// gives the same term), with the context's id.
  lam_dummies: Option<(u64, Vec<E>)>,
  /// In an impl's obligation: the impl, whose methods `$self.m` call directly.
  pub self_impl: Option<Sym>,
  /// While a recursive def with function or interface parameters is admitted: their keys.
  rec_keys: Vec<Sym>,
  /// The type predicates built: their types and terms.
  pub pred_types: Vec<(Ty, u32)>,
  /// The number of leading function arguments of each def (by MM0 term).
  pub nfun: HashMap<u32, usize>,
  /// The order of each recursive def admitted by a lexicographic measure (by MM0 term).
  pub lex: HashMap<u32, Vec<usize>>,
  /// Each recursive def admitted by its own `:measure`: the measure (with its obligation theorems).
  pub explicit: HashMap<u32, Measure>,
  /// Type predicates by type key (None: every value has the type, or none can be built).
  preds: HashMap<String, Option<u32>>,
  /// The types whose predicates are being built.
  building: Vec<String>,
  /// Size functions by type key: the term and, for a type of a group nested
  /// through each other (Sexp and (List Sexp)), its selector (None: always 0).
  sizes: HashMap<String, Option<(u32, Option<usize>)>>,
  /// Nat division and remainder, once admitted (by the prover).
  pub divs: HashMap<bool, u32>,
  /// While translating a recursive def's body: its name, and how a recursive call is written.
  self_call: Option<(Sym, SelfCall)>,
  /// While translating the bodies of a mutual group into its flag function:
  /// how a call of a member is written (`Logic::admit_group`).
  group_call: Option<GroupCall>,
  /// The members of each mutual group (by MM0 term): each member to all of them, in order.
  pub groups: HashMap<u32, Vec<u32>>,
  /// Calls of recursive defs with function parameters at known functions
  /// (defs or lambdas) met while building terms, for their type lemmas at
  /// that instance (`typing::fun_instance_rules`); each once, by key.
  pub fun_calls: Vec<FunCall>,
  pub fun_calls_seen: std::collections::HashSet<String>,
}

/// A call of a recursive def with function parameters at known functions:
/// the def, its template arguments, its value arguments' types and its type.
#[derive(Clone)]
pub struct FunCall {
  pub name: Sym,
  pub targs: Vec<crate::elab::Targ>,
  pub arg_tys: Vec<Ty>,
  pub ty: Ty,
}

/// A call of a member of a mutual group, inside the group's flag function
/// `m_<f>`: `m_<f> s1 .. s(n-1) m r1 .. rw`, where the selectors `s` are `T`
/// for the member called and `NIL` for the others (all `NIL` for the last
/// member), `m` is the argument the member recurses on, and the `r`s are its
/// other arguments in order, padded with `NIL`.
#[derive(Clone)]
struct GroupCall {
  names: Vec<Sym>,
  /// Each member's measured argument.
  ks: Vec<usize>,
  width: usize,
  /// Once the members are defined: their terms (a call is then the member's own).
  terms: Option<Vec<u32>>,
}

/// A member of a group of definitions admitted together ([`Logic::admit_flag_group`]).
#[derive(Clone)]
pub struct Member<'a> {
  /// Its MM0 name.
  pub mname: String,
  pub params: Vec<Sym>,
  pub body: Body<'a>,
  /// For a group admitted by its members' own measures: the parameters'
  /// types, each fixed by its type in the body (`(IF (p v) v d)`, as a def
  /// with `:measure`); empty otherwise.
  pub tys: Vec<Ty>,
}

/// The body of a recursive definition: Provable Lisp source, or built directly (type predicates).
#[derive(Clone)]
pub enum Body<'a> {
  Provable(&'a Expr),
  /// Builds the body from the parameters' expressions; recursive calls through [`Logic::call_self`].
  Built(std::rc::Rc<dyn Fn(&mut Logic<'_>, &mut Ctx, &[E]) -> KResult<E> + 'a>),
}

/// How a recursive def is shown to terminate.
#[derive(Clone, Debug)]
pub enum Measure {
  /// Argument k shrinks: a CAR/CDR chain of it under a test that it is a cons.
  Count(usize),
  /// `ACL2_COUNT (nfix arg_k)` decreases at every call, Nat parameters fixed
  /// (`nfix`) in the body: the theorems `thms` (statements from
  /// [`Logic::measure_obligations`]) prove it.
  Nat { k: usize, thms: Vec<u32> },
  /// The arguments' sizes in this order, compared lexicographically: the
  /// ordinal `(CONS (CONS .. (CONS 1 c1) ..) cn)`; at every call some argument
  /// shrinks (a CAR/CDR chain under a test) and those before it are the same.
  Lex(Vec<usize>),
  /// The def's own `:measure e`: `ACL2_COUNT (nfix e)` decreases at every
  /// call, every parameter fixed by its type in the body (`(IF (p v) v d)`),
  /// the theorems `thms` proving it.
  Expr { def: Sym, thms: Vec<u32> },
  /// A mutual group's flag function, its members with their own `:measure`s
  /// (`defs`): `ACL2_COUNT (nfix (IF s1 e1 (IF s2 e2 .. en)))`, the measure
  /// of the member the selectors choose, at its parameters fixed by type;
  /// the theorems `thms` proving it decreases at every call.
  Group { defs: Vec<Sym>, thms: Vec<u32> },
}

impl Measure {
  fn k(&self) -> usize {
    match self {
      Measure::Count(k) | Measure::Nat { k, .. } => *k,
      Measure::Lex(o) => o[0],
      Measure::Expr { .. } | Measure::Group { .. } => 0,
    }
  }
  fn fixed(&self) -> bool { matches!(self, Measure::Nat { .. } | Measure::Expr { .. } | Measure::Group { .. }) }
}

/// How a recursive call is written while the def is being built.
#[derive(Clone)]
enum SelfCall {
  /// `f @ (tuple of the arguments)`, for a function `f` (a variable or the `_fn` term)
  App(E),
  /// The def itself, applied to its function parameters and the arguments.
  Term(u32, Vec<E>),
}

/// Variables in scope during translation: Provable Lisp names to logic expressions.
pub type Scope = Vec<(Sym, E)>;

fn lookup(sc: &Scope, n: &str) -> Option<E> { sc.iter().rev().find(|(m, _)| &**m == n).map(|(_, e)| *e) }

impl<'p> Logic<'p> {
  pub fn new(prog: &'p Program) -> KResult<Logic<'p>> {
    Ok(Logic { prog, env: Env::base()?, st: LogicState::default() })
  }

  pub fn obj(&self) -> u8 { self.env.sort_id("obj") }

  pub fn shape(&self, tname: &str) -> Shape {
    if tname == "List" {
      return Shape::NilCons;
    }
    let d = &self.prog.types[tname];
    let nullary = d.ctors.iter().filter(|c| self.prog.ctors[*c].fields.is_empty()).count();
    if d.ctors.len() == 2 && nullary == 1 { Shape::NilCons } else { Shape::Tagged }
  }

  // -------------------------------------------------------------------------
  // constants

  /// The numeral for `n`.
  pub fn num(&self, cx: &mut Ctx, n: &BigInt) -> KResult<E> {
    let env = &self.env;
    if n.is_negative() {
      let m = self.num(cx, &-n)?;
      return cx.app_n(env, "UNARY_MINUS", &[m]);
    }
    if n.is_zero() {
      return cx.app_n(env, "ZERO", &[]);
    }
    let Some(k) = n.to_u64().filter(|&k| k <= 1 << 20) else { return kerr(format!("the numeral {n} is too large for the logic's unary numerals")) };
    let one = cx.app_n(env, "ONE", &[])?;
    let mut e = one;
    for _ in 1..k {
      e = cx.app_n(env, "BINARY_PLUS", &[one, e])?;
    }
    Ok(e)
  }

  /// `T` or `NIL`.
  pub fn bool(&self, cx: &mut Ctx, b: bool) -> KResult<E> { cx.app_n(&self.env, if b { "T" } else { "NIL" }, &[]) }

  /// The tag symbol of a constructor, as its definition `Q_<name>`.
  pub fn tag(&mut self, cx: &mut Ctx, ctor: &str) -> KResult<E> {
    let name = format!("K-{ctor}").to_uppercase();
    let id = match self.st.tags.get(&name) {
      Some(&id) => id,
      None => {
        let mut c0 = Ctx::new(&self.env, vec![]);
        let env = &self.env;
        let mut chars = c0.app_n(env, "NIL", &[])?;
        for ch in name.chars().rev() {
          let code = ch as u32;
          if code > 255 {
            return kerr(format!("constructor {ctor}: character {ch} is not in the logic's character set"));
          }
          let n = self.num(&mut c0, &BigInt::from(code))?;
          let cc = c0.app_n(&self.env, "CODE_CHAR", &[n])?;
          chars = c0.app_n(&self.env, "CONS", &[cc, chars])?;
        }
        let s = c0.app_n(&self.env, "STR", &[chars])?;
        let w = c0.app_n(&self.env, "W_ACL2", &[])?;
        let sym = c0.app_n(&self.env, "INTERN_IN_PACKAGE_OF_SYMBOL", &[s, w])?;
        let id = self.env.add_def(&format!("Q_{}", mangle(&name)), &mut c0, sym, false)?;
        self.st.tags.insert(name, id);
        id
      }
    };
    cx.app(&self.env, id, &[])
  }

  /// A string literal: its definition `S_<name>`, the string `STR` of its
  /// characters, each `CODE_CHAR` of its code (as the base theory's `s_STRING`,
  /// with Provable Lisp's numerals). Built once per program. Only codes 0 to 255 are
  /// characters in the logic.
  pub fn str_lit(&mut self, cx: &mut Ctx, s: &str) -> KResult<E> {
    let id = match self.st.lits.get(s) {
      Some(&id) => id,
      None => {
        if let Some(ch) = s.chars().find(|&c| c as u32 > 255) {
          return kerr(format!(
            "the string {}: its character {ch:?} (code {}) is not in the logic, whose characters have codes 0 to 255",
            crate::syntax::json_string(s),
            ch as u32
          ));
        }
        let mut c0 = Ctx::new(&self.env, vec![]);
        let mut chars = c0.app_n(&self.env, "NIL", &[])?;
        for ch in s.chars().rev() {
          let n = self.num(&mut c0, &BigInt::from(ch as u32))?;
          let cc = c0.app_n(&self.env, "CODE_CHAR", &[n])?;
          chars = c0.app_n(&self.env, "CONS", &[cc, chars])?;
        }
        let v = c0.app_n(&self.env, "STR", &[chars])?;
        let id = self.env.add_def(&lit_name(s), &mut c0, v, false)?;
        self.st.lits.insert(s.to_string(), id);
        id
      }
    };
    cx.app(&self.env, id, &[])
  }

  // -------------------------------------------------------------------------
  // constructors and patterns

  pub fn ctor_term(&mut self, cx: &mut Ctx, cname: &str, args: &[E]) -> KResult<E> {
    let c = &self.prog.ctors[cname];
    match self.shape(&c.ty_name.clone()) {
      Shape::NilCons => {
        if args.is_empty() {
          return self.bool(cx, false);
        }
        let nil = self.bool(cx, false)?;
        if args.len() == 1 {
          return cx.app_n(&self.env, "CONS", &[args[0], nil]);
        }
        let mut e = *args.last().unwrap();
        for &a in args[..args.len() - 1].iter().rev() {
          e = cx.app_n(&self.env, "CONS", &[a, e])?;
        }
        Ok(e)
      }
      Shape::Tagged => {
        let t = self.tag(cx, cname)?;
        if args.is_empty() {
          return Ok(t);
        }
        let mut e = self.bool(cx, false)?;
        for &a in args.iter().rev() {
          e = cx.app_n(&self.env, "CONS", &[a, e])?;
        }
        cx.app_n(&self.env, "CONS", &[t, e])
      }
    }
  }

  /// The test that `x` was built by constructor `cname`.
  pub fn ctor_test(&mut self, cx: &mut Ctx, cname: &str, x: E) -> KResult<E> {
    let c = self.prog.ctors[cname].clone();
    let env_consp = |s: &Self, cx: &mut Ctx| cx.app_n(&s.env, "CONSP", &[x]);
    match self.shape(&c.ty_name) {
      Shape::NilCons => {
        let p = env_consp(self, cx)?;
        if c.fields.is_empty() { cx.app_n(&self.env, "NOT", &[p]) } else { Ok(p) }
      }
      Shape::Tagged => {
        let t = self.tag(cx, cname)?;
        if c.fields.is_empty() {
          return cx.app_n(&self.env, "EQUAL", &[x, t]);
        }
        let p = env_consp(self, cx)?;
        let car = cx.app_n(&self.env, "CAR", &[x])?;
        let eq = cx.app_n(&self.env, "EQUAL", &[car, t])?;
        let nil = self.bool(cx, false)?;
        cx.app_n(&self.env, "IF", &[p, eq, nil])
      }
    }
  }

  /// Field `k` of a value built by constructor `cname`.
  pub fn field(&self, cx: &mut Ctx, cname: &str, k: usize, x: E) -> KResult<E> {
    let c = &self.prog.ctors[cname];
    let n = c.fields.len();
    let cdrs = |cx: &mut Ctx, m: usize, mut y: E| -> KResult<E> {
      for _ in 0..m {
        y = cx.app_n(&self.env, "CDR", &[y])?;
      }
      Ok(y)
    };
    match self.shape(&c.ty_name) {
      Shape::NilCons => {
        if n == 1 {
          cx.app_n(&self.env, "CAR", &[x])
        } else if k < n - 1 {
          let y = cdrs(cx, k, x)?;
          cx.app_n(&self.env, "CAR", &[y])
        } else {
          cdrs(cx, n - 1, x)
        }
      }
      Shape::Tagged => {
        let y = cdrs(cx, k + 1, x)?;
        cx.app_n(&self.env, "CAR", &[y])
      }
    }
  }

  /// The test of a pattern against `x`, binding its variables.
  pub fn pat_test(&mut self, cx: &mut Ctx, p: &Pat, x: E, binds: &mut Scope, known: &mut Vec<(E, Sym)>) -> KResult<Option<E>> {
    match p {
      Pat::Wild(_) => Ok(None),
      Pat::Var(n, _) => {
        binds.push((n.clone(), x));
        Ok(None)
      }
      Pat::Ctor(c, args, _) => {
        let mut tests = vec![self.ctor_test(cx, c, x)?];
        if !args.is_empty() {
          known.push((x, c.clone()));
        }
        for (k, q) in args.iter().enumerate() {
          let f = self.field(cx, c, k, x)?;
          if let Some(t) = self.pat_test(cx, q, f, binds, known)? {
            tests.push(t);
          }
        }
        let mut t = tests.pop().unwrap();
        let nil = self.bool(cx, false)?;
        while let Some(u) = tests.pop() {
          t = cx.app_n(&self.env, "IF", &[u, t, nil])?;
        }
        Ok(Some(t))
      }
    }
  }

  // -------------------------------------------------------------------------
  // terms

  /// Translate a core expression. `known` lists the values a match has taken
  /// apart, with their constructors: rebuilding one from its fields is that value.
  pub fn term(&mut self, cx: &mut Ctx, e: &Expr, sc: &Scope, known: &[(E, Sym)]) -> KResult<E> {
    match &e.k {
      ExprK::Num(n) => self.num(cx, n),
      ExprK::Bool(b) => self.bool(cx, *b),
      ExprK::Str(s) => self.str_lit(cx, s),
      ExprK::Var(n) => lookup(sc, n).ok_or_else(|| KernelError(format!("unbound variable {n}"))),
      ExprK::Ctor { name, args } => {
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        // a value rebuilt from its own fields is the value
        for (y, c) in known {
          if c == name && !xs.is_empty() {
            let mut same = true;
            for (k, &a) in xs.iter().enumerate() {
              if self.field(cx, c, k, *y)? != a {
                same = false;
                break;
              }
            }
            if same {
              return Ok(*y);
            }
          }
        }
        self.ctor_term(cx, name, &xs)
      }
      ExprK::If(c, a, b) => {
        let (c, a, b) = (self.term(cx, c, sc, known)?, self.term(cx, a, sc, known)?, self.term(cx, b, sc, known)?);
        cx.app_n(&self.env, "IF", &[c, a, b])
      }
      ExprK::Let { name, value, body } => {
        let v = self.term(cx, value, sc, known)?;
        let mut sc2 = sc.clone();
        sc2.push((name.clone(), v));
        self.term(cx, body, &sc2, known)
      }
      ExprK::Match { scrut, clauses } => {
        let s = self.term(cx, scrut, sc, known)?;
        self.match_term(cx, s, clauses, 0, sc, known)
      }
      ExprK::Prim { op: Prim::Size, args, .. } => {
        let x = self.term(cx, &args[0], sc, known)?;
        let t = args[0].ty.clone();
        match self.size_of(cx, &t, x)? {
          Some(e) => Ok(e),
          None => cx.app_n(&self.env, "ZERO", &[]),
        }
      }
      ExprK::Prim { op, args, nty } => {
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        let nat = nty.as_ref().unwrap_or(&e.ty).is_con("Nat");
        self.prim(cx, *op, &xs, nat)
      }
      ExprK::Call { name, targs, args } => {
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        if let Some(gc) = self.st.group_call.clone() {
          if let Some(j) = gc.names.iter().position(|n| n == name) {
            return self.call_member(cx, j, &xs);
          }
        }
        if let Some((sname, mode)) = self.st.self_call.clone() {
          if &sname == name {
            // (the same template arguments: the def's own parameters)
            let d: &'p Def = &self.prog.defs[name];
            for (k, ta) in targs.iter().enumerate() {
              let same = matches!(ta, crate::elab::Targ::TParam(n) | crate::elab::Targ::IParam(n) if Some(n) == d.templates.get(k));
              if !same {
                return kerr(format!("{name}: a recursive call with other function or interface arguments is not in the Rust logic yet"));
              }
            }
            return match mode {
              SelfCall::App(f) => {
                let t = self.tuple(cx, &xs)?;
                cx.app_n(&self.env, "app", &[f, t])
              }
              SelfCall::Term(id, funs) => {
                let all: Vec<E> = funs.iter().copied().chain(xs).collect();
                cx.app(&self.env, id, &all)
              }
            };
          }
        }
        let Some(info) = self.st.defs.get(name).cloned() else { return kerr(format!("{name} is not admitted")) };
        let d: &'p Def = &self.prog.defs[name];
        let mut funs = vec![];
        for (k, ta) in targs.iter().enumerate() {
          let pty = d.params.iter().find(|p| Some(&p.name) == d.templates.get(k)).map(|p| p.ty.clone()).ok_or_else(|| KernelError(format!("{name}: template argument {k}")))?;
          funs.extend(self.targ_funs(cx, ta, &pty, sc)?);
        }
        if info.recursive && !targs.is_empty() && d.group.is_empty() && targs.iter().all(|t| matches!(t, crate::elab::Targ::Def(_) | crate::elab::Targ::Lam { .. })) {
          let key = format!("{name}|{targs:?}|{:?}|{:?}", args.iter().map(|a| &a.ty).collect::<Vec<_>>(), e.ty);
          if self.st.fun_calls_seen.insert(key) {
            self.st.fun_calls.push(FunCall { name: name.clone(), targs: targs.clone(), arg_tys: args.iter().map(|a| a.ty.clone()).collect(), ty: e.ty.clone() });
          }
        }
        let all: Vec<E> = funs.into_iter().chain(xs).collect();
        cx.app(&self.env, info.term, &all)
      }
      ExprK::TCall { param, args } => {
        let f = lookup(sc, param).ok_or_else(|| KernelError(format!("unbound function parameter {param}")))?;
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        self.app_fun(cx, f, &xs)
      }
      ExprK::ICall { param, method, .. } if &**param == "$self" && self.st.self_impl.is_some() => {
        let ExprK::ICall { args, .. } = &e.k else { unreachable!() };
        let imp = self.st.self_impl.clone().unwrap();
        let Some((_, dn)) = self.prog.impls[&*imp].methods.iter().find(|(m, _)| m == method).cloned() else { return kerr(format!("{imp} does not implement {method}")) };
        let info = self.admit(&dn)?;
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        cx.app(&self.env, info.term, &xs)
      }
      ExprK::ICall { param, method, .. } => {
        let ExprK::ICall { args, .. } = &e.k else { unreachable!() };
        let k = format!("{param}.{method}");
        let f = lookup(sc, &k).ok_or_else(|| KernelError(format!("unbound method {k}")))?;
        let mut xs = vec![];
        for a in args {
          xs.push(self.term(cx, a, sc, known)?);
        }
        self.app_fun(cx, f, &xs)
      }
    }
  }

  fn match_term(&mut self, cx: &mut Ctx, s: E, clauses: &[crate::elab::Clause], i: usize, sc: &Scope, known: &[(E, Sym)]) -> KResult<E> {
    let cl = &clauses[i];
    let mut binds = sc.clone();
    let mut kn = known.to_vec();
    let test = self.pat_test(cx, &cl.pat, s, &mut binds, &mut kn)?;
    let body = self.term(cx, &cl.body, &binds, &kn)?;
    match test {
      Some(t) if i + 1 < clauses.len() => {
        let rest = self.match_term(cx, s, clauses, i + 1, sc, known)?;
        cx.app_n(&self.env, "IF", &[t, body, rest])
      }
      // the last case of a tagged type is tested too (NIL otherwise, which no
      // value of the type reaches): its recursive calls are then on the parts
      // of a cons, as termination needs
      Some(t) if matches!(&cl.pat, Pat::Ctor(c, args, _) if !args.is_empty() && self.shape(&self.prog.ctors[c].ty_name) == Shape::Tagged) => {
        let nil = self.bool(cx, false)?;
        cx.app_n(&self.env, "IF", &[t, body, nil])
      }
      _ => Ok(body),
    }
  }

  pub fn prim(&mut self, cx: &mut Ctx, op: Prim, a: &[E], nat: bool) -> KResult<E> {
    let env = &self.env;
    let ap = |cx: &mut Ctx, n: &str, xs: &[E]| cx.app_n(env, n, xs);
    let nil = ap(cx, "NIL", &[])?;
    let t = ap(cx, "T", &[])?;
    match op {
      Prim::And => ap(cx, "IF", &[a[0], a[1], nil]),
      Prim::Or => ap(cx, "IF", &[a[0], t, a[1]]),
      Prim::Not => ap(cx, "NOT", &[a[0]]),
      Prim::Implies => ap(cx, "IMPLIES", &[a[0], a[1]]),
      Prim::Eq => ap(cx, "EQUAL", &[a[0], a[1]]),
      Prim::Add => ap(cx, "BINARY_PLUS", &[a[0], a[1]]),
      Prim::Sub => {
        let neg = ap(cx, "UNARY_MINUS", &[a[1]])?;
        let d = ap(cx, "BINARY_PLUS", &[a[0], neg])?;
        if nat {
          let lt = ap(cx, "LT", &[a[0], a[1]])?;
          let z = ap(cx, "ZERO", &[])?;
          ap(cx, "IF", &[lt, z, d])
        } else {
          Ok(d)
        }
      }
      Prim::Mul => ap(cx, "BINARY_STAR", &[a[0], a[1]]),
      Prim::Lt => ap(cx, "LT", &[a[0], a[1]]),
      Prim::Gt => ap(cx, "LT", &[a[1], a[0]]),
      Prim::Le => {
        let l = ap(cx, "LT", &[a[1], a[0]])?;
        ap(cx, "NOT", &[l])
      }
      Prim::Ge => {
        let l = ap(cx, "LT", &[a[0], a[1]])?;
        ap(cx, "NOT", &[l])
      }
      Prim::Default => {
        let p = ap(cx, "CONSP", &[a[0]])?;
        let car = ap(cx, "CAR", &[a[0]])?;
        ap(cx, "IF", &[p, car, a[1]])
      }
      Prim::Div | Prim::Mod if nat => {
        let Some(&id) = self.st.divs.get(&(op == Prim::Div)) else { return kerr(format!("internal: {} is not admitted", op.name())) };
        cx.app(&self.env, id, &[a[0], a[1]])
      }
      Prim::Div | Prim::Mod => kerr(format!("{} on Int is not in the logic yet", op.name())),
      Prim::Size | Prim::Print => kerr(format!("{} is not in the Rust logic yet", op.name())),
    }
  }

  // -------------------------------------------------------------------------
  // size

  /// The built-in size of `x` at type `t`: the number of constructors
  /// (numbers, Bools and strings count 0); None when it is always 0.
  pub fn size_of(&mut self, cx: &mut Ctx, t: &Ty, x: E) -> KResult<Option<E>> {
    match self.size_fn(t)? {
      None => Ok(None),
      Some((id, None)) => Ok(Some(cx.app(&self.env, id, &[x])?)),
      Some((id, Some(i))) => {
        let n = self.num(cx, &BigInt::from(i))?;
        Ok(Some(cx.app(&self.env, id, &[n, x])?))
      }
    }
  }

  /// The size function at a type, `z_<key> x` (or `z_<key>_g i x` for a
  /// group of types nested through each other, as there is no mutual
  /// recursion), as the JS `sizeFn`.
  fn size_fn(&mut self, t: &Ty) -> KResult<Option<(u32, Option<usize>)>> {
    let Ty::Con(tname, _) = t else { return kerr("size at a type variable is not in the Rust logic yet") };
    if ["Nat", "Int", "Bool", "String", "Unit", "IO"].contains(&&**tname) {
      return Ok(None);
    }
    let key = Logic::type_key(t);
    if let Some(s) = self.st.sizes.get(&key) {
      return Ok(*s);
    }
    if self.prog.types.get(tname).is_none_or(|d| d.opaque) {
      return Ok(None);
    }
    let field_types = |lg: &Logic<'_>, u: &Ty| -> Vec<Ty> {
      let Ty::Con(un, ua) = u else { return vec![] };
      let du = &lg.prog.types[un];
      let m: HashMap<Sym, Ty> = du.params.iter().cloned().zip(ua.iter().cloned()).collect();
      du.ctors.iter().flat_map(|c| lg.prog.ctors[c].fields.iter().map(|f| crate::types::subst(&f.ty, &m)).collect::<Vec<_>>()).collect()
    };
    fn mentions(u: &Ty, key: &str) -> bool {
      match u {
        Ty::Con(_, a) => Logic::type_key(u) == key || a.iter().any(|x| mentions(x, key)),
        _ => false,
      }
    }
    // the group: the types nested through each other with t
    let group = self.type_group(t);
    let _ = mentions;
    let keys: Vec<String> = group.iter().map(Logic::type_key).collect();
    let multi = group.len() > 1;
    let name = if multi { format!("z_{}_g", mangle(&key)) } else { format!("z_{}", mangle(&key)) };
    let recursive = multi || field_types(self, t).iter().any(|f| Logic::type_key(f) == key);
    // (the size of a field of the group is a recursive call, of others their own function)
    let grp = group.clone();
    let keys2 = keys.clone();
    let build = move |lg: &mut Logic<'_>, cx: &mut Ctx, xs: &[E]| -> KResult<E> {
      let (sel, x) = if multi { (Some(xs[0]), xs[1]) } else { (None, xs[0]) };
      let one = cx.app_n(&lg.env, "ONE", &[])?;
      let mut bodies = vec![];
      for u in &grp {
        let Ty::Con(un, ua) = u else { unreachable!() };
        let du = lg.prog.types[un].clone();
        let m: HashMap<Sym, Ty> = du.params.iter().cloned().zip(ua.iter().cloned()).collect();
        let ctors: Vec<crate::elab::Ctor> = du.ctors.iter().map(|c| lg.prog.ctors[c].clone()).collect();
        let ctor_size = |lg: &mut Logic<'_>, cx: &mut Ctx, c: &crate::elab::Ctor| -> KResult<E> {
          let mut parts = vec![];
          for (k, f) in c.fields.iter().enumerate() {
            let ft = crate::types::subst(&f.ty, &m);
            let y = lg.field(cx, &c.name, k, x)?;
            let fk = Logic::type_key(&ft);
            if let Some(gi) = keys2.iter().position(|g| *g == fk) {
              let args = if multi { vec![lg.num(cx, &BigInt::from(gi))?, y] } else { vec![y] };
              parts.push(lg.call_self(cx, &args)?);
            } else if let Some(e) = lg.size_of(cx, &ft, y)? {
              parts.push(e);
            }
          }
          // (+ 1 parts..)
          let Some(mut sum) = parts.pop() else { return Ok(one) };
          while let Some(p) = parts.pop() {
            sum = cx.app_n(&lg.env, "BINARY_PLUS", &[p, sum])?;
          }
          cx.app_n(&lg.env, "BINARY_PLUS", &[one, sum])
        };
        let consp = cx.app_n(&lg.env, "CONSP", &[x])?;
        let body = match lg.shape(un) {
          Shape::NilCons => {
            let c1 = ctors.iter().find(|c| !c.fields.is_empty()).unwrap().clone();
            let cs = ctor_size(lg, cx, &c1)?;
            cx.app_n(&lg.env, "IF", &[consp, cs, one])?
          }
          Shape::Tagged => {
            let mut pairs = one;
            for c in ctors.iter().rev() {
              if c.fields.is_empty() {
                continue;
              }
              let tag = lg.tag(cx, &c.name)?;
              let car = cx.app_n(&lg.env, "CAR", &[x])?;
              let eq = cx.app_n(&lg.env, "EQUAL", &[car, tag])?;
              let cs = ctor_size(lg, cx, c)?;
              pairs = cx.app_n(&lg.env, "IF", &[eq, cs, pairs])?;
            }
            cx.app_n(&lg.env, "IF", &[consp, pairs, one])?
          }
        };
        bodies.push(body);
      }
      let mut body = bodies.pop().unwrap();
      while let Some(b) = bodies.pop() {
        let i = lg.num(cx, &BigInt::from(bodies.len()))?;
        let eq = cx.app_n(&lg.env, "EQUAL", &[sel.unwrap(), i])?;
        body = cx.app_n(&lg.env, "IF", &[eq, b, body])?;
      }
      Ok(body)
    };
    let params: Vec<Sym> = if multi { vec!["i".into(), "x".into()] } else { vec!["x".into()] };
    let res = if recursive {
      let body = Body::Built(std::rc::Rc::new(build));
      self.admit_recursive(&format!("#size{key}"), &name, &params, &body).map(|i| i.term)
    } else {
      let obj = self.obj();
      let mut cx = Ctx::new(&self.env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
      let x = cx.var(0);
      build(self, &mut cx, &[x]).and_then(|v| {
        let id = self.env.add_def(&name, &mut cx, v, false)?;
        self.add_eqd(id, 1)?;
        Ok(id)
      })
    };
    let id = res?;
    for (i, k) in keys.iter().enumerate() {
      self.st.sizes.insert(k.clone(), Some((id, multi.then_some(i))));
    }
    Ok(self.st.sizes[&key])
  }

  // -------------------------------------------------------------------------
  // types

  /// A key naming a type in the logic: `List_Nat`; type variables are erased (`_`).
  pub fn type_key(t: &Ty) -> String {
    match t {
      Ty::Con(n, a) if a.is_empty() => n.to_string(),
      Ty::Con(n, a) => format!("{n}_{}", a.iter().map(Logic::type_key).collect::<Vec<_>>().join("_")),
      _ => "_".into(),
    }
  }

  /// The hypothesis that `x` has type `t`, or None when every value has it.
  pub fn type_hyp(&mut self, cx: &mut Ctx, t: &Ty, x: E) -> KResult<Option<E>> {
    let env = &self.env;
    match t {
      Ty::Con(n, a) if a.is_empty() && &**n == "Nat" => {
        let i = cx.app_n(env, "INTEGERP", &[x])?;
        let z = cx.app_n(env, "ZERO", &[])?;
        let lt = cx.app_n(env, "LT", &[x, z])?;
        let nlt = cx.app_n(env, "NOT", &[lt])?;
        Ok(Some(cx.app_n(env, "AND", &[i, nlt])?))
      }
      Ty::Con(n, a) if a.is_empty() && &**n == "Int" => Ok(Some(cx.app_n(env, "INTEGERP", &[x])?)),
      Ty::Con(n, a) if a.is_empty() && &**n == "Bool" => Ok(Some(cx.app_n(env, "BOOLEANP", &[x])?)),
      Ty::Con(n, a) if a.is_empty() && &**n == "String" => Ok(Some(cx.app_n(env, "STRINGP", &[x])?)),
      Ty::Con(n, _) if self.prog.types.get(n).is_some_and(|d| !d.opaque) => match self.recognizer(t)? {
        Some(id) => Ok(Some(cx.app(&self.env, id, &[x])?)),
        None => Ok(None),
      },
      _ => Ok(None),
    }
  }

  /// The datatypes nested through each other with `t` (its strongly
  /// connected component under "is the type of a field of"), `t` first:
  /// `Expr`, `(List Expr)`, `(Bind Expr)` and `(List (Bind Expr))` for an
  /// `Expr` with fields of the two list types. Their sizes and predicates are
  /// defined together.
  pub fn type_group(&self, t: &Ty) -> Vec<Ty> {
    let fields = |u: &Ty| -> Vec<Ty> {
      let Ty::Con(un, ua) = u else { return vec![] };
      let Some(du) = self.prog.types.get(un).filter(|d| !d.opaque) else { return vec![] };
      let m: HashMap<Sym, Ty> = du.params.iter().cloned().zip(ua.iter().cloned()).collect();
      du.ctors.iter().flat_map(|c| self.prog.ctors[c].fields.iter().map(|f| crate::types::subst(&f.ty, &m)).collect::<Vec<_>>()).filter(|f| matches!(f, Ty::Con(..))).collect()
    };
    let reach = |u: &Ty| -> Vec<Ty> {
      let mut seen: Vec<Ty> = vec![];
      let mut todo = fields(u);
      while let Some(v) = todo.pop() {
        if seen.len() > 64 || seen.iter().any(|s| Logic::type_key(s) == Logic::type_key(&v)) {
          continue;
        }
        todo.extend(fields(&v));
        seen.push(v);
      }
      seen
    };
    let key = Logic::type_key(t);
    let mut group = vec![t.clone()];
    for u in reach(t) {
      let ku = Logic::type_key(&u);
      if ku != key && !group.iter().any(|g| Logic::type_key(g) == ku) && reach(&u).iter().any(|w| Logic::type_key(w) == key) {
        group.push(u);
      }
    }
    group
  }

  /// The type predicate of a datatype instance, `p_<key>`, admitted on first
  /// use; with the others of its type group (`type_group`) when it has some,
  /// as a mutual group (`admit_flag_group`).
  pub fn recognizer(&mut self, t: &Ty) -> KResult<Option<u32>> {
    let key = Logic::type_key(t);
    if let Some(p) = self.st.preds.get(&key) {
      return Ok(*p);
    }
    // a type nested in one whose predicate is being built: no predicate
    if self.st.building.iter().any(|b| b != &key) && self.st.building.iter().any(|b| key.contains(b.as_str())) {
      return Ok(None);
    }
    if self.st.building.contains(&key) {
      return Ok(None);
    }
    let Ty::Con(tname, targs) = t.clone() else { return Ok(None) };
    let group = self.type_group(t);
    if group.len() > 1 {
      return self.recognizer_group(&key, &group);
    }
    let d = self.prog.types[&tname].clone();
    let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
    let ctors: Vec<crate::elab::Ctor> = d.ctors.iter().map(|c| self.prog.ctors[c].clone()).collect();
    let recursive = ctors.iter().any(|c| c.fields.iter().any(|f| Logic::type_key(&crate::types::subst(&f.ty, &m)) == key));
    let name = format!("p_{}", mangle(&key));
    self.st.building.push(key.clone());
    let saved_gc = self.st.group_call.take();
    let t2 = t.clone();
    let build = move |lg: &mut Logic<'_>, cx: &mut Ctx, xs: &[E]| -> KResult<E> { lg.pred_body(cx, &t2, xs[0], &[]) };
    let res = if recursive {
      let body = Body::Built(std::rc::Rc::new(build));
      self.admit_recursive(&format!("%{key}"), &name, &["x".into()], &body).map(|i| i.term)
    } else {
      let obj = self.obj();
      let mut cx = Ctx::new(&self.env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
      let x = cx.var(0);
      build(self, &mut cx, &[x]).and_then(|v| {
        let id = self.env.add_def(&name, &mut cx, v, false)?;
        self.add_eqd(id, 1)?;
        Ok(id)
      })
    };
    self.st.group_call = saved_gc;
    self.st.building.pop();
    let id = res?;
    self.st.preds.insert(key, Some(id));
    self.st.pred_types.push((t.clone(), id));
    Ok(Some(id))
  }

  /// The predicates of a type group, admitted together; that of `key`.
  fn recognizer_group(&mut self, key: &str, group: &[Ty]) -> KResult<Option<u32>> {
    let keys: Vec<String> = group.iter().map(Logic::type_key).collect();
    let n0 = self.st.building.len();
    self.st.building.extend(keys.iter().cloned());
    let saved_gc = self.st.group_call.take();
    let members: Vec<Member<'static>> = group
      .iter()
      .map(|u| {
        let u2 = u.clone();
        let ks = keys.clone();
        let body: std::rc::Rc<dyn Fn(&mut Logic<'_>, &mut Ctx, &[E]) -> KResult<E>> = std::rc::Rc::new(move |lg: &mut Logic<'_>, cx: &mut Ctx, xs: &[E]| lg.pred_body(cx, &u2, xs[0], &ks));
        Member { mname: format!("p_{}", mangle(&Logic::type_key(u))), params: vec!["x".into()], body: Body::Built(body), tys: vec![] }
      })
      .collect();
    let names: Vec<Sym> = keys.iter().map(|k| Sym::from(format!("%{k}"))).collect();
    let r = self.admit_flag_group(&format!("pg_{}", mangle(&keys[0])), &names, &members);
    self.st.group_call = saved_gc;
    self.st.building.truncate(n0);
    let terms = r?;
    for (u, &id) in group.iter().zip(&terms) {
      self.st.preds.insert(Logic::type_key(u), Some(id));
      self.st.pred_types.push((u.clone(), id));
    }
    Ok(self.st.preds[key])
  }

  /// The body of the predicate of `t` at `x`: its shape, and its fields'
  /// predicates; a field of `t` itself a recursive call, and one of a type of
  /// `group` (the type group being admitted) a call of that member.
  fn pred_body(&mut self, cx: &mut Ctx, t: &Ty, x: E, group: &[String]) -> KResult<E> {
    let key = Logic::type_key(t);
    let Ty::Con(tname, targs) = t.clone() else { return kerr("internal: a predicate of a type variable") };
    let d = self.prog.types[&tname].clone();
    let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
    let ctors: Vec<crate::elab::Ctor> = d.ctors.iter().map(|c| self.prog.ctors[c].clone()).collect();
    let shape = self.shape(&tname);
    let hyps_of = |lg: &mut Logic<'_>, cx: &mut Ctx, c: &crate::elab::Ctor| -> KResult<E> {
      let n = c.fields.len();
      let mut hs = vec![];
      // the inner cells are conses: a nilcons value with three or more fields
      // has n - 2 of them; a tagged one, (tag f1 .. fn), has n, one per
      // field. Without them a value missing a field whose type admits NIL
      // (a Bool, a List) has the type, and is no constructor's value: the
      // value rebuilt from its fields would differ from it.
      let inner = match shape {
        Shape::NilCons => n.saturating_sub(2),
        Shape::Tagged => n,
      };
      let mut y = x;
      for _ in 0..inner {
        y = cx.app_n(&lg.env, "CDR", &[y])?;
        hs.push(cx.app_n(&lg.env, "CONSP", &[y])?);
      }
      for (k, f) in c.fields.iter().enumerate() {
        let ft = crate::types::subst(&f.ty, &m);
        let fx = lg.field(cx, &c.name, k, x)?;
        let fk = Logic::type_key(&ft);
        if let Some(j) = group.iter().position(|g| *g == fk) {
          hs.push(lg.call_member(cx, j, &[fx])?);
        } else if fk == key {
          hs.push(lg.call_self(cx, &[fx])?);
        } else if let Some(h) = lg.type_hyp(cx, &ft, fx)? {
          hs.push(h);
        }
      }
      // the exact shape: a one-field nilcons value and tagged values end in nil
      let end = match shape {
        Shape::NilCons if n == 1 => {
          let c1 = cx.app_n(&lg.env, "CDR", &[x])?;
          Some(c1)
        }
        Shape::Tagged if n > 0 => {
          let mut y = x;
          for _ in 0..=n {
            y = cx.app_n(&lg.env, "CDR", &[y])?;
          }
          Some(y)
        }
        _ => None,
      };
      if let Some(y) = end {
        let nil = lg.bool(cx, false)?;
        hs.push(cx.app_n(&lg.env, "EQUAL", &[y, nil])?);
      }
      let t = lg.bool(cx, true)?;
      let nil = lg.bool(cx, false)?;
      let mut acc = match hs.pop() {
        Some(h) => h,
        None => return Ok(t),
      };
      while let Some(h) = hs.pop() {
        acc = cx.app_n(&lg.env, "IF", &[h, acc, nil])?;
      }
      Ok(acc)
    };
    let consp = cx.app_n(&self.env, "CONSP", &[x])?;
    let nil = self.bool(cx, false)?;
    let tt = self.bool(cx, true)?;
    match shape {
      Shape::NilCons => {
        let c1 = ctors.iter().find(|c| !c.fields.is_empty()).unwrap().clone();
        let ok = hyps_of(self, cx, &c1)?;
        let is_nil = cx.app_n(&self.env, "EQUAL", &[x, nil])?;
        cx.app_n(&self.env, "IF", &[consp, ok, is_nil])
      }
      Shape::Tagged => {
        let mut pairs = nil;
        let mut atoms = nil;
        for c in ctors.iter().rev() {
          let tag = self.tag(cx, &c.name)?;
          if c.fields.is_empty() {
            let eq = cx.app_n(&self.env, "EQUAL", &[x, tag])?;
            atoms = cx.app_n(&self.env, "IF", &[eq, tt, atoms])?;
          } else {
            let car = cx.app_n(&self.env, "CAR", &[x])?;
            let eq = cx.app_n(&self.env, "EQUAL", &[car, tag])?;
            let ok = hyps_of(self, cx, c)?;
            pairs = cx.app_n(&self.env, "IF", &[eq, ok, pairs])?;
          }
        }
        cx.app_n(&self.env, "IF", &[consp, pairs, atoms])
      }
    }
  }

  // -------------------------------------------------------------------------
  // definitions

  /// Admit a def (and, first, what it calls).
  pub fn admit(&mut self, name: &str) -> KResult<DefInfo> {
    if let Some(i) = self.st.defs.get(name) {
      return Ok(i.clone());
    }
    let d: &Def = self.prog.defs.get(name).ok_or_else(|| KernelError(format!("unknown def {name}")))?;
    let Some(body) = &d.body else { return kerr(format!("{name} has no definition")) };
    // what it calls first
    if !d.group.is_empty() {
      let group = d.group.clone();
      self.admit_group(&group)?;
      return Ok(self.st.defs[name].clone());
    }
    let mut calls = vec![];
    crate::elab::walk(body, &mut |x| {
      if let ExprK::Call { name: n, .. } = &x.k {
        if &**n != name && !calls.contains(n) {
          calls.push(n.clone());
        }
      }
    });
    for c in calls {
      self.admit(&c)?;
    }
    if d.self_calls > 0 {
      return self.admit_rec(name);
    }
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    let keys = self.template_keys(&d.params);
    let vals: Vec<&Param> = d.params.iter().filter(|p| !p.ty.is_template()).collect();
    let mut vars: Vec<VarInfo> = keys.iter().map(|k| VarInfo { name: Logic::fun_var_name(k), sort: fun, bound: false }).collect();
    vars.extend(vals.iter().map(|p| VarInfo { name: mangle(&p.name), sort: obj, bound: false }));
    let mut cx = Ctx::new(&self.env, vars);
    let mut sc: Scope = keys.iter().enumerate().map(|(i, k)| (k.clone(), cx.var(i))).collect();
    sc.extend(vals.iter().enumerate().map(|(i, p)| (p.name.clone(), cx.var(keys.len() + i))));
    let value = self.term(&mut cx, body, &sc, &[])?;
    let id = self.env.add_def(&format!("c_{}", mangle(name)), &mut cx, value, false)?;
    self.add_eqd_f(id, keys.len(), vals.len())?;
    self.st.nfun.insert(id, keys.len());
    let info = DefInfo { term: id, recursive: false };
    self.st.defs.insert(name.into(), info.clone());
    Ok(info)
  }

  /// The function terms a def's or property's template parameters stand for,
  /// in order: a function parameter's name, an interface parameter's methods
  /// (`O.le` ..).
  pub fn template_keys(&self, params: &[Param]) -> Vec<Sym> {
    let mut out = vec![];
    for p in params {
      match &p.ty {
        Ty::Fn(..) => out.push(p.name.clone()),
        Ty::Iface(i, _) => {
          for m in &self.prog.ifaces[&**i].methods {
            out.push(format!("{}.{}", p.name, m.name).into());
          }
        }
        _ => {}
      }
    }
    out
  }

  /// The variable name of a template key in a declaration.
  pub fn fun_var_name(key: &str) -> String { format!("t_{}", mangle(&key.replace('.', "_"))) }

  /// A value fixed by its type: `(IF (p v) v d)`, `d` a value of the type (or v).
  pub fn fix_typed(&mut self, cx: &mut Ctx, ty: &Ty, e: E) -> KResult<E> {
    let Some(h) = self.type_hyp(cx, ty, e)? else { return Ok(e) };
    let Some(d) = self.inhabitant(cx, ty, &mut vec![])? else { return Ok(e) };
    cx.app_n(&self.env, "IF", &[h, e, d])
  }

  /// `\ w, f (proj w ..)`: a def as a function of the argument tuple; its
  /// arguments fixed by their types for an impl's method (so that the
  /// interface's laws, proven at the impl's types, hold for all values).
  fn def_fun(&mut self, cx: &mut Ctx, name: &str, fixed: bool) -> KResult<E> {
    let info = self.admit(name)?;
    let d: &'p Def = &self.prog.defs[name];
    if d.params.iter().any(|p| p.ty.is_template()) {
      return kerr(format!("{name}: a def with function parameters passed as a function is not in the Rust logic yet"));
    }
    let n = d.params.len();
    let w = self.lam_binder(cx);
    let mut xs = vec![];
    for (i, p) in d.params.iter().enumerate() {
      let e = if n == 0 { w } else { self.proj(cx, w, i, n)? };
      xs.push(if fixed { self.fix_typed(cx, &p.ty, e)? } else { e });
    }
    let body = cx.app(&self.env, info.term, &xs)?;
    cx.app_n(&self.env, "lam", &[w, body])
  }

  /// The function terms for a template argument passed for a parameter of type `pty`.
  pub fn targ_funs(&mut self, cx: &mut Ctx, ta: &crate::elab::Targ, pty: &Ty, sc: &Scope) -> KResult<Vec<E>> {
    use crate::elab::Targ;
    match ta {
      Targ::Def(n) => Ok(vec![self.def_fun(cx, n, false)?]),
      Targ::Lam { params, body, .. } => {
        let n = params.len();
        let w = self.lam_binder(cx);
        let mut sc2 = sc.clone();
        for (i, p) in params.iter().enumerate() {
          let e = if n == 1 { w } else { self.proj(cx, w, i, n)? };
          sc2.push((p.clone(), e));
        }
        // (a function term inside this one binds a variable of its own)
        self.st.lam_depth += 1;
        let b = self.term(cx, body, &sc2, &[]);
        self.st.lam_depth -= 1;
        Ok(vec![cx.app_n(&self.env, "lam", &[w, b?])?])
      }
      Targ::TParam(n) => Ok(vec![lookup(sc, n).ok_or_else(|| KernelError(format!("unbound function parameter {n}")))?]),
      Targ::Impl(n) => {
        let imp = self.prog.impls[n].clone();
        let mut out = vec![];
        for m in &self.prog.ifaces[&imp.iface].methods {
          let Some((_, dn)) = imp.methods.iter().find(|(mn, _)| mn == &m.name) else { return kerr(format!("{n} does not implement {}", m.name)) };
          out.push(self.def_fun(cx, dn, true)?);
        }
        Ok(out)
      }
      Targ::IParam(n) => {
        let Ty::Iface(i, _) = pty else { return kerr("an interface argument for a non-interface parameter") };
        let mut out = vec![];
        for m in &self.prog.ifaces[&**i].methods {
          let k = format!("{n}.{}", m.name);
          out.push(lookup(sc, &k).ok_or_else(|| KernelError(format!("unbound method {k}")))?);
        }
        Ok(out)
      }
    }
  }

  /// The binder for a function term in this context, at the current
  /// nesting depth: a function term inside another binds a different
  /// variable, so that the inner one can mention the outer one's parameters.
  fn lam_binder(&mut self, cx: &mut Ctx) -> E {
    let d = self.st.lam_depth;
    if let Some((id, w)) = self.st.lam_var {
      if id == cx.id {
        // (a statement's variables: w, then w1, w2 ..; a depth beyond them
        // reuses w, as before nested binders)
        return if d == 0 { w } else { self.st.lam_more.get(d - 1).copied().unwrap_or(w) };
      }
    }
    if self.st.lam_dummies.as_ref().is_none_or(|(id, _)| *id != cx.id) {
      self.st.lam_dummies = Some((cx.id, vec![]));
    }
    let obj = self.obj();
    let ds = &mut self.st.lam_dummies.as_mut().unwrap().1;
    while ds.len() <= d {
      ds.push(cx.dummy(obj));
    }
    ds[d]
  }

  /// The bound variables a statement needs for its function terms: `w`, and
  /// one more per level of nesting (`w1`, `w2` ..) when a `(fn ..)` is
  /// inside another.
  pub fn lam_var_infos(depth: usize, obj: u8) -> Vec<VarInfo> {
    let mut v = vec![VarInfo { name: "w".into(), sort: obj, bound: true }];
    for k in 1..depth {
      v.push(VarInfo { name: format!("w{k}"), sort: obj, bound: true });
    }
    v
  }

  /// Set the binders of function terms for context `cx`, whose last `n`
  /// variables are those of [`Logic::lam_var_infos`]; the previous binders,
  /// for [`Logic::restore_lam`].
  pub fn set_lam(&mut self, cx: &Ctx, n: usize) -> (Option<(u64, E)>, Vec<E>) {
    let k = cx.vars.len() - n;
    let more: Vec<E> = (k + 1..cx.vars.len()).map(|i| cx.var(i)).collect();
    (self.st.lam_var.replace((cx.id, cx.var(k))), std::mem::replace(&mut self.st.lam_more, more))
  }

  pub fn restore_lam(&mut self, saved: (Option<(u64, E)>, Vec<E>)) {
    self.st.lam_var = saved.0;
    self.st.lam_more = saved.1;
  }

  /// `f @ (tuple args)` (`f @ NIL` for no arguments).
  fn app_fun(&self, cx: &mut Ctx, f: E, xs: &[E]) -> KResult<E> {
    let t = if xs.is_empty() { self.bool(cx, false)? } else { self.tuple(cx, xs)? };
    cx.app_n(&self.env, "app", &[f, t])
  }

  /// The arguments as one object: `(CONS a1 (CONS .. an))`.
  pub fn tuple(&self, cx: &mut Ctx, es: &[E]) -> KResult<E> {
    let mut e = *es.last().expect("arguments");
    for &a in es[..es.len() - 1].iter().rev() {
      e = cx.app_n(&self.env, "CONS", &[a, e])?;
    }
    Ok(e)
  }

  /// Argument `i` of `n` from a tuple `x`.
  pub fn proj(&self, cx: &mut Ctx, x: E, i: usize, n: usize) -> KResult<E> {
    let mut e = x;
    for _ in 0..i {
      e = cx.app_n(&self.env, "CDR", &[e])?;
    }
    if i < n - 1 { cx.app_n(&self.env, "CAR", &[e]) } else { Ok(e) }
  }

  /// A recursive def, by well-founded recursion with a structural measure:
  ///
  /// ```text
  /// def F_fn {.g: fun} {.x .v: obj}: fun = wfrec g x (\ v, ACL2_COUNT (proj_k v)) body_g;
  /// def F (x1 .. xn): obj = F_fn @ (tuple x1 .. xn);
  /// theorem F_fn_eq {x: obj}: F_fn @ x = body_F_fn(x);      (local)
  /// theorem F_def (x1 .. xn): F x1 .. xn = body;
  /// ```
  ///
  /// where argument `k` shrinks: every recursive call passes a CAR/CDR chain
  /// of it, under a test that it is a cons.
  fn admit_rec(&mut self, name: &str) -> KResult<DefInfo> {
    let d: &'p Def = &self.prog.defs[name];
    let body = d.body.as_ref().unwrap();
    let params: Vec<Sym> = d.params.iter().filter(|p| !p.ty.is_template()).map(|p| p.name.clone()).collect();
    let keys = self.template_keys(&d.params);
    let saved = std::mem::replace(&mut self.st.rec_keys, keys);
    let info = self.admit_recursive(name, &format!("c_{}", mangle(name)), &params, &Body::Provable(body));
    self.st.rec_keys = saved;
    let info = info?;
    self.st.defs.insert(name.into(), info.clone());
    Ok(info)
  }

  /// The arguments of the flag function at a call of member `j` with arguments `xs` (see [`GroupCall`]).
  fn group_args(&self, cx: &mut Ctx, gc: &GroupCall, j: usize, xs: &[E]) -> KResult<Vec<E>> {
    let nm = gc.names.len();
    let mut out = vec![];
    for s in 0..nm - 1 {
      out.push(self.bool(cx, s == j)?);
    }
    out.push(xs[gc.ks[j]]);
    for (i, &x) in xs.iter().enumerate() {
      if i != gc.ks[j] {
        out.push(x);
      }
    }
    while out.len() < nm + gc.width {
      out.push(self.bool(cx, false)?);
    }
    Ok(out)
  }

  /// A call of member `j` of the group being admitted (for a built body, as
  /// [`Logic::call_self`] for one def): the flag function's recursive call
  /// while it is built, the member's own term once the members are defined.
  pub fn call_member(&mut self, cx: &mut Ctx, j: usize, args: &[E]) -> KResult<E> {
    let Some(gc) = self.st.group_call.clone() else { return kerr("no mutual group is being built") };
    match &gc.terms {
      Some(ts) => cx.app(&self.env, ts[j], args),
      None => {
        let g = self.group_args(cx, &gc, j, args)?;
        self.call_self(cx, &g)
      }
    }
  }

  /// A mutual group of defs (ADR 0004): admitted by [`Logic::admit_flag_group`],
  /// each member then a def of the program.
  pub fn admit_group(&mut self, names: &[Sym]) -> KResult<()> {
    if names.iter().all(|n| self.st.defs.contains_key(n)) {
      return Ok(());
    }
    let ds: Vec<&'p Def> = names.iter().map(|n| &self.prog.defs[n]).collect();
    // what the members call outside the group, first
    let mut calls: Vec<Sym> = vec![];
    for d in &ds {
      crate::elab::walk(d.body.as_ref().unwrap(), &mut |x| {
        if let ExprK::Call { name: n, .. } = &x.k {
          if !names.contains(n) && !calls.contains(n) {
            calls.push(n.clone());
          }
        }
      });
    }
    for c in calls {
      self.admit(&c)?;
    }
    let members: Vec<Member<'p>> = ds.iter().map(|d| Member { mname: format!("c_{}", mangle(&d.name)), params: d.params.iter().map(|p| p.name.clone()).collect(), body: Body::Provable(d.body.as_ref().unwrap()), tys: vec![] }).collect();
    let terms = match self.admit_flag_group(&format!("m_{}", mangle(&names[0])), names, &members) {
      Ok(t) => t,
      Err(e) if e.0.contains("does not shrink") => {
        return kerr(format!("{}: the mutual group {} does not shrink an argument in every call", names[0], names.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(", ")));
      }
      Err(e) => return Err(e),
    };
    for (d, &t) in ds.iter().zip(&terms) {
      self.st.defs.insert(d.name.clone(), DefInfo { term: t, recursive: true });
    }
    Ok(())
  }

  /// The parts of a group whose members have their own `:measure`s: the
  /// flag function's name, parameters, call and members (each fixing its
  /// parameters by type).
  fn measured_group(&self, names: &[Sym]) -> KResult<(String, Vec<Sym>, GroupCall, Vec<Member<'p>>)> {
    let ds: Vec<&'p Def> = names.iter().map(|n| &self.prog.defs[n]).collect();
    let members: Vec<Member<'p>> = ds.iter().map(|d| Member { mname: format!("c_{}", mangle(&d.name)), params: d.params.iter().map(|p| p.name.clone()).collect(), body: Body::Provable(d.body.as_ref().unwrap()), tys: d.params.iter().map(|p| p.ty.clone()).collect() }).collect();
    let nm = members.len();
    if members.iter().any(|m| m.params.is_empty()) {
      return kerr(format!("{}: a def of a mutual group needs an argument", names[0]));
    }
    let width = members.iter().map(|m| m.params.len() - 1).max().unwrap_or(0);
    let mut params: Vec<Sym> = (1..nm).map(|i| format!("s{i}").into()).collect();
    params.push("m".into());
    params.extend((1..=width).map(|i| Sym::from(format!("r{i}"))));
    let gc = GroupCall { names: names.to_vec(), ks: vec![0; nm], width, terms: None };
    Ok((format!("m_{}", mangle(&names[0])), params, gc, members))
  }

  /// The termination obligations of a group whose members have their own
  /// `:measure`s (as [`Logic::measure_obligations`] for one def): one per
  /// call of a member, in the members' order, over the flag function's
  /// argument tuple `x`.
  pub fn group_obligations(&mut self, names: &[Sym]) -> KResult<(Ctx, Vec<E>)> {
    let (gname, params, gc, members) = self.measured_group(names)?;
    let body = Self::flag_body(&gc, &members);
    self.measure_obligations_of(&format!("%group {gname}"), &params, &[], &body, &Measure::Group { defs: names.to_vec(), thms: vec![] })
  }

  /// Admit a group whose members have their own `:measure`s, its
  /// obligations proved by the theorems `thms`.
  pub fn admit_group_measured(&mut self, names: &[Sym], thms: Vec<u32>) -> KResult<()> {
    let (gname, params, gc, members) = self.measured_group(names)?;
    let meas = Measure::Group { defs: names.to_vec(), thms };
    let terms = self.try_admit_flag_group(&gname, &gc, &params, &members, &meas)?;
    for (n, &t) in names.iter().zip(&terms) {
      self.st.defs.insert(n.clone(), DefInfo { term: t, recursive: true });
    }
    Ok(())
  }

  /// A group of definitions that call each other, as ACL2 admits a clique:
  /// one flag function `gname` over all the members' bodies, by well-founded
  /// recursion with a structural measure (every call, of any member, passes
  /// a CAR/CDR chain of the argument the caller recurses on, under a test
  /// that it is a cons), and each member a definition from it:
  ///
  /// ```text
  /// gname (s1 .. s(n-1) m r1 .. rw) = IF s1 body_1 (IF s2 body_2 .. body_n)   (as admit_recursive)
  /// def g (x1 .. xk): obj = gname NIL .. T .. NIL xj x1 .. NIL;                (each member)
  /// theorem g_def (x1 .. xk): g x1 .. xk = body_g;                            (calls of members as h ..)
  /// ```
  ///
  /// `names` are the members' Provable Lisp names, whose calls in a Provable Lisp body are
  /// calls of members; a built body calls member `j` with
  /// [`Logic::call_member`]. Each member's measured argument is the first
  /// choice (of every member's arguments, in order) under which every call
  /// shrinks. The members' terms, recorded as recursive defs measured on
  /// that argument, each with the group.
  pub fn admit_flag_group(&mut self, gname: &str, names: &[Sym], members: &[Member<'_>]) -> KResult<Vec<u32>> {
    let nm = members.len();
    let ars: Vec<usize> = members.iter().map(|m| m.params.len()).collect();
    if ars.contains(&0) {
      return kerr(format!("{}: a def of a mutual group needs an argument to recurse on", names[0]));
    }
    let width = ars.iter().map(|a| a - 1).max().unwrap_or(0);
    let mut params: Vec<Sym> = (1..nm).map(|i| format!("s{i}").into()).collect();
    params.push("m".into());
    params.extend((1..=width).map(|i| Sym::from(format!("r{i}"))));
    // the choices of measured arguments, in order (at most 64)
    let mut choices: Vec<Vec<usize>> = vec![vec![]];
    for &a in &ars {
      choices = choices
        .into_iter()
        .flat_map(|c| {
          (0..a).map(move |k| {
            let mut c2 = c.clone();
            c2.push(k);
            c2
          })
        })
        .collect();
    }
    choices.truncate(64);
    let mut last_err = None;
    for ks in choices {
      let snap = self.env.snapshot();
      let tags = self.st.tags.clone();
      let gc = GroupCall { names: names.to_vec(), ks: ks.clone(), width, terms: None };
      match self.try_admit_flag_group(gname, &gc, &params, members, &Measure::Count(nm - 1)) {
        Ok(terms) => return Ok(terms),
        Err(e) => {
          self.restore(snap);
          self.st.tags = tags;
          if last_err.is_none() {
            last_err = Some(e);
          }
        }
      }
    }
    Err(last_err.unwrap_or_else(|| KernelError(format!("{}: no argument shrinks", names[0]))))
  }

  /// A member's body at its parameters' expressions `xs`, its calls of members as `gc` says.
  fn member_body(&mut self, cx: &mut Ctx, m: &Member<'_>, xs: &[E], gc: &GroupCall) -> KResult<E> {
    let mut fixed = vec![];
    for (j, &x) in xs.iter().enumerate() {
      fixed.push(match m.tys.get(j) {
        Some(t) => self.fix_typed(cx, &t.clone(), x)?,
        None => x,
      });
    }
    let xs = &fixed[..];
    let saved = self.st.group_call.replace(gc.clone());
    let r = match &m.body {
      Body::Provable(e) => {
        let sc: Scope = m.params.iter().cloned().zip(xs.iter().copied()).collect();
        self.term(cx, e, &sc, &[])
      }
      Body::Built(f) => f(self, cx, xs),
    };
    self.st.group_call = saved;
    r
  }

  fn try_admit_flag_group(&mut self, gname: &str, gc: &GroupCall, params: &[Sym], members: &[Member<'_>], meas: &Measure) -> KResult<Vec<u32>> {
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    let n = params.len();
    let body = Self::flag_body(gc, members);
    let saved = std::mem::take(&mut self.st.rec_keys);
    let g = self.try_admit_rec(&format!("%group {gname}"), gname, &format!("{gname}_fn"), params, meas, &[], n, obj, fun, &body);
    self.st.rec_keys = saved;
    let g = g?;
    self.flag_members(gname, gc, params, members, g, meas)
  }

  /// The body of a group's flag function: the members' bodies at the
  /// parameters (the measured one `m`, the others the `r`s in order),
  /// dispatched on the selectors.
  fn flag_body<'b>(gc: &GroupCall, members: &[Member<'b>]) -> Body<'b> {
    let nm = members.len();
    let mems: Vec<Member<'b>> = members.to_vec();
    let gc2 = gc.clone();
    let build = move |lg: &mut Logic<'_>, cx: &mut Ctx, xs: &[E]| -> KResult<E> {
      let mut bs = vec![];
      for (i, m) in mems.iter().enumerate() {
        let mut ys = vec![];
        let mut r = 0;
        for j in 0..m.params.len() {
          if j == gc2.ks[i] {
            ys.push(xs[nm - 1]);
          } else {
            ys.push(xs[nm + r]);
            r += 1;
          }
        }
        bs.push(lg.member_body(cx, m, &ys, &gc2)?);
      }
      let mut body = bs.pop().unwrap();
      while let Some(b) = bs.pop() {
        body = cx.app_n(&lg.env, "IF", &[xs[bs.len()], b, body])?;
      }
      Ok(body)
    };
    Body::Built(std::rc::Rc::new(build))
  }

  /// The members of a group, defined from its flag function `g`, with their equations.
  fn flag_members(&mut self, gname: &str, gc: &GroupCall, params: &[Sym], members: &[Member<'_>], g: DefInfo, meas: &Measure) -> KResult<Vec<u32>> {
    let nm = members.len();
    let obj = self.obj();
    // the members
    let mut terms = vec![];
    for (i, m) in members.iter().enumerate() {
      let vars: Vec<VarInfo> = m.params.iter().map(|p| VarInfo { name: mangle(p), sort: obj, bound: false }).collect();
      let mut cx = Ctx::new(&self.env, vars);
      let xs: Vec<E> = (0..m.params.len()).map(|j| cx.var(j)).collect();
      let gargs = self.group_args(&mut cx, gc, i, &xs)?;
      let v = cx.app(&self.env, g.term, &gargs)?;
      let id = self.env.add_def(&m.mname, &mut cx, v, false)?;
      self.add_eqd_f(id, 0, m.params.len())?;
      self.st.nfun.insert(id, 0);
      // (members with their own measures: no argument is measured structurally)
      if !matches!(meas, Measure::Group { .. }) {
        self.st.measured.insert(id, gc.ks[i]);
      }
      terms.push(id);
    }
    // each member's defining equation, from the flag function's
    let gdef = format!("{gname}_def");
    let gc_terms = GroupCall { terms: Some(terms.clone()), ..gc.clone() };
    let gnames: Vec<String> = params.iter().map(|p| mangle(p)).collect();
    // (the binders of the bodies' function terms, as the flag function's equation's)
    let gth = &self.env.thms[self.env.thm_id(&gdef) as usize];
    let nl = gth.args.len() - gth.nfree();
    for (i, m) in members.iter().enumerate() {
      let mut vars: Vec<VarInfo> = m.params.iter().map(|p| VarInfo { name: mangle(p), sort: obj, bound: false }).collect();
      let np = vars.len();
      let lams = if nl > 0 { Logic::lam_var_infos(nl, obj) } else { vec![] };
      let lnames: Vec<String> = lams.iter().map(|v| v.name.clone()).collect();
      vars.extend(lams);
      let mut cx = Ctx::new(&self.env, vars);
      let xs: Vec<E> = (0..m.params.len()).map(|j| cx.var(j)).collect();
      let gargs = self.group_args(&mut cx, gc, i, &xs)?;
      let mut sub: Vec<(&str, E)> = gnames.iter().map(|s| s.as_str()).zip(gargs.iter().copied()).collect();
      sub.extend(lnames.iter().enumerate().map(|(k, s)| (s.as_str(), cx.var(np + k))));
      let eq0 = self.env.use_thm(&mut cx, &gdef, &[], &sub, None)?;
      let tru = cx.app_n(&self.env, "tru", &[])?;
      let mut pr = crate::proofs::a1i(&self.env, &mut cx, eq0, tru)?;
      let mut cur = rhs_of_eq(&self.env, &cx, cx.concl(eq0))?;
      for j in 0..nm - 1 {
        let Node::App(_, ys) = cx.node(cur).clone() else { return kerr("internal: the flag function's body") };
        let (lemma, to) = if j == i { ("IF_T", ys[1]) } else { ("IF_NIL", ys[2]) };
        let q = self.env.use_thm(&mut cx, lemma, &[], &[("b", ys[1]), ("c", ys[2])], None)?;
        let q = crate::proofs::a1i(&self.env, &mut cx, q, tru)?;
        pr = crate::proofs::eqtrd(&self.env, &mut cx, Some(pr), Some(q))?.unwrap();
        cur = to;
        if j == i {
          break;
        }
      }
      let pr = self.env.use_thm(&mut cx, "trud", &[pr], &[], None)?;
      let saved_lam = (nl > 0).then(|| self.set_lam(&cx, nl));
      let user = self.member_body(&mut cx, m, &xs, &gc_terms);
      if let Some(s) = saved_lam {
        self.restore_lam(s);
      }
      let user = user?;
      let fx = cx.app(&self.env, terms[i], &xs)?;
      let target = crate::proofs::eq(&self.env, &mut cx, fx, user)?;
      let fdef = self.env.conv(&mut cx, target, pr);
      self.env.add_thm(&format!("{}_def", m.mname), &mut cx, fdef, false)?;
    }
    for &t in &terms {
      self.st.groups.insert(t, terms.clone());
    }
    Ok(terms)
  }

  /// The function variables of the template keys being admitted, and a context's scope for them.
  fn rec_fun_vars(&self) -> Vec<VarInfo> {
    let fun = self.env.sort_id("fun");
    self.st.rec_keys.iter().map(|k| VarInfo { name: Logic::fun_var_name(k), sort: fun, bound: false }).collect()
  }
  fn rec_scope(&self, cx: &Ctx) -> (Scope, Vec<E>) {
    let fs: Vec<E> = (0..self.st.rec_keys.len()).map(|i| cx.var(i)).collect();
    (self.st.rec_keys.iter().cloned().zip(fs.iter().copied()).collect(), fs)
  }

  /// A recursive definition named `mname`, with parameters `params` and
  /// `body`; `key` names its recursive calls. The measured argument is the
  /// first that shrinks in every call.
  pub fn admit_recursive(&mut self, key: &str, mname: &str, params: &[Sym], body: &Body<'_>) -> KResult<DefInfo> {
    let n = params.len();
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    let fn_name = format!("{mname}_fn");
    let mut last_err = None;
    let mut measures: Vec<Measure> = (0..n).map(Measure::Count).collect();
    // no single argument shrinks: an order of two or three arguments' sizes
    for a in 0..n {
      for b in 0..n {
        if a != b {
          measures.push(Measure::Lex(vec![a, b]));
        }
      }
    }
    for a in 0..n {
      for b in 0..n {
        for c in 0..n {
          if a != b && b != c && a != c {
            measures.push(Measure::Lex(vec![a, b, c]));
          }
        }
      }
    }
    for meas in measures.iter().take(n + 30) {
      let snap = self.env.snapshot();
      let tags = self.st.tags.clone();
      match self.try_admit_rec(key, mname, &fn_name, params, meas, &[], n, obj, fun, body) {
        Ok(info) => return Ok(info),
        Err(e) => {
          self.restore(snap);
          self.st.tags = tags;
          if last_err.is_none() || matches!(meas, Measure::Count(_)) {
            last_err = Some(e);
          }
        }
      }
    }
    Err(last_err.unwrap_or_else(|| KernelError(format!("{key}: no argument shrinks"))))
  }

  /// A recursive call of the def being built (for [`Body::Built`]).
  pub fn call_self(&mut self, cx: &mut Ctx, args: &[E]) -> KResult<E> {
    match self.st.self_call.clone() {
      Some((_, SelfCall::App(f))) => {
        let t = self.tuple(cx, args)?;
        cx.app_n(&self.env, "app", &[f, t])
      }
      Some((_, SelfCall::Term(id, funs))) => {
        let all: Vec<E> = funs.iter().copied().chain(args.iter().copied()).collect();
        cx.app(&self.env, id, &all)
      }
      None => kerr("no recursive def is being built"),
    }
  }

  fn build_body(&mut self, cx: &mut Ctx, body: &Body<'_>, sc: &Scope) -> KResult<E> {
    match body {
      Body::Provable(e) => self.term(cx, e, sc, &[]),
      Body::Built(f) => {
        let vs: Vec<E> = sc.iter().map(|(_, e)| *e).collect();
        f(self, cx, &vs)
      }
    }
  }

  #[allow(clippy::too_many_arguments)]
  fn try_admit_rec(&mut self, name: &str, mname: &str, fn_name: &str, params: &[Sym], meas: &Measure, nats: &[bool], n: usize, obj: u8, fun: u8, body: &Body<'_>) -> KResult<DefInfo> {
    let k = meas.k();
    let nk = self.st.rec_keys.len();
    // 1. F_fn
    let mut c0 = Ctx::new(&self.env, self.rec_fun_vars());
    let g = c0.dummy(fun);
    let x = c0.dummy(obj);
    let v = c0.dummy(obj);
    let (mut sc, _) = self.rec_scope(&c0);
    for (i, p) in params.iter().enumerate() {
      let e = self.proj(&mut c0, x, i, n)?;
      let e = self.fix_param(&mut c0, meas, nats, i, e)?;
      sc.push((p.clone(), e));
    }
    // (a nested admission, a predicate another needs, restores ours: M9.1)
    let outer_call = self.st.self_call.replace((name.into(), SelfCall::App(g)));
    let body_g = self.build_body(&mut c0, body, &sc);
    self.st.self_call = outer_call;
    let body_g = body_g?;
    // (the statements below, about the body, bind its function terms'
    // variables: `{w w1 ..: obj}`, as a statement has no dummies)
    let nl = lam_nesting(&self.env, &c0, body_g);
    let mv = self.meas_body(&mut c0, meas, v, n)?;
    let m0 = c0.app_n(&self.env, "lam", &[v, mv])?;
    let wf0 = c0.app_n(&self.env, "wfrec", &[g, x, m0, body_g])?;
    // check the guards before adding anything (try the next argument otherwise)
    if let Measure::Count(_) = meas {
      let mut calls = vec![];
      collect_calls(&self.env, &c0, body_g, g, &mut vec![], &mut calls);
      let px = self.proj(&mut c0, x, k, n)?;
      for (arg, govs) in &calls {
        let a = self.call_arg(&mut c0, *arg, k, n)?;
        if accessor_chain(&self.env, &c0, a, px).is_none() {
          return kerr(format!("{name}: argument {} does not shrink in every recursive call", k + 1));
        }
        let _ = govs;
      }
    }
    if let Measure::Lex(o) = meas {
      let mut calls = vec![];
      collect_calls(&self.env, &c0, body_g, g, &mut vec![], &mut calls);
      let xs: Vec<E> = (0..n).map(|i| self.proj(&mut c0, x, i, n)).collect::<KResult<_>>()?;
      for (tup, _) in &calls {
        let cs: Vec<E> = (0..n).map(|i| self.call_arg(&mut c0, *tup, i, n)).collect::<KResult<_>>()?;
        if lex_level(&self.env, &c0, o, &cs, &xs).is_none() {
          return kerr(format!("{name}: the order {o:?} does not decrease in every recursive call"));
        }
      }
    }
    let fn_id = self.env.add_def(fn_name, &mut c0, wf0, false)?;
    // 2. F
    let mut vars: Vec<VarInfo> = self.rec_fun_vars();
    vars.extend(params.iter().map(|p| VarInfo { name: mangle(p), sort: obj, bound: false }));
    let mut c1 = Ctx::new(&self.env, vars.clone());
    let vs: Vec<E> = (nk..nk + n).map(|i| c1.var(i)).collect();
    let tup = self.tuple(&mut c1, &vs)?;
    let (_, fs1) = self.rec_scope(&c1);
    let r1 = c1.app(&self.env, fn_id, &fs1)?;
    let fv = c1.app_n(&self.env, "app", &[r1, tup])?;
    let f_id = self.env.add_def(mname, &mut c1, fv, false)?;
    self.add_eqd_f(f_id, nk, n)?;
    self.st.nfun.insert(f_id, nk);
    // 3. F_fn_eq {x}: F_fn @ x = body_R(x)
    self.fn_eq(name, fn_id, params, meas, nats, n, obj, fun, body, nl)?;
    // 4. F_def (x1 .. xn): F x1 .. xn = body
    let lams = if nl > 0 { Logic::lam_var_infos(nl, obj) } else { vec![] };
    let lnames: Vec<String> = lams.iter().map(|v| v.name.clone()).collect();
    let mut vars3 = vars;
    vars3.extend(lams);
    let mut c3 = Ctx::new(&self.env, vars3);
    let xd = c3.dummy(obj);
    let (sc3, fs3) = self.rec_scope(&c3);
    let fnames: Vec<String> = self.st.rec_keys.iter().map(|k| Logic::fun_var_name(k)).collect();
    let mut esub: Vec<(&str, E)> = vec![("x", xd)];
    esub.extend(fnames.iter().map(|n| n.as_str()).zip(fs3.iter().copied()));
    esub.extend(lnames.iter().enumerate().map(|(i, s)| (s.as_str(), c3.var(nk + n + i))));
    let eqx = self.env.use_thm(&mut c3, &format!("{fn_name}_eq"), &[], &esub, None)?;
    let vs: Vec<E> = (nk..nk + n).map(|i| c3.var(i)).collect();
    let tup = self.tuple(&mut c3, &vs)?;
    let rhs = rhs_of_eq(&self.env, &c3, c3.concl(eqx))?;
    let (sub_to, sub_pf) = crate::proofs::subst_eq(&self.env, &mut c3, xd, tup, rhs)?;
    let inst = self.env.use_thm(&mut c3, "inst_fn", &[eqx, sub_pf], &[], None)?;
    let tru = c3.app_n(&self.env, "tru", &[])?;
    let eq2 = match crate::proofs::proj_simp(&self.env, &mut c3, tru, sub_to)? {
      Some((_, sp)) => {
        let i1 = crate::proofs::a1i(&self.env, &mut c3, inst, tru)?;
        let p = crate::proofs::eqtrd(&self.env, &mut c3, Some(i1), Some(sp))?.unwrap();
        self.env.use_thm(&mut c3, "trud", &[p], &[], None)?
      }
      None => inst,
    };
    let mut sc: Scope = sc3;
    for (i, p) in params.iter().enumerate() {
      let e = c3.var(nk + i);
      let e = self.fix_param(&mut c3, meas, nats, i, e)?;
      sc.push((p.clone(), e));
    }
    // (a nested admission, a predicate another needs, restores ours: M9.1)
    let outer_call = self.st.self_call.replace((name.into(), SelfCall::Term(f_id, fs3.clone())));
    let saved_lam = (nl > 0).then(|| self.set_lam(&c3, nl));
    let user = self.build_body(&mut c3, body, &sc);
    if let Some(s) = saved_lam {
      self.restore_lam(s);
    }
    self.st.self_call = outer_call;
    let user = user?;
    let all3: Vec<E> = fs3.iter().copied().chain(vs.iter().copied()).collect();
    let fx = c3.app(&self.env, f_id, &all3)?;
    let target = crate::proofs::eq(&self.env, &mut c3, fx, user)?;
    let fdef = self.env.conv(&mut c3, target, eq2);
    self.env.add_thm(&format!("{mname}_def"), &mut c3, fdef, false)?;
    // (positions in the term's arguments, the function arguments first)
    match meas {
      Measure::Lex(o) => {
        self.st.lex.insert(f_id, o.clone());
      }
      Measure::Expr { .. } => {
        self.st.explicit.insert(f_id, meas.clone());
      }
      Measure::Group { .. } => {}
      _ => {
        self.st.measured.insert(f_id, nk + k);
      }
    }
    Ok(DefInfo { term: f_id, recursive: true })
  }

  /// The `k`-th argument of a recursive call `g @ tuple`.
  fn call_arg(&self, cx: &mut Ctx, tuple: E, k: usize, n: usize) -> KResult<E> {
    let mut e = tuple;
    for _ in 0..k {
      let Node::App(_, xs) = cx.node(e).clone() else { return kerr("bad call tuple") };
      e = xs[1];
    }
    if k < n - 1 {
      let Node::App(_, xs) = cx.node(e).clone() else { return kerr("bad call tuple") };
      e = xs[0];
    }
    Ok(e)
  }

  #[allow(clippy::too_many_arguments)]
  fn fn_eq(&mut self, name: &str, fn_id: u32, params: &[Sym], meas: &Measure, nats: &[bool], n: usize, obj: u8, fun: u8, body: &Body<'_>, nl: usize) -> KResult<()> {
    let k = meas.k();
    let env_name = format!("{}_eq", self.env.terms[fn_id as usize].name);
    let mut v2 = self.rec_fun_vars();
    v2.push(VarInfo { name: "x".into(), sort: obj, bound: true });
    // (the body's function terms bind the statement's variables `w w1 ..`)
    if nl > 0 {
      v2.extend(Logic::lam_var_infos(nl, obj));
    }
    let mut c2 = Ctx::new(&self.env, v2);
    let saved_lam = (nl > 0).then(|| self.set_lam(&c2, nl));
    let r = self.fn_eq_in(&mut c2, name, fn_id, params, meas, nats, n, fun, body, k, &env_name);
    if let Some(s) = saved_lam {
      self.restore_lam(s);
    }
    r
  }

  #[allow(clippy::too_many_arguments)]
  fn fn_eq_in(&mut self, c2: &mut Ctx, name: &str, fn_id: u32, params: &[Sym], meas: &Measure, nats: &[bool], n: usize, fun: u8, body: &Body<'_>, k: usize, env_name: &str) -> KResult<()> {
    let obj = self.obj();
    let xx = c2.var(self.st.rec_keys.len());
    let (sc2, fs2) = self.rec_scope(c2);
    let r = c2.app(&self.env, fn_id, &fs2)?;
    let gd = c2.dummy(fun);
    let vd = c2.dummy(obj);
    let yd = c2.dummy(obj);
    let zd = c2.dummy(obj);
    let mut pv: Scope = sc2;
    for (i, p) in params.iter().enumerate() {
      let e = self.proj(c2, xx, i, n)?;
      let e = self.fix_param(c2, meas, nats, i, e)?;
      pv.push((p.clone(), e));
    }
    let m_body = self.meas_body(c2, meas, vd, n)?;
    let m = c2.app_n(&self.env, "lam", &[vd, m_body])?;
    // (a nested admission, a predicate another needs, restores ours: M9.1)
    let outer_call = self.st.self_call.replace((name.into(), SelfCall::App(gd)));
    let b = self.build_body(c2, body, &pv);
    self.st.self_call = outer_call;
    let b = b?;
    let mut memo = HashMap::new();
    let c_r = crate::proofs::replace(&self.env, c2, b, gd, r, &mut memo)?;
    let wf = c2.app_n(&self.env, "wfrec", &[gd, xx, m, b])?;
    let env = &self.env;
    // R == wfrec ..: by unfolding R
    let feq = c2.app_n(env, "feq", &[r, wf])?;
    let fid = env.use_thm(c2, "feqid", &[], &[("f", r)], None)?;
    let h_r = env.conv(c2, feq, fid);
    // beta: m @ t = ACL2_COUNT (proj_k t)
    let beta = |lg: &Self, cx: &mut Ctx, t: E| -> KResult<P> {
      let (_, s) = crate::proofs::subst_eq(&lg.env, cx, vd, t, m_body)?;
      lg.env.use_thm(cx, "lam_betai", &[s], &[], None)
    };
    let pxk = self.proj(c2, xx, k, n)?;
    let bx = beta(self, c2, xx)?;
    let mx_body = rhs_of_eq(&self.env, c2, c2.concl(bx))?;
    let ord_mx = self.ordinal_pf(c2, mx_body)?;
    let e1 = self.env.use_mp(c2, "E0_ORDINALPeq", &[bx])?;
    let e2 = self.env.use_mp(c2, "holdseq", &[e1])?;
    let ordx = self.env.use_thm(c2, "mpbir", &[e2, ord_mx], &[], None)?;
    // H: A. y (g @ y = IF (m @ y < m @ x) (R @ y) NIL)
    let env = &self.env;
    let gy = c2.app_n(env, "app", &[gd, yd])?;
    let my = c2.app_n(env, "app", &[m, yd])?;
    let mx = c2.app_n(env, "app", &[m, xx])?;
    let lt = c2.app_n(env, "E0_ORD_LT", &[my, mx])?;
    let ry = c2.app_n(env, "app", &[r, yd])?;
    let nil = c2.app_n(env, "NIL", &[])?;
    let ifx = c2.app_n(env, "IF", &[lt, ry, nil])?;
    let eqh = c2.app_n(env, "eq", &[gy, ifx])?;
    let h = c2.app_n(env, "al", &[yd, eqh])?;
    let cx0 = crate::proofs::Context::of(env, c2, h)?;
    let st = RecState { gd, r, m, xx, yd, h, k, n, pxk, beta_x: bx, m_body, vd, meas: meas.clone() };
    let h2 = match self.prove_body(c2, &cx0, b, &st, &mut HashMap::new())? {
      Some(p) => p,
      None => return kerr(format!("{name}: no recursive call found")),
    };
    let fn_eq = self.env.use_thm(c2, "wfrec_eq", &[h_r, ordx, h2], &[("g", gd), ("x", xx), ("y", yd), ("z", zd)], None)?;
    let _ = c_r;
    self.env.add_thm(env_name, c2, fn_eq, true)?;
    Ok(())
  }

  /// `G -> b = b[g := R]` for a part `b` of the body, by its structure, with
  /// each recursive call justified by the measure.
  fn prove_body(&mut self, cx: &mut Ctx, c: &crate::proofs::Context, b: E, st: &RecState, memo: &mut HashMap<E, E>) -> KResult<Option<P>> {
    use crate::proofs as pf;
    if !pf::contains(cx, b, st.gd) {
      return Ok(None);
    }
    let Node::App(t, args) = cx.node(b).clone() else { return Ok(None) };
    let env_app = self.env.term_id("app");
    let env_if = self.env.term_id("IF");
    if t == env_app && args[0] == st.gd {
      // a recursive call g @ tup
      let tup = args[1];
      // its arguments holding a recursive call (the result of an earlier
      // call, bound by a test that governs this one): those first, then this
      // call at the arguments so rewritten (its measure does not depend on them)
      if pf::contains(cx, tup, st.gd) {
        let Some(pt) = self.prove_body(cx, c, tup, st, memo)? else { return kerr("internal: a call's arguments") };
        let concl = match cx.node(cx.concl(pt)) {
          Node::App(t, xs) if *t == self.env.term_id("im") => xs[1],
          _ => cx.concl(pt),
        };
        let tup2 = rhs_of_eq(&self.env, cx, concl)?;
        let (call2, p1) = pf::cong_app(&self.env, cx, c.g, t, &args, &[None, Some((tup2, pt))])?;
        let Some(p2) = self.prove_body(cx, c, call2, st, memo)? else { return kerr("internal: a recursive call") };
        return Ok(pf::eqtrd(&self.env, cx, Some(p1), Some(p2))?);
      }
      if let Measure::Nat { thms, .. } | Measure::Expr { thms, .. } | Measure::Group { thms, .. } = &st.meas {
        return self.measured_call(cx, c, st, tup, thms);
      }
      if let Measure::Lex(o) = &st.meas {
        let n = st.n;
        let cs: Vec<E> = (0..n).map(|i| self.call_arg(cx, tup, i, n)).collect::<KResult<_>>()?;
        let xs: Vec<E> = (0..n).map(|i| self.proj(cx, st.xx, i, n)).collect::<KResult<_>>()?;
        let Some(lt) = self.lex_lt(cx, c, o, &cs, &xs)? else { return kerr("the recursive call is not under a test that its argument is a cons") };
        let (_, s) = pf::subst_eq(&self.env, cx, st.vd, tup, st.m_body)?;
        let bt = self.env.use_thm(cx, "lam_betai", &[s], &[], None)?;
        let bt_rhs = rhs_of_eq(&self.env, cx, cx.concl(bt))?;
        let bt = pf::a1i(&self.env, cx, bt, c.g)?;
        let h1 = match pf::proj_simp(&self.env, cx, c.g, bt_rhs)? {
          Some((_, sp)) => pf::eqtrd(&self.env, cx, Some(bt), Some(sp))?.unwrap(),
          None => bt,
        };
        let h2 = pf::a1i(&self.env, cx, st.beta_x, c.g)?;
        let ord = self.env.use_thm(cx, "ord_lt_m", &[h1, h2, lt], &[], None)?;
        return self.rec_call(cx, c, st, tup, ord);
      }
      let arg = self.call_arg(cx, tup, st.k, st.n)?;
      let Some(chain) = accessor_chain(&self.env, cx, arg, st.pxk) else { return kerr("internal: recursive call argument does not shrink") };
      // the guard: the innermost accessor's argument is a cons
      let consp = cx.app_n(&self.env, "CONSP", &[st.pxk])?;
      let Some(gpf) = c.holds_fact(&self.env, cx, consp)? else { return kerr("the recursive call is not under a test that its argument is a cons") };
      let (first, rest) = chain.split_first().unwrap();
      let mut lt = self.env.use_thm(cx, if *first == "CAR" { "lt_CAR" } else { "lt_CDR" }, &[gpf], &[], None)?;
      for a in rest {
        lt = self.env.use_thm(cx, if *a == "CAR" { "lt_CAR_trans" } else { "lt_CDR_trans" }, &[lt], &[], None)?;
      }
      // m @ tup = ACL2_COUNT arg, and m @ x = ACL2_COUNT (proj_k x)
      let (_, s) = pf::subst_eq(&self.env, cx, st.vd, tup, st.m_body)?;
      let bt = self.env.use_thm(cx, "lam_betai", &[s], &[], None)?;
      let bt_rhs = rhs_of_eq(&self.env, cx, cx.concl(bt))?;
      let tru = c.g;
      let bt = pf::a1i(&self.env, cx, bt, tru)?;
      let h1 = match pf::proj_simp(&self.env, cx, c.g, bt_rhs)? {
        Some((to, sp)) => {
          if to != cx.app_n(&self.env, "ACL2_COUNT", &[arg])? {
            return kerr("internal: measure at the call does not reduce to the argument");
          }
          pf::eqtrd(&self.env, cx, Some(bt), Some(sp))?.unwrap()
        }
        None => bt,
      };
      let h2 = pf::a1i(&self.env, cx, st.beta_x, c.g)?;
      let ord = self.env.use_thm(cx, "ord_lt_count", &[h1, h2, lt], &[], None)?;
      return self.rec_call(cx, c, st, tup, ord);
    }
    if t == env_if && !pf::contains(cx, args[0], st.gd) {
      let ht = pf::holds(&self.env, cx, args[0])?;
      let nht = pf::not(&self.env, cx, ht)?;
      let ct = c.extend(&self.env, cx, ht)?;
      let cf = c.extend(&self.env, cx, nht)?;
      let pb = match self.prove_body(cx, &ct, args[1], st, memo)? {
        Some(p) => p,
        None => pf::refl(&self.env, cx, ct.g, args[1])?,
      };
      let pc = match self.prove_body(cx, &cf, args[2], st, memo)? {
        Some(p) => p,
        None => pf::refl(&self.env, cx, cf.g, args[2])?,
      };
      return Ok(Some(self.env.use_thm(cx, "IF_cong", &[pb, pc], &[], None)?));
    }
    // any other term: congruence
    let mut subs = vec![];
    for &a in args.iter() {
      subs.push(match self.prove_body(cx, c, a, st, memo)? {
        Some(p) => Some((a, p)),
        None => None,
      });
    }
    // (the right sides are not needed: the lemma's conclusion is inferred)
    let subs: Vec<Option<(E, P)>> = subs.into_iter().map(|s| s.map(|(a, p)| (rhs_of_eq(&self.env, cx, cx.concl(p)).unwrap_or(a), p))).collect();
    Ok(Some(pf::cong_app(&self.env, cx, c.g, t, &args, &subs)?.1))
  }

  /// `G -> g @ t = R @ t` for a recursive call `g @ t`, given its measure decreases.
  fn rec_call(&mut self, cx: &mut Ctx, c: &crate::proofs::Context, st: &RecState, tup: E, ord: P) -> KResult<Option<P>> {
    use crate::proofs as pf;
    let hp = c.find(st.h).ok_or_else(|| KernelError("internal: H not in context".into()))?;
    let ri = self.env.use_thm(cx, "rec_inst", &[], &[("y", st.yd), ("g", st.gd), ("R", st.r), ("m", st.m), ("x", st.xx), ("t", tup)], None)?;
    let inst = self.env.use_thm(cx, "rsyl", &[hp, ri], &[], None)?;
    let rt = cx.app_n(&self.env, "app", &[st.r, tup])?;
    let nil = cx.app_n(&self.env, "NIL", &[])?;
    let ifh = self.env.use_thm(cx, "IF_hd", &[ord], &[("b", rt), ("c", nil)], None)?;
    Ok(Some(pf::eqtrd(&self.env, cx, Some(inst), Some(ifh))?.unwrap()))
  }

  /// The measure of a def at the argument tuple `v`.
  pub fn meas_body(&mut self, cx: &mut Ctx, meas: &Measure, v: E, n: usize) -> KResult<E> {
    match meas {
      Measure::Lex(o) => {
        let cs: Vec<E> = (0..n).map(|i| self.proj(cx, v, i, n)).collect::<KResult<_>>()?;
        self.lex_term(cx, o, &cs)
      }
      Measure::Expr { def, .. } => {
        let d: &'p Def = &self.prog.defs[def];
        let Some(me) = &d.measure else { return kerr(format!("{def} has no :measure")) };
        let mut sc: Scope = vec![];
        for (i, p) in d.params.iter().filter(|p| !p.ty.is_template()).enumerate() {
          let e = self.proj(cx, v, i, n)?;
          let e = self.fix_param(cx, meas, &[], i, e)?;
          sc.push((p.name.clone(), e));
        }
        let e = self.term(cx, me, &sc, &[])?;
        let e = self.nfix(cx, e)?;
        cx.app_n(&self.env, "ACL2_COUNT", &[e])
      }
      Measure::Group { defs, .. } => {
        // (each member's measure at its parameters' places in the flag
        // function's arguments: the first at m, the others the r's)
        let nm = defs.len();
        let mut es = vec![];
        for def in defs {
          let d: &'p Def = &self.prog.defs[def];
          let Some(me) = &d.measure else { return kerr(format!("{def} has no :measure")) };
          let mut sc: Scope = vec![];
          for (j, p) in d.params.iter().enumerate() {
            let e = self.proj(cx, v, if j == 0 { nm - 1 } else { nm + j - 1 }, n)?;
            let e = self.fix_typed(cx, &p.ty, e)?;
            sc.push((p.name.clone(), e));
          }
          es.push(self.term(cx, me, &sc, &[])?);
        }
        let mut e = es.pop().unwrap();
        while let Some(b) = es.pop() {
          let sel = self.proj(cx, v, es.len(), n)?;
          e = cx.app_n(&self.env, "IF", &[sel, b, e])?;
        }
        let e = self.nfix(cx, e)?;
        cx.app_n(&self.env, "ACL2_COUNT", &[e])
      }
      _ => {
        let pv = self.proj(cx, v, meas.k(), n)?;
        let pv = self.measured_arg(cx, meas, pv)?;
        cx.app_n(&self.env, "ACL2_COUNT", &[pv])
      }
    }
  }

  /// The lexicographic measure of the arguments `cs` in the order `o`:
  /// `(CONS (CONS .. (CONS 1 (ACL2_COUNT c_o1)) ..) (ACL2_COUNT c_on))`.
  pub fn lex_term(&self, cx: &mut Ctx, o: &[usize], cs: &[E]) -> KResult<E> {
    let mut e = cx.app_n(&self.env, "ONE", &[])?;
    for &i in o {
      let ci = cx.app_n(&self.env, "ACL2_COUNT", &[cs[i]])?;
      e = cx.app_n(&self.env, "CONS", &[e, ci])?;
    }
    Ok(e)
  }

  /// `holds (E0_ORDINALP e)` for a measure: an ACL2_COUNT, or a lexicographic one.
  pub fn ordinal_pf(&self, cx: &mut Ctx, e: E) -> KResult<P> {
    let env = &self.env;
    let Node::App(t, xs) = cx.node(e).clone() else { return kerr("internal: not a measure") };
    if t == env.term_id("ACL2_COUNT") {
      return env.use_thm(cx, "ORDINALP_COUNT", &[], &[("a", xs[0])], None);
    }
    if t != env.term_id("CONS") {
      return kerr("internal: not a measure");
    }
    let Node::App(tc, cc) = cx.node(xs[1]).clone() else { return kerr("internal: not a measure") };
    if tc != env.term_id("ACL2_COUNT") {
      return kerr("internal: not a measure");
    }
    let (h1, h2) = match cx.node(xs[0]).clone() {
      Node::App(t1, _) if t1 == env.term_id("ONE") => (env.use_thm(cx, "ORDINALP_ONE", &[], &[], None)?, env.use_thm(cx, "ONE_ne_0", &[], &[], None)?),
      Node::App(t1, ys) if t1 == env.term_id("CONS") => (self.ordinal_pf(cx, xs[0])?, env.use_thm(cx, "CONS_ne_0", &[], &[("a", ys[0]), ("b", ys[1])], None)?),
      _ => return kerr("internal: not a measure"),
    };
    env.use_thm(cx, "lex_ordp", &[h1, h2], &[("c", cc[0])], None)
  }

  /// `G -> holds (LT (ACL2_COUNT a) (ACL2_COUNT base))` for a CAR/CDR chain `a`
  /// of `base`, under the fact that `base` is a cons.
  pub fn chain_lt(&self, cx: &mut Ctx, c: &crate::proofs::Context, a: E, base: E) -> KResult<Option<P>> {
    let env = &self.env;
    let Some(chain) = accessor_chain(env, cx, a, base) else { return Ok(None) };
    let consp = cx.app_n(env, "CONSP", &[base])?;
    let Some(gpf) = c.holds_fact(env, cx, consp)? else { return Ok(None) };
    let (first, rest) = chain.split_first().unwrap();
    let mut lt = env.use_thm(cx, if *first == "CAR" { "lt_CAR" } else { "lt_CDR" }, &[gpf], &[], None)?;
    for r in rest {
      lt = env.use_thm(cx, if *r == "CAR" { "lt_CAR_trans" } else { "lt_CDR_trans" }, &[lt], &[], None)?;
    }
    Ok(Some(lt))
  }

  /// `G -> holds (E0_ORD_LT M(cs) M(xs))` for the lexicographic measure M in
  /// the order `o`: the arguments before some position are the same, and the
  /// one there shrinks.
  pub fn lex_lt(&self, cx: &mut Ctx, c: &crate::proofs::Context, o: &[usize], cs: &[E], xs: &[E]) -> KResult<Option<P>> {
    let env = &self.env;
    let Some(lvl) = lex_level(env, cx, o, cs, xs) else { return Ok(None) };
    let Some(lt) = self.chain_lt(cx, c, cs[o[lvl]], xs[o[lvl]])? else { return Ok(None) };
    let a = self.lex_term(cx, &o[..lvl], xs)?;
    let ca = cx.app_n(env, "ACL2_COUNT", &[cs[o[lvl]]])?;
    let _ = ca;
    let mut p = env.use_thm(cx, "lex_lt_cdr", &[lt], &[("a", a)], None)?;
    for &j in &o[lvl + 1..] {
      let b = cx.app_n(env, "ACL2_COUNT", &[cs[j]])?;
      let d = cx.app_n(env, "ACL2_COUNT", &[xs[j]])?;
      p = env.use_thm(cx, "lex_lt_car", &[p], &[("b", b), ("d", d)], None)?;
    }
    Ok(Some(p))
  }

  /// A parameter's value inside a def admitted by a Nat measure: `nfix v` for a
  /// Nat (so that the measure obligations hold for all values), else v.
  fn fix_param(&mut self, cx: &mut Ctx, meas: &Measure, nats: &[bool], i: usize, e: E) -> KResult<E> {
    // (a group's members fix their own parameters: `member_body`)
    if let Measure::Group { .. } = meas {
      return Ok(e);
    }
    if let Measure::Expr { def, .. } = meas {
      let Some(ty) = self.prog.defs[def].params.iter().filter(|p| !p.ty.is_template()).nth(i).map(|p| p.ty.clone()) else { return Ok(e) };
      let Some(h) = self.type_hyp(cx, &ty, e)? else { return Ok(e) };
      let Some(d) = self.inhabitant(cx, &ty, &mut vec![])? else { return Ok(e) };
      return cx.app_n(&self.env, "IF", &[h, e, d]);
    }
    if !meas.fixed() || !nats.get(i).copied().unwrap_or(false) {
      return Ok(e);
    }
    self.nfix(cx, e)
  }

  /// A value of type `t`: the first constructor buildable without the type itself.
  pub fn inhabitant(&mut self, cx: &mut Ctx, t: &Ty, seen: &mut Vec<String>) -> KResult<Option<E>> {
    let Ty::Con(n, targs) = t else { return Ok(None) };
    match &**n {
      "Nat" | "Int" => return Ok(Some(cx.app_n(&self.env, "ZERO", &[])?)),
      "Bool" => return Ok(Some(self.bool(cx, false)?)),
      _ => {}
    }
    let key = Logic::type_key(t);
    let Some(d) = self.prog.types.get(n).cloned() else { return Ok(None) };
    if d.opaque || seen.contains(&key) {
      return Ok(None);
    }
    let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
    seen.push(key);
    for c in &d.ctors {
      let ctor = self.prog.ctors[c].clone();
      let mut args = vec![];
      for f in &ctor.fields {
        match self.inhabitant(cx, &crate::types::subst(&f.ty, &m), seen)? {
          Some(a) => args.push(a),
          None => break,
        }
      }
      if args.len() == ctor.fields.len() {
        seen.pop();
        return Ok(Some(self.ctor_term(cx, c, &args)?));
      }
    }
    seen.pop();
    Ok(None)
  }

  /// `(IF (AND (INTEGERP e) (NOT (LT e 0))) e 0)`.
  pub fn nfix(&mut self, cx: &mut Ctx, e: E) -> KResult<E> {
    let h = self.type_hyp(cx, &Ty::Con("Nat".into(), Vec::new().into()), e)?.unwrap();
    let z = cx.app_n(&self.env, "ZERO", &[])?;
    cx.app_n(&self.env, "IF", &[h, e, z])
  }

  /// What the measure counts of the measured argument: itself, or its nfix.
  fn measured_arg(&mut self, cx: &mut Ctx, meas: &Measure, e: E) -> KResult<E> {
    if meas.fixed() {
      self.nfix(cx, e)
    } else {
      Ok(e)
    }
  }

  /// The termination obligations of admitting `name` with the Nat measure on
  /// argument k: in a context over the argument tuple `x`, one statement per
  /// recursive call, `(IMPLIES g1 .. (LT (ACL2_COUNT (nfix a_k)) (ACL2_COUNT (nfix x_k))))`
  /// with the call's governing tests g_i.
  pub fn measure_obligations(&mut self, name: &str, meas: &Measure) -> KResult<(Ctx, Vec<E>)> {
    let d: &'p Def = &self.prog.defs[name];
    let body = d.body.as_ref().unwrap();
    // (function and interface parameters are function variables of the statement, not places of `x`)
    let params: Vec<Sym> = d.params.iter().filter(|p| !p.ty.is_template()).map(|p| p.name.clone()).collect();
    let nats: Vec<bool> = d.params.iter().filter(|p| !p.ty.is_template()).map(|p| matches!(&p.ty, Ty::Con(t, a) if a.is_empty() && &**t == "Nat")).collect();
    let keys = self.template_keys(&d.params);
    let saved = std::mem::replace(&mut self.st.rec_keys, keys);
    let r = self.measure_obligations_of(name, &params, &nats, &Body::Provable(body), meas);
    self.st.rec_keys = saved;
    r
  }

  /// As [`Logic::measure_obligations`], for a def given by its parameters and body.
  pub fn measure_obligations_of(&mut self, name: &str, params: &[Sym], nats: &[bool], body: &Body<'_>, meas: &Measure) -> KResult<(Ctx, Vec<E>)> {
    let n = params.len();
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    // (a governing test's function terms bind the statement's `w w1 ..`)
    let nl = match body {
      Body::Provable(e) => crate::elab::fun_depth(e),
      Body::Built(_) => 0,
    };
    let mut vars = self.rec_fun_vars();
    let nk = vars.len();
    vars.push(VarInfo { name: "x".into(), sort: obj, bound: false });
    if nl > 0 {
      vars.extend(Logic::lam_var_infos(nl, obj));
    }
    let mut cx = Ctx::new(&self.env, vars);
    let x = cx.var(nk);
    let g = cx.dummy(fun);
    let (mut sc, _) = self.rec_scope(&cx);
    for (i, p) in params.iter().enumerate() {
      let e = self.proj(&mut cx, x, i, n)?;
      let e = self.fix_param(&mut cx, meas, nats, i, e)?;
      sc.push((p.clone(), e));
    }
    // (a nested admission, a predicate another needs, restores ours: M9.1)
    let outer_call = self.st.self_call.replace((name.into(), SelfCall::App(g)));
    let saved_lam = (nl > 0).then(|| self.set_lam(&cx, nl));
    let b = self.build_body(&mut cx, body, &sc);
    if let Some(s) = saved_lam {
      self.restore_lam(s);
    }
    self.st.self_call = outer_call;
    let b = b?;
    let mut calls = vec![];
    collect_calls(&self.env, &cx, b, g, &mut vec![], &mut calls);
    let bx = self.meas_body(&mut cx, meas, x, n)?;
    let tru = cx.app_n(&self.env, "tru", &[])?;
    let mut out = vec![];
    for (tup, govs) in calls {
      let at = self.meas_body(&mut cx, meas, tup, n)?;
      let at = match crate::proofs::proj_simp(&self.env, &mut cx, tru, at)? {
        Some((to, _)) => to,
        None => at,
      };
      let mut s = cx.app_n(&self.env, "LT", &[at, bx])?;
      for &(t, pos) in govs.iter().rev() {
        // a test holding a recursive call (`(match (f st c1 n) .. (f st1 c2 n))`)
        // is left out: the def is not defined yet, and the obligation without
        // it is stronger. The call in the test has its own obligation.
        if crate::proofs::contains(&cx, t, g) {
          continue;
        }
        let h = if pos { t } else { cx.app_n(&self.env, "NOT", &[t])? };
        s = cx.app_n(&self.env, "IMPLIES", &[h, s])?;
      }
      out.push(s);
    }
    Ok((cx, out))
  }

  /// Admit `name` (recursive, parameters fixed) with a Nat or explicit
  /// measure, its obligations proved by the measure's theorems.
  pub fn admit_measured(&mut self, name: &str, meas: Measure) -> KResult<DefInfo> {
    let d: &'p Def = &self.prog.defs[name];
    let body = d.body.as_ref().unwrap();
    let params: Vec<Sym> = d.params.iter().filter(|p| !p.ty.is_template()).map(|p| p.name.clone()).collect();
    let nats: Vec<bool> = d.params.iter().filter(|p| !p.ty.is_template()).map(|p| matches!(&p.ty, Ty::Con(t, a) if a.is_empty() && &**t == "Nat")).collect();
    let mname = format!("c_{}", mangle(name));
    let fn_name = format!("{mname}_fn");
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    let keys = self.template_keys(&d.params);
    let saved = std::mem::replace(&mut self.st.rec_keys, keys);
    let info = self.try_admit_rec(name, &mname, &fn_name, &params, &meas, &nats, params.len(), obj, fun, &Body::Provable(body));
    self.st.rec_keys = saved;
    let info = info?;
    self.st.defs.insert(name.into(), info.clone());
    Ok(info)
  }

  /// Admit a def given by its parameters (all Nats) and body, with a Nat measure.
  pub fn admit_measured_of(&mut self, name: &str, mname: &str, params: &[Sym], body: &Body<'_>, meas: Measure) -> KResult<DefInfo> {
    let nats = vec![true; params.len()];
    let fn_name = format!("{mname}_fn");
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    self.try_admit_rec(name, mname, &fn_name, params, &meas, &nats, params.len(), obj, fun, body)
  }

  /// The body of Nat division (`/`) or remainder (`%`) of `a` by `b`, as the
  /// JS's `natDiv`: one test for the base case, `(or (= b 0) (< a b))`, so
  /// that a call opens only when it is decided.
  pub fn div_body(div: bool) -> Body<'static> {
    Body::Built(std::rc::Rc::new(move |lg: &mut Logic<'_>, cx: &mut Ctx, xs: &[E]| -> KResult<E> {
      let (a, b) = (xs[0], xs[1]);
      let env = &lg.env;
      let zero = cx.app_n(env, "ZERO", &[])?;
      let t = cx.app_n(env, "T", &[])?;
      let b0 = cx.app_n(env, "EQUAL", &[b, zero])?;
      let lt = cx.app_n(env, "LT", &[a, b])?;
      let base = cx.app_n(env, "IF", &[b0, t, lt])?;
      let d = lg.prim(cx, Prim::Sub, &[a, b], true)?;
      let rec = lg.call_self(cx, &[d, b])?;
      let env = &lg.env;
      let (stop, more) = if div {
        let one = cx.app_n(env, "ONE", &[])?;
        (zero, cx.app_n(env, "BINARY_PLUS", &[one, rec])?)
      } else {
        (a, rec)
      };
      cx.app_n(env, "IF", &[base, stop, more])
    }))
  }

  /// A checkpoint of the logic (to undo a failed admission).
  pub fn checkpoint(&self) -> ((usize, usize, usize), HashMap<String, u32>) { (self.env.snapshot(), self.st.tags.clone()) }
  pub fn rollback(&mut self, c: ((usize, usize, usize), HashMap<String, u32>)) {
    self.restore(c.0);
    self.st.tags = c.1;
  }

  /// Undo the terms and theorems added since `snap` (an [`Env::snapshot`]),
  /// and forget what this logic built among them: defs, type predicates, size
  /// functions, tags, measures. A cache kept past the rollback would name a
  /// term that is gone (a type predicate first built inside a failed proof
  /// attempt, then applied by the next one).
  pub fn restore(&mut self, snap: (usize, usize, usize)) {
    self.env.restore(snap);
    let (nt, nh) = (snap.0 as u32, snap.1 as u32);
    self.st.tags.retain(|_, t| *t < nt);
    self.st.defs.retain(|_, d| d.term < nt);
    self.st.measured.retain(|t, _| *t < nt);
    self.st.pred_types.retain(|(_, t)| *t < nt);
    self.st.nfun.retain(|t, _| *t < nt);
    self.st.lex.retain(|t, _| *t < nt);
    self.st.explicit.retain(|t, m| *t < nt && !matches!(m, Measure::Nat { thms, .. } | Measure::Expr { thms, .. } if thms.iter().any(|h| *h >= nh)));
    self.st.preds.retain(|_, p| p.is_none_or(|p| p < nt));
    self.st.sizes.retain(|_, s| s.is_none_or(|(t, _)| t < nt));
    self.st.divs.retain(|_, t| *t < nt);
  }

  /// A recursive call under the Nat measure: `G -> g @ t = R @ t`, its
  /// decrease by an obligation theorem whose governing tests are facts.
  fn measured_call(&mut self, cx: &mut Ctx, c: &crate::proofs::Context, st: &RecState, tup: E, thms: &[u32]) -> KResult<Option<P>> {
    use crate::proofs as pf;
    let env = &self.env;
    let (_, s) = pf::subst_eq(env, cx, st.vd, tup, st.m_body)?;
    let bt = env.use_thm(cx, "lam_betai", &[s], &[], None)?;
    let bt_rhs = rhs_of_eq(env, cx, cx.concl(bt))?;
    let bt = pf::a1i(env, cx, bt, c.g)?;
    let (to, h1) = match pf::proj_simp(env, cx, c.g, bt_rhs)? {
      Some((to, sp)) => (to, pf::eqtrd(env, cx, Some(bt), Some(sp))?.unwrap()),
      None => (bt_rhs, bt),
    };
    let Some(p) = self.obligation_lt(cx, c, thms, st.xx, to)? else { return kerr("internal: no measure theorem for a recursive call") };
    let env = &self.env;
    let h2 = pf::a1i(env, cx, st.beta_x, c.g)?;
    let ord = env.use_thm(cx, "ord_lt_count", &[h1, h2, p], &[], None)?;
    self.rec_call(cx, c, st, tup, ord)
  }

  /// `G -> holds (LT to M(x))` by one of a measure's obligation theorems at
  /// `x`, its governing tests facts of the context (`(NOT t)` as `~ holds t`).
  pub fn obligation_lt(&self, cx: &mut Ctx, c: &crate::proofs::Context, thms: &[u32], xx: E, to: E) -> KResult<Option<P>> {
    use crate::proofs as pf;
    let env = &self.env;
    let (imp, lt_t, not_t) = (env.term_id("IMPLIES"), env.term_id("LT"), env.term_id("NOT"));
    'thm: for &id in thms {
      // (the binders of function terms in its tests: those of this context)
      let th = &env.thms[id as usize];
      let mut sub: Vec<(&str, E)> = vec![("x", xx)];
      // (its function variables, a def's function and interface parameters: those of this context, by name)
      for (i, n) in th.var_names.iter().enumerate() {
        if n != "x" && !th.args[i].bound {
          if let Some(j) = cx.vars.iter().position(|v| v.name == *n) {
            sub.push((n.as_str(), cx.var(j)));
          }
        }
      }
      if let Some((_, w)) = self.st.lam_var.filter(|(cid, _)| *cid == cx.id) {
        for (i, n) in th.var_names.iter().enumerate() {
          if let Some(k) = th.lam_var(i) {
            sub.push((n.as_str(), if k == 0 { w } else { self.st.lam_more.get(k - 1).copied().unwrap_or(w) }));
          }
        }
      }
      let p0 = env.use_thm(cx, &th.name.clone(), &[], &sub, None)?;
      let mut p = pf::a1i(env, cx, p0, c.g)?;
      loop {
        let hold = match cx.node(cx.concl(p)) {
          Node::App(_, xs) => xs[1],
          _ => unreachable!(),
        };
        let Node::App(_, hx) = cx.node(hold).clone() else { unreachable!() };
        let Node::App(t, ys) = cx.node(hx[0]).clone() else { continue 'thm };
        if t == imp {
          let a = ys[0];
          let pa = match c.holds_fact(env, cx, a)? {
            Some(q) => q,
            None => match cx.node(a).clone() {
              Node::App(nt, zs) if nt == not_t => {
                let hz = pf::holds(env, cx, zs[0])?;
                let nhz = pf::not(env, cx, hz)?;
                match c.find(nhz) {
                  Some(q) => env.use_thm(cx, "nhd_NOT", &[q], &[], None)?,
                  None => continue 'thm,
                }
              }
              _ => continue 'thm,
            },
          };
          p = env.use_thm(cx, "IMPLIES_mp", &[p, pa], &[], None)?;
          continue;
        }
        if t != lt_t || ys[0] != to {
          continue 'thm;
        }
        return Ok(Some(p));
      }
    }
    Ok(None)
  }

  /// `F_eqd (G) (a1 b1 .. an bn): (G -> a1 = b1) > .. > G -> F a1 .. an = F b1 .. bn`,
  /// the congruence lemma of a new term, for rewriting under it.
  fn add_eqd(&mut self, term: u32, n: usize) -> KResult<()> { self.add_eqd_f(term, 0, n) }

  /// The congruence lemma of a term with `k` leading function arguments
  /// (`f1` .., which stay) and `n` value arguments.
  fn add_eqd_f(&mut self, term: u32, k: usize, n: usize) -> KResult<()> {
    let wff = self.env.sort_id("wff");
    let obj = self.obj();
    let fun = self.env.sort_id("fun");
    let mut vars = vec![VarInfo { name: "G".into(), sort: wff, bound: false }];
    for j in 1..=k {
      vars.push(VarInfo { name: format!("f{j}"), sort: fun, bound: false });
    }
    for i in 1..=n {
      vars.push(VarInfo { name: format!("a{i}"), sort: obj, bound: false });
      vars.push(VarInfo { name: format!("b{i}"), sort: obj, bound: false });
    }
    let mut cx = Ctx::new(&self.env, vars);
    let g = cx.var(0);
    let fs: Vec<E> = (0..k).map(|j| cx.var(1 + j)).collect();
    let a0: Vec<E> = (0..n).map(|i| cx.var(1 + k + 2 * i)).collect();
    let b0: Vec<E> = (0..n).map(|i| cx.var(2 + k + 2 * i)).collect();
    let a: Vec<E> = a0.clone();
    let b: Vec<E> = b0.clone();
    let mut hyps = vec![];
    for i in 0..n {
      let eq = cx.app_n(&self.env, "eq", &[a[i], b[i]])?;
      let h = cx.app_n(&self.env, "im", &[g, eq])?;
      hyps.push(cx.add_hyp(h));
    }
    let fa_args: Vec<E> = fs.iter().chain(a.iter()).copied().collect();
    let fb_args: Vec<E> = fs.iter().chain(b.iter()).copied().collect();
    let fa = cx.app(&self.env, term, &fa_args)?;
    let fb = cx.app(&self.env, term, &fb_args)?;
    let ua = self.env.unfold(&mut cx, fa, None)?;
    // congruence through the unfolded body, with a_i rewritten to b_i
    let rw: HashMap<E, (E, crate::kernel::P)> = (0..n).map(|i| (a[i], (b[i], hyps[i]))).collect();
    let r = crate::proofs::congr(&self.env, &mut cx, g, ua, &rw)?;
    let pf = match r {
      Some((_, pf)) => pf,
      None => crate::proofs::refl(&self.env, &mut cx, g, ua)?,
    };
    let eq = cx.app_n(&self.env, "eq", &[fa, fb])?;
    let target = cx.app_n(&self.env, "im", &[g, eq])?;
    let pf = self.env.conv(&mut cx, target, pf);
    let name = format!("{}eqd", self.env.terms[term as usize].name);
    self.env.add_thm(&name, &mut cx, pf, true)?;
    Ok(())
  }
}

struct RecState {
  gd: E,
  r: E,
  m: E,
  xx: E,
  yd: E,
  h: E,
  k: usize,
  n: usize,
  pxk: E,
  beta_x: P,
  m_body: E,
  vd: E,
  meas: Measure,
}

/// The recursive calls `g @ tuple` of a body (as their tuples), with the tests governing them.
fn collect_calls(env: &Env, cx: &Ctx, e: E, g: E, govs: &mut Vec<(E, bool)>, out: &mut Vec<(E, Vec<(E, bool)>)>) {
  let Node::App(t, args) = cx.node(e).clone() else { return };
  if t == env.term_id("app") && args[0] == g {
    out.push((args[1], govs.clone()));
    collect_calls(env, cx, args[1], g, govs, out);
    return;
  }
  if t == env.term_id("IF") {
    collect_calls(env, cx, args[0], g, govs, out);
    govs.push((args[0], true));
    collect_calls(env, cx, args[1], g, govs, out);
    govs.pop();
    govs.push((args[0], false));
    collect_calls(env, cx, args[2], g, govs, out);
    govs.pop();
    return;
  }
  for &a in args.iter() {
    collect_calls(env, cx, a, g, govs, out);
  }
}

/// The position in the order `o` at which the call's arguments `cs` first
/// differ from the parameters `xs`, if the one there is a CAR/CDR chain of its parameter.
fn lex_level(env: &Env, cx: &Ctx, o: &[usize], cs: &[E], xs: &[E]) -> Option<usize> {
  for (lvl, &i) in o.iter().enumerate() {
    if cs[i] == xs[i] {
      continue;
    }
    return accessor_chain(env, cx, cs[i], xs[i]).map(|_| lvl);
  }
  None
}

/// The CAR/CDR names taking `base` to `e`, innermost first; None if `e` is not such a chain (or is `base`).
fn accessor_chain(env: &Env, cx: &Ctx, e: E, base: E) -> Option<Vec<&'static str>> {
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

/// How deeply function terms `(lam w ..)` nest in `e` (0: none): the number
/// of binders a statement about `e` needs ([`Logic::lam_var_infos`]).
pub fn lam_nesting(env: &Env, cx: &Ctx, e: E) -> usize {
  fn go(cx: &Ctx, lam: u32, e: E, memo: &mut HashMap<E, usize>) -> usize {
    if let Some(&d) = memo.get(&e) {
      return d;
    }
    let d = match cx.node(e) {
      Node::App(t, xs) if *t == lam => 1 + go(cx, lam, xs[1], memo),
      Node::App(_, xs) => xs.clone().iter().map(|&x| go(cx, lam, x, memo)).max().unwrap_or(0),
      _ => 0,
    };
    memo.insert(e, d);
    d
  }
  go(cx, env.term_id("lam"), e, &mut HashMap::new())
}

fn rhs_of_eq(env: &Env, cx: &Ctx, e: E) -> KResult<E> {
  match cx.node(e) {
    Node::App(t, args) if *t == env.term_id("eq") => Ok(args[1]),
    _ => kerr("expected an equation"),
  }
}

use crate::kernel::P;

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::Source;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  fn program(src: &str) -> Program {
    let mut p = Program::new();
    p.load_base().unwrap();
    p.load_file(&PathBuf::from("/t/main.provable"), &Mem(src.into())).unwrap();
    p
  }

  #[test]
  fn nonrecursive_defs_check() {
    let prog = program(
      "(deftype Color red green blue)
       (deftype Run (run (count Nat) (item Nat)))
       (defun double ((x Nat)) Nat (+ x x))
       (defun pred ((x Nat)) Nat (- x 1))
       (defun is-red ((c Color)) Bool (match c (red true) (_ false)))
       (defun bump ((r Run)) Run (match r ((run n x) (run (+ n 1) x))))
       (defun head-or ((xs (List Nat)) (d Nat)) Nat (match xs (nil d) ((cons h _) h)))
       (defun quad ((x Nat)) Nat (double (double x)))",
    );
    let mut lg = Logic::new(&prog).unwrap();
    for n in ["double", "pred", "is-red", "bump", "head-or", "quad"] {
      lg.admit(n).unwrap();
    }
    let dir = std::env::temp_dir().join(format!("provable-logic-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    assert!(lg.env.mm0_text().contains("def c_bump"));
  }
}

#[cfg(test)]
mod rec_tests {
  use super::*;
  use crate::elab::Source;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  #[test]
  fn recursive_defs_check() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog
      .load_file(
        &PathBuf::from("/t/main.provable"),
        &Mem("(deftype Tree leaf (node (left Tree) (val Nat) (right Tree)))
              (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
              (defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
              (defun in ((x Nat) (t Tree)) Bool (match t (leaf false) ((node l v r) (or (= x v) (in x l) (in x r)))))
              (deftype Run (run (count Nat) (item Nat)))
              (defun firsts ((rs (List Run))) (List Nat) (match rs (nil nil) ((cons (run n x) t) (cons n (firsts t)))))
              (defun runs-ok ((rs (List Run))) Bool
                (match rs
                  ((cons (run n x) (cons (run m y) t)) (and (> n 0) (not (= x y)) (runs-ok (cons (run m y) t))))
                  ((cons (run n _) nil) (> n 0))
                  (nil true)))
              (deftype Ex (lit (n Nat)) (add (a Ex) (b Ex)) (neg (e Ex)))
              (defun ev ((e Ex)) Nat (match e ((lit n) n) ((add a b) (+ (ev a) (ev b))) ((neg x) (ev x))))
              (defun nth0 ((xs (List Nat)) (i Nat)) Nat (match xs (nil 0) ((cons h t) (if (= i 0) h (nth0 t (- i 1))))))".into()),
      )
      .unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    for n in ["ln", "app", "in", "firsts", "runs-ok", "ev", "nth0"] {
      lg.admit(n).unwrap_or_else(|e| panic!("{n}: {}", e.0));
    }
    let dir = std::env::temp_dir().join(format!("provable-rec-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    assert!(lg.env.mm0_text().contains("theorem c_app_def"));
  }
}

#[cfg(test)]
mod pred_tests {
  use super::*;
  use crate::elab::Source;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  #[test]
  fn type_predicates_check() {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog
      .load_file(
        &PathBuf::from("/t/main.provable"),
        &Mem("(deftype Tree leaf (node (left Tree) (val Nat) (right Tree)))
              (deftype Run (run (count Nat) (item Nat)))
              (deftype Ex (lit (n Nat)) (add (a Ex) (b Ex)) (neg (e Ex)))".into()),
      )
      .unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    use crate::types::*;
    for t in [list_of(nat()), con("Tree", vec![]), list_of(con("Run", vec![])), con("Ex", vec![]), list_of(tv("A")), maybe_of(int())] {
      lg.recognizer(&t).unwrap_or_else(|e| panic!("{}: {}", Logic::type_key(&t), e.0)).expect("a predicate");
    }
    let dir = std::env::temp_dir().join(format!("provable-pred-test-{}", std::process::id()));
    let v = crate::verify::check(&lg.env.mmb_bytes(), &lg.env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    assert!(lg.env.mm0_text().contains("theorem p_List_Nat_def"));
  }
}

#[cfg(test)]
mod lit_tests {
  use super::{lit_name, lit_of_name};

  /// Different strings have different literal names, and a name gives its string back.
  #[test]
  fn lit_names_round_trip() {
    let all = ["", "x", "a-b", "a_b", "a b", "_2d_", "\u{e9}t\u{e9}", "A1"];
    for s in all {
      assert_eq!(lit_of_name(&lit_name(s)).as_deref(), Some(s));
    }
    let names: std::collections::HashSet<String> = all.iter().map(|s| lit_name(s)).collect();
    assert_eq!(names.len(), all.len());
    assert_eq!(lit_name("a-b"), "S_a_2d_b");
  }
}
