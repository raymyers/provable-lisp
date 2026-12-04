//! Elaboration: Canon source forms to a checked program.
//!
//! A [`Program`] holds the datatypes, definitions, interfaces, impls,
//! properties and proofs of a file and everything it imports, with every
//! expression type-checked and turned into a core [`Expr`]. Static errors are
//! [`CanonError`]s naming the definition at fault.

use crate::syntax::{node_key, read_spans, show, At, CanonError, Result, Sexp, Spans, Sym};
use crate::types::*;
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

mod fields;

/// Base, the standard library every Canon file sees.
pub const BASE_SOURCE: &str = include_str!("../../lib/base.provable");
pub const BASE_NAME: &str = "base.provable";

pub type FileId = usize;

// ---------------------------------------------------------------------------
// the core language

#[derive(Clone, Debug)]
pub struct Expr {
  pub k: ExprK,
  pub ty: Ty,
}

#[derive(Clone, Debug)]
pub enum ExprK {
  Var(Sym),
  Num(BigInt),
  Bool(bool),
  Str(Rc<str>),
  Ctor { name: Sym, args: Vec<Expr> },
  /// A call of a def, with its template arguments (function and interface
  /// parameters) and value arguments.
  Call { name: Sym, targs: Vec<Targ>, args: Vec<Expr> },
  /// A call of a function parameter.
  TCall { param: Sym, args: Vec<Expr> },
  /// A call of an interface parameter's method.
  ICall { param: Sym, iface: Sym, method: Sym, args: Vec<Expr> },
  /// `+ - * / % < <= > >= = and or not implies ?? size print`; `nty` is the
  /// numeric type of a comparison's arguments.
  Prim { op: Prim, args: Vec<Expr>, nty: Option<Ty> },
  If(Box<Expr>, Box<Expr>, Box<Expr>),
  Let { name: Sym, value: Box<Expr>, body: Box<Expr> },
  Match { scrut: Box<Expr>, clauses: Vec<Clause> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Prim {
  Add,
  Sub,
  Mul,
  Div,
  Mod,
  Lt,
  Le,
  Gt,
  Ge,
  Eq,
  And,
  Or,
  Not,
  Implies,
  Default,
  Size,
  Print,
}

impl Prim {
  pub fn name(self) -> &'static str {
    match self {
      Prim::Add => "+",
      Prim::Sub => "-",
      Prim::Mul => "*",
      Prim::Div => "/",
      Prim::Mod => "%",
      Prim::Lt => "<",
      Prim::Le => "<=",
      Prim::Gt => ">",
      Prim::Ge => ">=",
      Prim::Eq => "=",
      Prim::And => "and",
      Prim::Or => "or",
      Prim::Not => "not",
      Prim::Implies => "implies",
      Prim::Default => "??",
      Prim::Size => "size",
      Prim::Print => "print",
    }
  }
  fn arith(s: &str) -> Option<Prim> {
    Some(match s {
      "+" => Prim::Add,
      "-" => Prim::Sub,
      "*" => Prim::Mul,
      "/" => Prim::Div,
      "%" => Prim::Mod,
      _ => return None,
    })
  }
  fn compare(s: &str) -> Option<Prim> {
    Some(match s {
      "<" => Prim::Lt,
      "<=" => Prim::Le,
      ">" => Prim::Gt,
      ">=" => Prim::Ge,
      _ => return None,
    })
  }
}

/// A template argument: what is passed for a function or interface parameter.
#[derive(Clone, Debug)]
pub enum Targ {
  Def(Sym),
  Lam { params: Vec<Sym>, body: Box<Expr>, ty: Ty },
  /// A function parameter of the enclosing def, passed on.
  TParam(Sym),
  Impl(Sym),
  /// An interface parameter of the enclosing def, passed on.
  IParam(Sym),
}

impl Targ {
  pub fn name(&self) -> &str {
    match self {
      Targ::Def(n) | Targ::TParam(n) | Targ::Impl(n) | Targ::IParam(n) => n,
      Targ::Lam { .. } => "(fn ...)",
    }
  }
}

#[derive(Clone, Debug)]
pub struct Clause {
  pub pat: Pat,
  pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum Pat {
  Wild(Ty),
  Var(Sym, Ty),
  Ctor(Sym, Vec<Pat>, Ty),
}

impl Pat {
  pub fn ty(&self) -> &Ty {
    match self {
      Pat::Wild(t) | Pat::Var(_, t) | Pat::Ctor(_, _, t) => t,
    }
  }
  pub fn to_sexp(&self) -> Sexp {
    match self {
      Pat::Wild(_) => Sexp::sym("_"),
      Pat::Var(n, _) => Sexp::Sym(n.clone()),
      Pat::Ctor(n, a, _) if a.is_empty() => Sexp::Sym(n.clone()),
      Pat::Ctor(n, a, _) => {
        let mut v = vec![Sexp::Sym(n.clone())];
        v.extend(a.iter().map(Pat::to_sexp));
        Sexp::list(v)
      }
    }
  }
}

/// Visit every core node, lambda bodies included.
pub fn walk<'a>(e: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
  f(e);
  match &e.k {
    ExprK::Ctor { args, .. } | ExprK::Prim { args, .. } | ExprK::TCall { args, .. } | ExprK::ICall { args, .. } => {
      args.iter().for_each(|y| walk(y, f))
    }
    ExprK::Call { args, targs, .. } => {
      args.iter().for_each(|y| walk(y, f));
      for t in targs {
        if let Targ::Lam { body, .. } = t {
          walk(body, f);
        }
      }
    }
    ExprK::If(c, a, b) => {
      walk(c, f);
      walk(a, f);
      walk(b, f);
    }
    ExprK::Let { value, body, .. } => {
      walk(value, f);
      walk(body, f);
    }
    ExprK::Match { scrut, clauses } => {
      walk(scrut, f);
      clauses.iter().for_each(|c| walk(&c.body, f));
    }
    ExprK::Var(_) | ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => {}
  }
}

/// The field types written in a deftype's form.
fn field_type_forms(f: &Sexp) -> Vec<&Sexp> {
  let mut out = vec![];
  for c in f.as_list().map_or(&[][..], |l| l.get(2..).unwrap_or(&[])) {
    for fl in c.as_list().map_or(&[][..], |l| l.get(1..).unwrap_or(&[])) {
      if let Some(pair) = fl.as_list().filter(|l| l.len() == 2) {
        out.push(&pair[1]);
      }
    }
  }
  out
}

/// The variables of values a lambda's body mentions that it does not bind
/// (those it captures), in order of appearance.
pub fn lam_free_vals(params: &[Sym], body: &Expr) -> Vec<Sym> {
  let mut out = vec![];
  free_vals(body, &mut params.to_vec(), &mut out);
  out
}

/// The variables of values a term mentions that it does not bind (`bound`
/// at the start), in order of appearance.
fn free_vals(e: &Expr, bound: &mut Vec<Sym>, out: &mut Vec<Sym>) {
  match &e.k {
    ExprK::Var(n) => {
      if !bound.contains(n) && !out.contains(n) {
        out.push(n.clone());
      }
    }
    ExprK::Ctor { args, .. } | ExprK::Prim { args, .. } | ExprK::TCall { args, .. } | ExprK::ICall { args, .. } => args.iter().for_each(|y| free_vals(y, bound, out)),
    ExprK::Call { args, targs, .. } => {
      args.iter().for_each(|y| free_vals(y, bound, out));
      for t in targs {
        if let Targ::Lam { params, body, .. } = t {
          let n = bound.len();
          bound.extend(params.iter().cloned());
          free_vals(body, bound, out);
          bound.truncate(n);
        }
      }
    }
    ExprK::If(c, a, b) => {
      free_vals(c, bound, out);
      free_vals(a, bound, out);
      free_vals(b, bound, out);
    }
    ExprK::Let { name, value, body } => {
      free_vals(value, bound, out);
      bound.push(name.clone());
      free_vals(body, bound, out);
      bound.pop();
    }
    ExprK::Match { scrut, clauses } => {
      free_vals(scrut, bound, out);
      for c in clauses {
        let n = bound.len();
        pat_names(&c.pat, bound);
        free_vals(&c.body, bound, out);
        bound.truncate(n);
      }
    }
    ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => {}
  }
}

fn pat_names(p: &Pat, out: &mut Vec<Sym>) {
  match p {
    Pat::Var(n, _) => out.push(n.clone()),
    Pat::Ctor(_, ps, _) => ps.iter().for_each(|q| pat_names(q, out)),
    Pat::Wild(_) => {}
  }
}

/// How deeply `(fn ..)` lambdas nest in a term: 0 without one, 1 for a
/// lambda with none inside, and so on.
pub fn lam_depth(e: &Expr) -> usize {
  let mut d = 0;
  walk_shallow(e, &mut |t| {
    if let Targ::Lam { body, .. } = t {
      d = d.max(1 + lam_depth(body));
    }
  });
  d
}

/// How deeply the function terms of a term nest in the logic: as
/// [`lam_depth`], with a def or impl passed as a function one level (it is a
/// function term `(lam w (f ..))` there too).
pub fn fun_depth(e: &Expr) -> usize {
  let mut d = 0;
  walk_shallow(e, &mut |t| {
    d = d.max(match t {
      Targ::Lam { body, .. } => 1 + fun_depth(body),
      Targ::Def(_) | Targ::Impl(_) => 1,
      Targ::TParam(_) | Targ::IParam(_) => 0,
    });
  });
  d
}

/// Visit every template argument of a term, not inside lambda bodies.
fn walk_shallow(e: &Expr, f: &mut impl FnMut(&Targ)) {
  match &e.k {
    ExprK::Ctor { args, .. } | ExprK::Prim { args, .. } | ExprK::TCall { args, .. } | ExprK::ICall { args, .. } => args.iter().for_each(|y| walk_shallow(y, f)),
    ExprK::Call { args, targs, .. } => {
      targs.iter().for_each(&mut *f);
      args.iter().for_each(|y| walk_shallow(y, f));
    }
    ExprK::If(c, a, b) => {
      walk_shallow(c, f);
      walk_shallow(a, f);
      walk_shallow(b, f);
    }
    ExprK::Let { value, body, .. } => {
      walk_shallow(value, f);
      walk_shallow(body, f);
    }
    ExprK::Match { scrut, clauses } => {
      walk_shallow(scrut, f);
      clauses.iter().for_each(|c| walk_shallow(&c.body, f));
    }
    ExprK::Var(_) | ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => {}
  }
}

fn walk_mut(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
  f(e);
  match &mut e.k {
    ExprK::Ctor { args, .. } | ExprK::Prim { args, .. } | ExprK::TCall { args, .. } | ExprK::ICall { args, .. } => {
      args.iter_mut().for_each(|y| walk_mut(y, f))
    }
    ExprK::Call { args, targs, .. } => {
      args.iter_mut().for_each(|y| walk_mut(y, f));
      for t in targs {
        if let Targ::Lam { body, .. } = t {
          walk_mut(body, f);
        }
      }
    }
    ExprK::If(c, a, b) => {
      walk_mut(c, f);
      walk_mut(a, f);
      walk_mut(b, f);
    }
    ExprK::Let { value, body, .. } => {
      walk_mut(value, f);
      walk_mut(body, f);
    }
    ExprK::Match { scrut, clauses } => {
      walk_mut(scrut, f);
      clauses.iter_mut().for_each(|c| walk_mut(&mut c.body, f));
    }
    ExprK::Var(_) | ExprK::Num(_) | ExprK::Bool(_) | ExprK::Str(_) => {}
  }
}

fn walk_pat_mut(p: &mut Pat, f: &mut impl FnMut(&mut Ty)) {
  match p {
    Pat::Wild(t) | Pat::Var(_, t) => f(t),
    Pat::Ctor(_, args, t) => {
      f(t);
      args.iter_mut().for_each(|q| walk_pat_mut(q, f));
    }
  }
}

// ---------------------------------------------------------------------------
// the program

#[derive(Clone, Debug)]
pub struct Field {
  pub name: Sym,
  pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct Ctor {
  pub name: Sym,
  pub ty_name: Sym,
  pub index: usize,
  pub fields: Vec<Field>,
}

#[derive(Clone, Debug)]
pub struct TypeDef {
  pub name: Sym,
  pub params: Vec<Sym>,
  pub ctors: Vec<Sym>,
  pub builtin: bool,
  /// No constructors visible to Canon (numbers, Bool, String, IO).
  pub opaque: bool,
  pub file: Option<FileId>,
}

/// A type alias, `(defalias (Map K V) (List (Entry K V)))`: a name for its
/// expansion, which every type written in source gets in its place.
#[derive(Clone, Debug)]
pub struct Alias {
  pub name: Sym,
  pub params: Vec<Sym>,
  /// The expansion, with the aliases in it expanded.
  pub body: Ty,
  pub file: FileId,
}

#[derive(Clone, Debug)]
pub struct Param {
  pub name: Sym,
  pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct Def {
  pub name: Sym,
  pub params: Vec<Param>,
  pub ret: Ty,
  pub tvs: BTreeSet<Sym>,
  pub body: Option<Expr>,
  pub measure: Option<Expr>,
  pub file: FileId,
  pub io: bool,
  /// The recursive calls of the body, in source order (as call expressions).
  pub self_calls: usize,
  pub src_body: Option<Sexp>,
  /// The names of the function and interface parameters.
  pub templates: Vec<Sym>,
  pub impl_of: Option<Sym>,
  /// The defs of its `(mutual ..)` group, itself among them, in source
  /// order (empty for a def of its own). `self_calls` counts the calls of
  /// any of them.
  pub group: Vec<Sym>,
  /// A `defconstant`: a def without parameters that a bare name refers to.
  pub constant: bool,
}

impl Def {
  pub fn value_params(&self) -> impl Iterator<Item = &Param> { self.params.iter().filter(|p| !p.ty.is_template()) }
}

#[derive(Clone, Debug)]
pub struct Method {
  pub name: Sym,
  pub params: Vec<Param>,
  pub ret: Ty,
}

#[derive(Clone, Debug)]
pub struct Iface {
  pub name: Sym,
  pub tparams: Vec<Sym>,
  pub methods: Vec<Method>,
  pub props: Vec<Prop>,
  pub file: FileId,
}

impl Iface {
  pub fn method(&self, name: &str) -> Option<&Method> { self.methods.iter().find(|m| &*m.name == name) }
}

#[derive(Clone, Debug)]
pub struct Impl {
  pub name: Sym,
  pub iface: Sym,
  pub targs: Vec<Ty>,
  /// Method name to the def implementing it (`Impl.method`).
  pub methods: Vec<(Sym, Sym)>,
  pub file: FileId,
}

#[derive(Clone, Debug)]
pub struct Prop {
  pub name: Sym,
  pub short: Sym,
  pub params: Vec<Param>,
  pub body: Expr,
  pub file: FileId,
  pub tvs: BTreeSet<Sym>,
  pub iface: Option<Sym>,
  pub src: Sexp,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
  Type,
  Iface,
  Prop,
  /// A `deftest`: run, not proved.
  Test,
  /// The termination obligation of a def's `call`-th recursive call.
  Measure { def: Sym, call: usize },
  /// An impl's obligation to satisfy an interface property.
  Impl { impl_: Sym, prop: Sym },
}

/// A gate item, in source order.
#[derive(Clone, Debug)]
pub struct Item {
  pub kind: ItemKind,
  pub name: Sym,
  pub file: FileId,
  /// The top-level form of the file it comes from (an index into `FileInfo::forms`).
  pub form: usize,
}

#[derive(Clone, Debug)]
pub struct FileInfo {
  pub path: PathBuf,
  pub name: String,
  pub base: bool,
  pub uses: HashSet<Sym>,
  pub imports: Vec<FileId>,
  /// The file's top-level forms, as read (the incremental checker hashes them).
  pub forms: Vec<Sexp>,
  /// Where its forms are, for the errors found while proving ([`Program::place`]).
  pub spans: Option<std::rc::Rc<Spans>>,
}

/// Where file text comes from: the file system, or (in the browser) a table.
pub trait Source {
  fn read(&self, path: &Path) -> Option<String>;
}

pub struct FsSource;
impl Source for FsSource {
  fn read(&self, path: &Path) -> Option<String> { std::fs::read_to_string(path).ok() }
}

#[derive(Default, Clone)]
pub struct Program {
  pub types: HashMap<Sym, TypeDef>,
  pub aliases: HashMap<Sym, Alias>,
  pub ctors: HashMap<Sym, Ctor>,
  pub defs: HashMap<Sym, Def>,
  pub ifaces: HashMap<Sym, Iface>,
  pub impls: HashMap<Sym, Impl>,
  pub props: HashMap<Sym, Prop>,
  /// The `defthm`s: their options and hints (their proofs are the waterfall's).
  pub thms: HashMap<Sym, crate::hints::ThmSpec>,
  /// The `defthm`s whose options are in error (E020): each is open with its
  /// error, and the rest of the file is checked.
  pub thm_errors: HashMap<Sym, CanonError>,
  /// The defs with a lambda that captures a value of the def (a parameter, or
  /// a variable bound from one): the error a proof that needs the def's
  /// equation is open with (E016, at the first such lambda). The def runs.
  pub capture_errors: HashMap<Sym, CanonError>,
  /// The `deftest`s: statements that are run (on random values of their
  /// parameters, or once without any) and never proved, so they are no rules.
  pub tests: HashMap<Sym, Prop>,
  /// The editor's loading: a top-level form in error is left out (its error
  /// in `form_errors`), and the forms after it are loaded.
  pub tolerant: bool,
  /// The errors of the forms left out: the file, the form's index, the names it would define.
  pub form_errors: Vec<(FileId, usize, CanonError)>,
  /// The main file's reading error (an unclosed parenthesis, a stray one),
  /// when loading is tolerant: the forms before it are loaded.
  pub read_error: Option<CanonError>,
  broken: HashSet<Sym>,
  /// The names disabled by the `in-theory` events so far (each `defthm`
  /// keeps a copy in its `ThmSpec`).
  pub theory: std::collections::BTreeSet<String>,
  /// The order defs were defined in.
  pub def_order: Vec<Sym>,
  /// The `defthm`s of a `(mutual ..)` group: each member to the group's members, in order.
  pub thm_group: HashMap<Sym, Vec<Sym>>,
  /// The order impls were defined in (testing tries them in this order).
  pub impl_order: Vec<Sym>,
  pub items: Vec<Item>,
  pub files: Vec<FileInfo>,
  file_ids: HashMap<PathBuf, FileId>,
  loading: HashSet<PathBuf>,
  /// Every name defined anywhere in the files being loaded, for "used before
  /// its definition".
  all_names: HashSet<Sym>,
  /// The names of the types and aliases defined anywhere in the files being
  /// loaded, and each alias's form (to find an alias that refers to itself).
  type_names: HashSet<Sym>,
  alias_forms: HashMap<Sym, Sexp>,
  /// Each deftype's form, by name (an alias and a type recursive through each other).
  type_forms: HashMap<Sym, Sexp>,
  /// Aliases a deftype defined ahead of their own form, which they are
  /// recursive through (`(deftype Tree leaf (node (kids Forest)))` before
  /// `(defalias Forest (List Tree))`): their form then has nothing to do.
  early_aliases: HashSet<Sym>,
  /// Aliases whose form waits for a later deftype they are recursive
  /// through, which defines them (`(defalias Forest (List Tree))` before
  /// `(deftype Tree ..)`).
  deferred_aliases: HashSet<Sym>,
  pub metas: Metas,
  /// The names of the lemmas a failed theorem's `:suggest` offers, by
  /// statement (`report::suggest`; cleared for each theorem).
  pub suggested: HashMap<String, Sym>,
  /// The matches elaborated in the current def, theorem or term (scrutinee
  /// type, patterns, source form), for `check_matches`.
  matches: Vec<(Ty, Vec<Pat>, usize, Vec<(usize, String)>)>,
}

impl TypeScope for Program {
  fn type_arity(&self, name: &str) -> Option<usize> { self.types.get(name).map(|t| t.params.len()) }
  fn iface_arity(&self, name: &str) -> Option<usize> { self.ifaces.get(name).map(|i| i.tparams.len()) }
  fn alias(&self, name: &str) -> Option<(&[Sym], &Ty)> { self.aliases.get(name).map(|a| (&a.params[..], &a.body)) }
  fn later(&self, name: &str) -> bool { self.type_names.contains(name) }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LocalKind {
  Val,
  Fn,
  Iface,
}

#[derive(Clone, Debug)]
struct Local {
  ty: Ty,
  kind: LocalKind,
}

fn local_of(ty: &Ty) -> Local {
  let kind = match ty {
    Ty::Fn(..) => LocalKind::Fn,
    Ty::Iface(..) => LocalKind::Iface,
    _ => LocalKind::Val,
  };
  Local { ty: ty.clone(), kind }
}

/// Names in scope, innermost last.
#[derive(Clone, Default)]
struct Scope(Vec<(Sym, Local)>);

impl Scope {
  fn get(&self, n: &str) -> Option<&Local> { self.0.iter().rev().find(|(m, _)| &**m == n).map(|(_, l)| l) }
  fn has(&self, n: &str) -> bool { self.get(n).is_some() }
  fn with(&self, n: Sym, l: Local) -> Scope {
    let mut s = self.clone();
    s.0.push((n, l));
    s
  }
}

/// The context of an expression: the definition it belongs to.
#[derive(Clone)]
struct Cx {
  where_: Sym,
  /// The def being defined (for recursion), with its template parameters.
  self_: Option<(Sym, Vec<Sym>)>,
  io: bool,
  iface: Option<Sym>,
  in_prop: bool,
  /// The defs of the `(mutual ..)` group being defined (their calls are recursive).
  group: Vec<Sym>,
  /// The parameters of the lambdas the expression is inside.
  lams: Vec<Sym>,
}

const SPECIAL: &[&str] = &[
  "if", "let", "match", "list", "and", "or", "not", "implies", "=", "+", "-", "*", "/", "%", "<", "<=", ">", ">=", "??",
  "size", "print", "fn", "do", "get", "change",
];

fn err(where_: &str, code: &'static str, msg: impl Into<String>) -> CanonError { CanonError::new(where_, code, msg) }

/// A name a definition may not take: a special form or built-in operator
/// (`size`, `print`, `+`, `if`, `not`, ..) or a Bool constant. A def or
/// constructor of such a name would never be called: the built-in wins.
fn reserved(n: &str, at: &Sexp) -> Result<()> {
  if SPECIAL.contains(&n) || n == "true" || n == "false" {
    return Err(err(n, "E011", format!("{n} is built in (a special form or operator), so a definition can't take its name; choose another, such as my-{n}")).about(at));
  }
  Ok(())
}

fn mk(k: ExprK, ty: Ty) -> Expr { Expr { k, ty } }

/// Give an error its source position (`:at`): the form it is about, else
/// the top-level form `top` it comes from. An error placed already keeps
/// its place.
fn locate(e: &mut CanonError, spans: &Spans, top: &Sexp, file: Option<&str>) {
  if e.at.is_none() {
    let Some(pos) = e.node.and_then(|n| spans.get(n)).or_else(|| spans.get(node_key(top))) else { return };
    let (line, col) = spans.line_col(pos);
    e.at = Some(At { file: file.map(str::to_string), line, col });
  }
  e.node = None;
}

/// A form, short enough for a message.
fn short(x: &Sexp) -> String {
  let s = show(x);
  if s.chars().count() <= 48 {
    return s;
  }
  match x.head() {
    Some(h) => format!("({h} ...)"),
    None => format!("{}...", s.chars().take(40).collect::<String>()),
  }
}

/// `n argument(s)`.
fn args_n(n: usize) -> String { format!("{n} argument{}", if n == 1 { "" } else { "s" }) }

/// The built-in operators that can be passed for a function parameter, with their arity.
const OPS: &[(&str, usize)] = &[
  ("+", 2), ("-", 2), ("*", 2), ("/", 2), ("%", 2), ("<", 2), ("<=", 2), (">", 2), (">=", 2), ("=", 2), ("and", 2), ("or", 2), ("not", 1),
];

/// The type a branch of a match or an if must have, and why (for the message).
#[derive(Clone)]
struct Want {
  ty: Ty,
  why: String,
}

/// The edit distance of two names (for "did you mean").
fn edit_distance(a: &str, b: &str) -> usize {
  let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
  let mut prev: Vec<usize> = (0..=b.len()).collect();
  for i in 1..=a.len() {
    let mut cur = vec![i; b.len() + 1];
    for j in 1..=b.len() {
      cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + usize::from(a[i - 1] != b[j - 1]));
    }
    prev = cur;
  }
  prev[b.len()]
}

fn is_io(t: &Ty) -> bool { matches!(t, Ty::Con(n, _) if &**n == "IO") }

impl Program {
  pub fn new() -> Program {
    let mut p = Program::default();
    p.builtin_types();
    p
  }

  fn builtin_types(&mut self) {
    let a = tv("A");
    let mut add = |name: &str, params: &[&str], ctors: Vec<(&str, Vec<(&str, Ty)>)>, opaque: bool| {
      let t = TypeDef {
        name: name.into(),
        params: params.iter().map(|&p| p.into()).collect(),
        ctors: ctors.iter().map(|(c, _)| (*c).into()).collect(),
        builtin: true,
        opaque,
        file: None,
      };
      self.types.insert(name.into(), t);
      for (index, (cn, fields)) in ctors.into_iter().enumerate() {
        let c = Ctor {
          name: cn.into(),
          ty_name: name.into(),
          index,
          fields: fields.into_iter().map(|(f, ty)| Field { name: f.into(), ty }).collect(),
        };
        self.ctors.insert(cn.into(), c);
      }
    };
    for n in ["Nat", "Int", "Bool", "String"] {
      add(n, &[], vec![], true);
    }
    add("IO", &["A"], vec![], true);
    add("Unit", &[], vec![("unit", vec![])], false);
    add("List", &["A"], vec![("nil", vec![]), ("cons", vec![("head", a.clone()), ("tail", list_of(a.clone()))])], false);
    add("Maybe", &["A"], vec![("none", vec![]), ("some", vec![("value", a)])], false);
  }

  pub fn file(&self, id: FileId) -> &FileInfo { &self.files[id] }

  // -------------------------------------------------------------------------
  // files

  pub fn load_base(&mut self) -> Result<FileId> {
    self.load_text(PathBuf::from(format!("<{BASE_NAME}>")), BASE_SOURCE, true, &FsSource)
  }

  /// Load a file and what it imports.
  pub fn load_file(&mut self, path: &Path, src: &impl Source) -> Result<FileId> {
    let path = absolute(path);
    if let Some(&id) = self.file_ids.get(&path) {
      return Ok(id);
    }
    let name = base_name(&path);
    if self.loading.contains(&path) {
      return Err(err(&name, "E015", format!("import cycle through {name}")));
    }
    let Some(text) = src.read(&path) else { return Err(err(&name, "E002", format!("no file {}", path.display()))) };
    self.load_text(path, &text, false, src)
  }

  fn load_text(&mut self, path: PathBuf, text: &str, base: bool, src: &impl Source) -> Result<FileId> {
    let name = if base { BASE_NAME.to_string() } else { base_name(&path) };
    // (a file loaded while another loads is imported: its errors name it)
    let imported = !self.loading.is_empty();
    let shown = imported.then(|| name.clone());
    self.loading.insert(path.clone());
    let read = read_spans(text, &name).or_else(|e| {
      // (the editor's loading: the forms before a reading error of the file itself)
      let at = e.at.clone().filter(|_| self.tolerant && !imported && !base);
      let Some(mut at) = at else { return Err(e) };
      // (an unclosed parenthesis is reported innermost first: back to the one that opens the form)
      let mut end = text.len();
      loop {
        let line_start: usize = text.split_inclusive('\n').take(at.line.saturating_sub(1)).map(str::len).sum();
        let mut off = text[line_start..].char_indices().nth(at.col.saturating_sub(1)).map_or(text.len(), |(i, _)| line_start + i);
        // (pythonic: a form cut short may still read, as another form: back to where it starts)
        if crate::doc::syntax_of(text) == crate::doc::Syntax::Pythonic {
          match crate::doc::form_start(text, off) {
            Some(s) => off = s,
            None => return Err(e),
          }
        }
        if off >= end {
          return Err(e);
        }
        end = off;
        match read_spans(&text[..end], &name) {
          Ok(r) => {
            self.read_error = Some(e);
            return Ok(r);
          }
          Err(e2) => match e2.at {
            Some(a) => at = a,
            None => return Err(e),
          },
        }
      }
    });
    let (forms, spans) = read.map_err(|mut e| {
      if let Some(a) = &mut e.at {
        a.file = shown.clone();
      }
      e
    })?;
    for f in &forms {
      self.note_type_name(f);
      if let Some(l) = f.as_list() {
        if let Some(n) = l.get(1).and_then(Sexp::as_sym) {
          self.all_names.insert(n.into());
        }
        // (the members of a mutual group)
        if f.head() == Some("mutual") {
          for m in &l[1..] {
            if let Some(n) = m.as_list().and_then(|ml| ml.get(1)).and_then(Sexp::as_sym) {
              self.all_names.insert(n.into());
            }
          }
        }
      }
    }
    let mut imports = vec![];
    for f in &forms {
      if f.head() == Some("import") {
        let l = f.as_list().unwrap();
        let Some(Sexp::Str(rel)) = l.get(1) else {
          return Err(err(&name, "E001", "import takes a file name in quotes").about(f)).map_err(|mut e| {
            locate(&mut e, &spans, f, shown.as_deref());
            e
          });
        };
        let dir = path.parent().map(Path::to_path_buf).unwrap_or_default();
        // (a missing file, or a cycle, is about this import)
        let r = self.load_file(&dir.join(&**rel), src).map_err(|mut e| {
          locate(&mut e, &spans, f, shown.as_deref());
          e
        });
        imports.push(r?);
      }
    }
    let id = self.files.len();
    self.files.push(FileInfo { path: path.clone(), name, base, uses: HashSet::new(), imports, forms: if base { vec![] } else { forms.clone() }, spans: None });
    self.file_ids.insert(path.clone(), id);
    self.loading.remove(&path);
    for (i, f) in forms.iter().enumerate() {
      let n = self.items.len();
      let thm_errors = self.thm_errors.len();
      let capture_errors = self.capture_errors.len();
      if let Err(mut e) = self.top_form(f, id) {
        locate(&mut e, &spans, f, shown.as_deref());
        if !self.tolerant || base {
          return Err(e);
        }
        // (a name whose own definition was left out is not one defined later)
        if e.code == "E006" {
          if let Some(n) = e.message.split(' ').next().filter(|n| self.broken.contains(*n)) {
            e.message = format!("{n} is not defined: its definition, above, has an error");
            e.code = "E002";
          }
        }
        if let Some(n) = f.as_list().and_then(|l| l.get(1)).and_then(Sexp::as_sym) {
          self.broken.insert(n.into());
        }
        self.items.truncate(n);
        self.matches.clear();
        self.form_errors.push((id, i, e));
        continue;
      }
      if self.thm_errors.len() != thm_errors {
        for e in self.thm_errors.values_mut() {
          locate(e, &spans, f, shown.as_deref());
        }
      }
      if self.capture_errors.len() != capture_errors {
        for e in self.capture_errors.values_mut() {
          locate(e, &spans, f, shown.as_deref());
        }
      }
      for it in &mut self.items[n..] {
        it.form = i;
      }
    }
    if !base {
      let mut spans = spans;
      spans.settle(&forms);
      self.files[id].spans = Some(std::rc::Rc::new(spans));
    }
    Ok(id)
  }

  /// Give an error found while checking item `it` (proving it, or testing
  /// it) its source position, as the loader does: the form it is about,
  /// else the item's top-level form. `main` is the file checked; in another
  /// file the position names it.
  pub fn place(&self, e: &mut CanonError, it: &Item, main: FileId) {
    if e.at.is_some() {
      return;
    }
    let Some(f) = self.files.get(it.file) else { return };
    let Some(spans) = &f.spans else { return };
    let Some(pos) = e.node.and_then(|n| spans.get(n)).or_else(|| spans.top(it.form)) else { return };
    let (line, col) = spans.line_col(pos);
    e.at = Some(At { file: (it.file != main).then(|| f.name.clone()), line, col });
    e.node = None;
  }

  /// Elaborate one more top-level form into a loaded file (the suggestion
  /// checker's trial copy of the program, `suggest.rs`): its items come last
  /// and belong to no form of the file's text.
  pub fn add_form(&mut self, f: &Sexp, file: FileId) -> Result<()> {
    if let Some(n) = f.as_list().and_then(|l| l.get(1)).and_then(Sexp::as_sym) {
      self.all_names.insert(n.into());
    }
    self.note_type_name(f);
    let n = self.items.len();
    self.top_form(f, file)?;
    for it in &mut self.items[n..] {
      it.form = usize::MAX;
    }
    Ok(())
  }

  /// Note the name of a `deftype` or `defalias` form (and the alias's form).
  fn note_type_name(&mut self, f: &Sexp) {
    let (Some(h @ ("deftype" | "defalias")), Some(l)) = (f.head(), f.as_list()) else { return };
    let Some(n) = l.get(1).and_then(|x| x.as_sym().or_else(|| x.head())) else { return };
    self.type_names.insert(n.into());
    if h == "defalias" {
      self.alias_forms.insert(n.into(), f.clone());
    } else {
      self.type_forms.insert(n.into(), f.clone());
    }
  }

  /// Whether the type `x` (a deftype's fields, an alias's body) mentions the
  /// alias `name`, directly or through aliases not defined yet.
  fn mentions_alias(&self, x: &Sexp, name: &Sym, seen: &mut Vec<Sym>) -> bool {
    match x {
      Sexp::Sym(s) if s == name => true,
      Sexp::Sym(s) if !self.aliases.contains_key(s) && !seen.contains(s) => {
        let Some(body) = self.alias_forms.get(s).and_then(|f| f.as_list()).and_then(|l| l.get(2)).cloned() else { return false };
        seen.push(s.clone());
        self.mentions_alias(&body, name, seen)
      }
      Sexp::List(l) => l.iter().any(|y| self.mentions_alias(y, name, seen)),
      _ => false,
    }
  }

  /// Whether `f` is a form of file `file`.
  fn in_file(&self, f: &Sexp, file: FileId) -> bool { self.files.get(file).is_some_and(|fi| fi.forms.iter().any(|g| g == f)) }

  /// The aliases not defined yet that the type `x` mentions, defined now
  /// when their forms are in this file (and those they mention, first):
  /// for a deftype recursive through an alias. An alias that cannot be
  /// defined yet is left to its form (whose error it then is). The names
  /// defined are pushed to `done`.
  fn aliases_ahead(&mut self, x: &Sexp, file: FileId, seen: &mut Vec<Sym>, done: &mut Vec<(Sym, bool)>) {
    match x {
      Sexp::Sym(s) if !self.aliases.contains_key(s) && !self.types.contains_key(s) && !seen.contains(s) => {
        let Some(form) = self.alias_forms.get(s).cloned() else { return };
        if !self.in_file(&form, file) {
          return;
        }
        seen.push(s.clone());
        if let Some(body) = form.as_list().and_then(|l| l.get(2)) {
          self.aliases_ahead(body, file, seen, done);
        }
        let deferred = self.deferred_aliases.remove(s);
        let ok = self.defalias(form.as_list().unwrap(), file).is_ok() && self.aliases.contains_key(s);
        if ok {
          if !deferred {
            self.early_aliases.insert(s.clone());
          }
          done.push((s.clone(), deferred));
        } else if deferred {
          self.deferred_aliases.insert(s.clone());
        }
      }
      Sexp::List(l) => l.iter().for_each(|y| self.aliases_ahead(y, file, seen, done)),
      _ => {}
    }
  }

  fn top_form(&mut self, f: &Sexp, file: FileId) -> Result<()> {
    let fname = self.files[file].name.clone();
    let Some(l) = f.as_list().filter(|l| l.first().and_then(Sexp::as_sym).is_some()) else {
      return Err(err(&fname, "E001", format!("expected a top-level form, got {f}")));
    };
    let head = l[0].as_sym().unwrap();
    match head {
      "import" => Ok(()),
      "use" => {
        for n in &l[1..] {
          if let Some(s) = n.as_sym() {
            self.files[file].uses.insert(s.into());
          }
        }
        Ok(())
      }
      "deftype" => self.deftype(l, file),
      "defalias" => self.defalias(l, file),
      "defun" => self.defun(l, file),
      "defconstant" => self.defconstant(l, file),
      "mutual" => self.mutual(l, file),
      // (M8: a file is a file; there is no signature without a definition)
      "declare" => {
        let n = l.get(1).and_then(Sexp::as_sym).unwrap_or(head);
        Err(err(n, "E001", format!("declare is gone: define {n} with (defun {n} (params) Ret body) before the theorems about it")))
      }
      // (ADR 0003: a property is a defthm, proved by the waterfall; defprop
      // states an interface's laws, inside definterface only)
      "defprop" | "defproof" => {
        let n = l.get(1).and_then(Sexp::as_sym).unwrap_or(head);
        Err(err(n, "E001", format!("{head} is gone: state a theorem with (defthm {n} (params) body [:hints ..]); the waterfall proves it (a defprop states an interface's law, inside definterface)")))
      }
      "definterface" => self.definterface(l, file),
      "defimpl" => self.defimpl(l, file),
      "defthm" => self.defthm(l, file),
      "deftest" => self.defprop_as(l, file, None, "deftest").map(|_| ()),
      "in-theory" => self.in_theory(l),
      "defaxiom" | "axiom" => {
        let n = l.get(1).and_then(Sexp::as_sym).unwrap_or(head);
        Err(err(n, "E014", format!("{head}: there are no axioms outside Base; state a defthm and prove it")))
      }
      _ => {
        let n = l.get(1).and_then(Sexp::as_sym).map(str::to_string).unwrap_or(fname);
        Err(err(&n, "E001", format!("unknown top-level form {head}")))
      }
    }
  }

  fn check_fresh(&self, name: &Sexp, where_: &str) -> Result<Sym> {
    let Some(n) = name.as_sym() else { return Err(err(where_, "E001", format!("expected a name, got {name}")).about(name)) };
    reserved(n, name)?;
    let what = if let Some(c) = self.ctors.get(n) {
      Some(format!("as a constructor of {}", c.ty_name))
    } else if self.tests.contains_key(n) {
      Some("as a test".to_string())
    } else {
      self.defined_as(n).map(|w| format!("as {w}"))
    };
    if let Some(what) = what {
      let hint = if self.ctors.contains_key(n) { "; constructor names are shared by all types, so give this one another name" } else { "" };
      return Err(err(n, "E011", format!("{n} is already defined {what}{hint}")).about(name));
    }
    Ok(n.into())
  }

  /// What `n` is defined as, if it is: "a type", "a def", ..
  fn defined_as(&self, n: &str) -> Option<&'static str> {
    if self.aliases.contains_key(n) {
      Some("an alias")
    } else if self.types.contains_key(n) {
      Some("a type")
    } else if self.ctors.contains_key(n) {
      Some("a constructor")
    } else if self.defs.contains_key(n) {
      Some("a def")
    } else if self.props.contains_key(n) {
      Some("a theorem")
    } else if self.ifaces.contains_key(n) {
      Some("an interface")
    } else if self.impls.contains_key(n) {
      Some("an impl")
    } else {
      None
    }
  }

  // -------------------------------------------------------------------------
  // defalias

  /// `(defalias Name Type)`, `(defalias (Name P ..) Type)`: a name for a type.
  fn defalias(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let missing = Sexp::sym("?");
    let head = f.get(1).unwrap_or(&missing);
    let (name_s, params_s): (&Sexp, &[Sexp]) = match head.as_list() {
      Some(l) if !l.is_empty() => (&l[0], &l[1..]),
      _ => (head, &[]),
    };
    let Some(name) = name_s.as_sym().map(Sym::from) else { return Err(err("defalias", "E001", format!("defalias takes a name and a type, as (defalias Env (List Nat)); got {}", short(head))).about(head)) };
    let [_, _, body_s] = f else { return Err(err(&name, "E001", format!("defalias {name} takes one type, as (defalias {} (List Nat))", show(head)))) };
    // (defined already by the deftype it is recursive through, from this form)
    if self.early_aliases.remove(&name) {
      return Ok(());
    }
    reserved(&name, name_s)?;
    if let Some(what) = self.defined_as(&name) {
      return Err(err(&name, "E011", format!("{name} is already defined ({what})")).about(name_s));
    }
    if is_type_var_name(&name) {
      return Err(err(&name, "E003", format!("an alias can't be named {name}: a single capital letter is a type variable")).about(name_s));
    }
    let mut params: Vec<Sym> = vec![];
    for p in params_s {
      match p.as_sym() {
        Some(s) if is_type_var_name(s) && !params.iter().any(|q| &**q == s) => params.push(s.into()),
        Some(s) if is_type_var_name(s) => return Err(err(&name, "E011", format!("parameter {s} of {name} appears twice")).about(p)),
        _ => return Err(err(&name, "E003", format!("type parameter {p} must be a single capital letter")).about(p)),
      }
    }
    if let Some((path, at)) = self.alias_cycle(&name, body_s, &mut vec![name.clone()]) {
      let path: Vec<&str> = path.iter().map(|s| &**s).collect();
      return Err(err(&name, "E003", format!("alias {name} refers to itself ({}); for a recursive type write a deftype", path.join(" -> "))).about(at));
    }
    // (a type of this file defined later that is recursive through this
    // alias: the alias waits for it, and it defines the alias)
    if self.later_type_through(body_s, &name, file) {
      self.deferred_aliases.insert(name);
      return Ok(());
    }
    let body = self.ptype(body_s, &name)?;
    let mut vs = BTreeSet::new();
    type_vars(&body, &mut vs);
    if let Some(v) = vs.iter().find(|v| !params.contains(v)) {
      return Err(err(&name, "E003", format!("type variable {v} is not a parameter of {name}: write (defalias ({name}{}) ..)", params.iter().chain([v]).map(|p| format!(" {p}")).collect::<String>())).about(body_s));
    }
    if let Some(p) = params.iter().find(|p| !vs.contains(*p)) {
      let at = params_s.iter().find(|x| x.as_sym() == Some(&**p)).unwrap();
      return Err(err(&name, "E003", format!("parameter {p} of {name} is not used in {}", short(body_s))).about(at));
    }
    self.aliases.insert(name.clone(), Alias { name, params, body, file });
    Ok(())
  }

  /// Whether the type `x` mentions a deftype of file `file` not defined yet
  /// whose fields mention the alias `name` (through aliases not defined yet).
  fn later_type_through(&self, x: &Sexp, name: &Sym, file: FileId) -> bool {
    match x {
      Sexp::Sym(s) if !self.types.contains_key(s) && !self.alias_forms.contains_key(s) => {
        self.type_forms.get(s).is_some_and(|f| self.in_file(f, file) && field_type_forms(f).iter().any(|t| self.mentions_alias(t, name, &mut vec![])))
      }
      Sexp::Sym(_) => false,
      Sexp::List(l) => l.iter().any(|y| self.later_type_through(y, name, file)),
      _ => false,
    }
  }

  /// A path of aliases from the body `x` back to `path[0]` (the alias being
  /// defined), through aliases not defined yet, with the symbol that closes it.
  fn alias_cycle<'a>(&self, start: &Sym, x: &'a Sexp, path: &mut Vec<Sym>) -> Option<(Vec<Sym>, &'a Sexp)> {
    match x {
      Sexp::Sym(s) if s == start => {
        let mut p = path.clone();
        p.push(s.clone());
        Some((p, x))
      }
      Sexp::Sym(s) if !self.aliases.contains_key(s) && !path.contains(s) => {
        let f = self.alias_forms.get(s)?.as_list()?.get(2)?.clone();
        path.push(s.clone());
        let r = self.alias_cycle(start, &f, path).map(|(p, _)| (p, x));
        path.pop();
        r
      }
      Sexp::List(l) => l.iter().find_map(|y| self.alias_cycle(start, y, path)),
      _ => None,
    }
  }

  fn ptype(&self, x: &Sexp, where_: &str) -> Result<Ty> { parse_type(x, self, where_) }

  // -------------------------------------------------------------------------
  // deftype

  fn deftype(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let head = f.get(1).cloned().unwrap_or(Sexp::list(vec![]));
    let (name_s, params_s): (Sexp, Vec<Sexp>) = match head.as_list() {
      Some(l) if !l.is_empty() => (l[0].clone(), l[1..].to_vec()),
      _ => (head.clone(), vec![]),
    };
    let name: Sym = name_s.as_sym().unwrap_or("?").into();
    if let Some(t) = self.types.get(&name) {
      let imported = t.file != Some(file);
      return Err(err(&name, "E011", format!("type {name} is already defined{}", if imported { " (a file may not redefine a type it imports)" } else { "" })));
    }
    self.check_fresh(&name_s, &name)?;
    let mut params = vec![];
    for p in &params_s {
      match p.as_sym() {
        Some(s) if is_type_var_name(s) => params.push(Sym::from(s)),
        _ => return Err(err(&name, "E003", format!("type parameter {p} must be a single capital letter"))),
      }
    }
    if f.len() < 3 {
      return Err(err(&name, "E001", format!("deftype {name} has no constructors")));
    }
    // registered first, so that fields may mention the type itself
    self.types.insert(name.clone(), TypeDef { name: name.clone(), params: params.clone(), ctors: vec![], builtin: false, opaque: false, file: Some(file) });
    // and the aliases of this file the fields mention that are defined
    // later (the type is recursive through them), defined now
    let mut ahead = vec![];
    let form = Sexp::list(f.to_vec());
    for t in field_type_forms(&form) {
      self.aliases_ahead(t, file, &mut vec![], &mut ahead);
    }
    let undo_ahead = |p: &mut Self, ahead: &[(Sym, bool)]| {
      for (a, deferred) in ahead {
        p.aliases.remove(a);
        p.early_aliases.remove(a);
        if *deferred {
          p.deferred_aliases.insert(a.clone());
        }
      }
    };
    let mut ctors = vec![];
    let res = (|| -> Result<()> {
      for (index, c) in f[2..].iter().enumerate() {
        // (the name as read, not a copy, so that an error about it has its position)
        let (cn_s, fields_s): (&Sexp, &[Sexp]) = match c.as_list() {
          Some(l) if !l.is_empty() => (&l[0], &l[1..]),
          _ => (c, &[]),
        };
        // ((deftype Env (List Nat)) is a misread alias: List is a type, not a constructor)
        if let Some(what @ ("a type" | "an alias")) = cn_s.as_sym().filter(|c| **c != *name).and_then(|c| self.defined_as(c)) {
          let ty = if f.len() == 3 { short(c) } else { format!("({cn_s} ...)") };
          let at = c.as_list().and_then(|l| l.first()).unwrap_or(c);
          return Err(err(&name, "E011", format!("a constructor can't be named {cn_s} ({what}); for a type alias write (defalias {} {ty})", show(&f[1]))).about(at));
        }
        let cn = self.check_fresh(&cn_s, &name)?;
        if ctors.iter().any(|x: &Ctor| x.name == cn) {
          return Err(err(&cn, "E011", format!("{cn} is already defined")));
        }
        let mut fields = vec![];
        for fl in fields_s {
          let Some(pair) = fl.as_list().filter(|l| l.len() == 2) else {
            return Err(err(&name, "E001", format!("constructor {cn}: a field is (name Type), got {fl}")));
          };
          let ft = self.ptype(&pair[1], &name)?;
          let mut vs = BTreeSet::new();
          type_vars(&ft, &mut vs);
          for v in vs {
            if !params.contains(&v) {
              return Err(err(&name, "E003", format!("type variable {v} is not a parameter of {name}")));
            }
          }
          fields.push(Field { name: pair[0].as_sym().unwrap_or("?").into(), ty: ft });
        }
        ctors.push(Ctor { name: cn, ty_name: name.clone(), index, fields });
      }
      Ok(())
    })();
    if let Err(e) = res {
      self.types.remove(&name);
      undo_ahead(self, &ahead);
      return Err(e);
    }
    // every type must be inhabited: some constructor buildable from inhabited field types
    let me = Ty::Con(name.clone(), params.iter().map(|p| Ty::Tv(p.clone())).collect());
    let local: HashMap<Sym, Vec<Ctor>> = [(name.clone(), ctors.clone())].into();
    if !self.inhabited(&me, &mut vec![], &local) {
      self.types.remove(&name);
      undo_ahead(self, &ahead);
      return Err(err(&name, "E005", format!("type {name} is empty: every constructor needs a value of {name} to build")));
    }
    let t = self.types.get_mut(&name).unwrap();
    t.ctors = ctors.iter().map(|c| c.name.clone()).collect();
    for c in ctors {
      self.ctors.insert(c.name.clone(), c);
    }
    self.items.push(Item { kind: ItemKind::Type, name, file, form: 0 });
    Ok(())
  }

  fn inhabited(&self, t: &Ty, seen: &mut Vec<Sym>, local: &HashMap<Sym, Vec<Ctor>>) -> bool {
    let Ty::Con(n, _) = t else { return true };
    let Some(d) = self.types.get(n) else { return true };
    if d.opaque {
      return true;
    }
    if seen.contains(n) {
      return false;
    }
    let ctors: Vec<Ctor> = match local.get(n) {
      Some(cs) => cs.clone(),
      None => d.ctors.iter().map(|c| self.ctors[c].clone()).collect(),
    };
    seen.push(n.clone());
    let ok = ctors.iter().any(|c| c.fields.iter().all(|f| self.inhabited(&f.ty, &mut seen.clone(), local)));
    seen.pop();
    ok
  }

  /// A constructor's result type and field types, with fresh metas for the type's parameters.
  pub fn ctor_type(&mut self, c: &str) -> (Ty, Vec<Ty>) {
    let c = self.ctors[c].clone();
    let t = self.types[&c.ty_name].clone();
    let tvs: BTreeSet<Sym> = t.params.iter().cloned().collect();
    let m = self.metas.instantiate(&tvs);
    let result = Ty::Con(t.name.clone(), t.params.iter().map(|p| m[p].clone()).collect());
    (result, c.fields.iter().map(|f| subst(&f.ty, &m)).collect())
  }

  // -------------------------------------------------------------------------
  // signatures and defun

  fn params(&self, list: &Sexp, where_: &str, allow_templates: bool) -> Result<Vec<Param>> {
    let Some(items) = list.as_list() else { return Err(err(where_, "E001", format!("expected a parameter list, got {list}: the parameters are a list of (name Type), or () for none")).about(list)) };
    let mut out = vec![];
    for p in items {
      if let Some(s) = p.as_sym() {
        return Err(err(where_, "E007", format!("parameter {s} needs a type: write ({s} Type)")).about(p));
      }
      let Some(pair) = p.as_list().filter(|l| l.len() == 2 && l[0].as_sym().is_some()) else {
        return Err(err(where_, "E001", format!("a parameter is (name Type), got {p}")).about(p));
      };
      let ty = self.ptype(&pair[1], where_)?;
      let name = pair[0].as_sym().unwrap();
      if !allow_templates && ty.is_template() {
        return Err(err(where_, "E003", format!("{name}: function and interface parameters are not allowed here")).about(p));
      }
      out.push(Param { name: name.into(), ty });
    }
    Ok(out)
  }

  /// `(name params Ret ...)`, the parameters at `start`.
  fn signature(&self, name: &str, f: &[Sexp], start: usize) -> Result<(Vec<Param>, Ty, BTreeSet<Sym>)> {
    let params = self.params(f.get(start).unwrap_or(&Sexp::sym("?")), name, true)?;
    let Some(ret_s) = f.get(start + 1) else { return Err(err(name, "E001", format!("{name}: missing return type"))) };
    // (the form after the parameters is the last: it is the body, and the return type is missing)
    let shape = format!("({}{name} (params) Ret body)", if start == 2 { "defun " } else { "" });
    if let Some(s) = ret_s.as_sym().filter(|s| matches!(*s, "->" | ":" | "=>")) {
      return Err(err(name, "E001", format!("{name}: the return type follows the parameters with no {s} before it, as {shape}")).about(ret_s));
    }
    if f.len() == start + 2 {
      // (one form after the parameters: a type, and the body is missing; else the body, and the type is)
      if self.ptype(ret_s, name).is_ok() {
        return Err(err(name, "E001", format!("{name} has no body: write {shape}")).about(ret_s));
      }
      return Err(err(name, "E001", format!("{name} has no return type: write it between the parameters and the body, as {shape}")).about(ret_s));
    }
    let ret = self.ptype(ret_s, name)?;
    let mut tvs = BTreeSet::new();
    for p in &params {
      type_vars(&p.ty, &mut tvs);
    }
    type_vars(&ret, &mut tvs);
    Ok((params, ret, tvs))
  }

  fn sig_string(&self, params: &[Param], ret: &Ty) -> String {
    let ps: Vec<String> = params.iter().map(|p| format!("({} {})", p.name, self.metas.show(&p.ty))).collect();
    format!("({}) {}", ps.join(" "), self.metas.show(ret))
  }

  fn defun(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let name = self.check_fresh(f.get(1).unwrap_or(&Sexp::sym("?")), "defun")?;
    let (params, ret, tvs) = self.signature(&name, f, 2)?;
    let mut i = 4;
    let mut measure_s = None;
    if f.get(i).is_some_and(|x| x.is_sym(":measure")) {
      measure_s = f.get(i + 1).cloned();
      i += 2;
    }
    if f.len() != i + 1 {
      let shape = format!("(defun {name} (params) Ret [:measure m] body)");
      if let Some(q) = f[2..].iter().find(|x| x.as_sym().is_some_and(|s| s.starts_with('\''))) {
        return Err(err(&name, "E001", format!("defun {name}: there is no quote: write a list as (list 1 2 3), and nil for the empty list")).about(q));
      }
      if let Some(k) = f.iter().skip(i).find(|x| x.is_sym(":measure")) {
        return Err(err(&name, "E001", format!("defun {name}: :measure goes before the body, as {shape}")).about(k));
      }
      if let Some(k) = f.get(i).filter(|x| x.as_sym().is_some_and(|s| s.starts_with(':'))) {
        return Err(err(&name, "E001", format!("defun {name}: unknown option {k} (the only option is :measure), as {shape}")).about(k));
      }
      if f.len() > i + 1 {
        return Err(err(&name, "E001", format!("defun {name} has {} forms for a body, and a body is one expression, as {shape}", f.len() - i)).about(&f[i + 1]));
      }
      return Err(err(&name, "E001", format!("defun {name}: expected {shape}")));
    }
    let io = is_io(&ret);
    let def = Def {
      name: name.clone(),
      params,
      ret,
      tvs,
      body: None,
      measure: None,
      file,
      io,
      self_calls: 0,
      src_body: Some(f[i].clone()),
      templates: vec![],
      impl_of: None,
      group: vec![],
      constant: false,
    };
    let def = self.elab_def(def, &f[i], measure_s.as_ref())?;
    let n = def.self_calls;
    let io = def.io;
    self.defs.insert(name.clone(), def);
    self.def_order.push(name.clone());
    if !io && n > 0 && !self.files[file].base {
      for k in 0..n {
        self.items.push(Item { kind: ItemKind::Measure { def: name.clone(), call: k }, name: format!("{name}.measure.{}", k + 1).into(), file, form: 0 });
      }
    }
    Ok(())
  }

  /// `(defconstant name value)` or `(defconstant name Type value)`: a named
  /// value, as Common Lisp's `defconstant`. It is a def without parameters
  /// (so the logic, the evaluator and extraction treat it as one) that a bare
  /// name refers to: `limit`, not `(limit)`. Without a type, the value's own,
  /// which must be a closed type. It cannot refer to itself, nor be an action.
  fn defconstant(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let name = self.check_fresh(f.get(1).unwrap_or(&Sexp::sym("?")), "defconstant")?;
    let usage = format!("(defconstant {name} value) or (defconstant {name} Type value)");
    let (ty_s, body_s) = match f.len() {
      3 => (None, &f[2]),
      4 => (Some(&f[2]), &f[3]),
      _ => return Err(err(&name, "E001", format!("defconstant {name}: expected {usage}"))),
    };
    fn mentions(x: &Sexp, n: &str) -> bool {
      x.is_sym(n) || x.as_list().is_some_and(|l| l.iter().any(|y| mentions(y, n)))
    }
    if mentions(body_s, &name) {
      return Err(err(&name, "E001", format!("the constant {name} refers to itself: a constant is a value, not a recursive def (write (defun {name} (params) Ret body))")).about(body_s));
    }
    let ret = match ty_s {
      Some(t) => self.ptype(t, &name)?,
      None => {
        // (the value's type, elaborated once on its own)
        self.matches.clear();
        let cx = Cx { where_: name.clone(), self_: None, io: false, iface: None, in_prop: false, group: vec![], lams: vec![] };
        let mut e = self.ex(body_s, &Scope::default(), &cx)?;
        self.finish(&mut e);
        let mut tvs = BTreeSet::new();
        type_vars(&e.ty, &mut tvs);
        if has_meta(&e.ty) || !tvs.is_empty() {
          return Err(err(&name, "E003", format!("the type of {name} is not determined by its value ({}): give it, (defconstant {name} Type value)", self.metas.show(&e.ty))).about(body_s));
        }
        e.ty
      }
    };
    if is_io(&ret) {
      return Err(err(&name, "E001", format!("the constant {name} is an action ({}): a constant is a value; write (defun {name} () {} body)", self.metas.show(&ret), self.metas.show(&ret))));
    }
    let mut tvs = BTreeSet::new();
    type_vars(&ret, &mut tvs);
    let def = Def { name: name.clone(), params: vec![], ret, tvs, body: None, measure: None, file, io: false, self_calls: 0, src_body: Some(body_s.clone()), templates: vec![], impl_of: None, group: vec![], constant: true };
    let def = self.elab_def(def, body_s, None)?;
    self.defs.insert(name.clone(), def);
    self.def_order.push(name);
    Ok(())
  }

  /// `(mutual (defun f ..) (defun g ..) ..)`: defs that call each other
  /// (ADR 0004). Every member is visible in every body; a call of any of them
  /// is recursive, and the group is admitted at once in the logic, by
  /// structural recursion (`Logic::admit_group`). `(mutual (defthm a ..)
  /// (defthm b ..) ..)`: theorems about such a group, proved together by
  /// the group's induction (`Session::prove_group`).
  fn mutual(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let members = &f[1..];
    let first = members.first().and_then(|m| m.as_list()).and_then(|l| l.get(1)).and_then(Sexp::as_sym).unwrap_or("mutual").to_string();
    let usage = "(mutual (defun f (params) Ret body) (defun g (params) Ret body) ..), or (mutual (defthm a (params) body) (defthm b (params) body) ..)";
    if members.is_empty() {
      return Err(err("mutual", "E001", format!("mutual has no members: write {usage}")));
    }
    let heads: Vec<Option<&str>> = members.iter().map(|m| m.head()).collect();
    if heads.iter().all(|h| *h == Some("defthm")) {
      let mut names: Vec<Sym> = vec![];
      for m in members {
        let l = m.as_list().unwrap();
        self.defthm(l, file)?;
        names.push(l.get(1).and_then(Sexp::as_sym).unwrap_or("?").into());
      }
      for n in &names {
        self.thm_group.insert(n.clone(), names.clone());
      }
      return Ok(());
    }
    if !heads.iter().all(|h| *h == Some("defun")) {
      let odd = members.iter().find(|m| m.head() != heads[0]).unwrap_or(&members[0]);
      return Err(err(&first, "E001", format!("a mutual group is all defuns or all defthms: write {usage}")).about(odd));
    }
    // the signatures first: every member is visible in every body
    let mut defs: Vec<(Def, &Sexp, Option<&Sexp>)> = vec![];
    let mut names: Vec<Sym> = vec![];
    for m in members {
      let l = m.as_list().unwrap();
      let name = self.check_fresh(l.get(1).unwrap_or(&Sexp::sym("?")), "mutual")?;
      if names.contains(&name) {
        return Err(err(&name, "E011", format!("{name} is already defined")));
      }
      let (params, ret, tvs) = self.signature(&name, l, 2)?;
      // (a member's own :measure: the group is admitted by them all, ADR 0006 3.4)
      let measured = l.get(4).is_some_and(|x| x.is_sym(":measure"));
      if l.len() != if measured { 7 } else { 5 } {
        return Err(err(&name, "E001", format!("mutual {name}: expected (defun {name} (params) Ret body), or (defun {name} (params) Ret :measure m body)")));
      }
      if params.iter().any(|p| p.ty.is_template()) {
        return Err(err(&name, "E003", format!("mutual {name}: a def of a mutual group cannot take function or interface parameters")));
      }
      if is_io(&ret) {
        return Err(err(&name, "E012", format!("mutual {name}: a def of a mutual group cannot return IO")));
      }
      names.push(name.clone());
      let body = if measured { &l[6] } else { &l[4] };
      let def = Def { name: name.clone(), params, ret, tvs, body: None, measure: None, file, io: false, self_calls: 0, src_body: Some(body.clone()), templates: vec![], impl_of: None, group: vec![], constant: false };
      defs.push((def, body, measured.then(|| &l[5])));
    }
    if defs.iter().any(|d| d.2.is_some()) && !defs.iter().all(|d| d.2.is_some()) {
      let odd = defs.iter().find(|d| d.2.is_none()).map(|d| d.0.name.clone()).unwrap();
      return Err(err(&odd, "E001", format!("mutual {odd}: when a member of a mutual group has a :measure, every member needs one (the measures are compared across the group's calls)")));
    }
    for (d, _, _) in &mut defs {
      d.group = names.clone();
      self.defs.insert(d.name.clone(), d.clone());
    }
    let mut done = vec![];
    for (d, body, measure) in defs {
      match self.elab_def(d, body, measure) {
        Ok(d) => {
          self.defs.insert(d.name.clone(), d.clone());
          done.push(d);
        }
        Err(e) => {
          for n in &names {
            self.defs.remove(n);
          }
          return Err(e);
        }
      }
    }
    if done.iter().all(|d| d.self_calls == 0) {
      for n in &names {
        self.defs.remove(n);
      }
      return Err(err(&first, "E001", format!("mutual {first}: no member calls a member of the group; define them with defun")));
    }
    for d in done {
      let n = d.self_calls;
      self.def_order.push(d.name.clone());
      if n > 0 && !self.files[file].base {
        for k in 0..n {
          self.items.push(Item { kind: ItemKind::Measure { def: d.name.clone(), call: k }, name: format!("{}.measure.{}", d.name, k + 1).into(), file, form: 0 });
        }
      }
    }
    Ok(())
  }

  fn elab_def(&mut self, mut def: Def, body_s: &Sexp, measure_s: Option<&Sexp>) -> Result<Def> {
    self.matches.clear();
    let mut scope = Scope::default();
    for p in &def.params {
      if scope.has(&p.name) {
        return Err(err(&def.name, "E011", format!("parameter {} appears twice", p.name)));
      }
      scope = scope.with(p.name.clone(), local_of(&p.ty));
    }
    def.templates = def.params.iter().filter(|p| p.ty.is_template()).map(|p| p.name.clone()).collect();
    let cx = Cx { where_: def.name.clone(), self_: Some((def.name.clone(), def.templates.clone())), io: def.io, iface: None, in_prop: false, group: def.group.clone(), lams: vec![] };
    // visible for recursion while its body is checked
    let prev = self.defs.insert(def.name.clone(), def.clone());
    let res = (|| -> Result<Def> {
      let want = Want { ty: def.ret.clone(), why: format!("the result type of {}", def.name) };
      let mut body = self.ex_want(body_s, &scope, &cx, Some(&want))?;
      self.expect_at(&cx, body_s, &body.ty, &def.ret, &format!("{} must return", def.name), None)?;
      let mut measure = None;
      if let Some(ms) = measure_s {
        let m = self.ex(ms, &scope, &Cx { io: false, ..cx.clone() })?;
        self.expect_at(&cx, ms, &m.ty, &nat(), "a :measure must be", None)?;
        measure = Some(m);
      }
      self.finish(&mut body);
      if let Some(m) = &mut measure {
        self.finish(m);
      }
      self.check_matches(&def.name)?;
      let mut d = def.clone();
      let mut n = 0;
      walk(&body, &mut |e| {
        if let ExprK::Call { name, .. } = &e.k {
          if *name == d.name || d.group.contains(name) {
            n += 1;
          }
        }
      });
      d.self_calls = n;
      d.body = Some(body);
      d.measure = measure;
      Ok(d)
    })();
    match res {
      Ok(d) => Ok(d),
      Err(e) => {
        match prev {
          Some(p) => {
            self.defs.insert(def.name.clone(), p);
          }
          None => {
            self.defs.remove(&def.name);
          }
        }
        Err(e)
      }
    }
  }

  // -------------------------------------------------------------------------
  // properties and theorems

  /// A property: a `defthm`'s statement, or (`iface`) an interface's law,
  /// `(defprop name (params) body)` inside `definterface`.
  fn defprop(&mut self, f: &[Sexp], file: FileId, iface: Option<&Iface>) -> Result<Prop> { self.defprop_as(f, file, iface, if iface.is_some() { "defprop" } else { "defthm" }) }

  /// A statement over parameters: an interface's `defprop`, a `defthm`, or a `deftest` (`what`).
  fn defprop_as(&mut self, f: &[Sexp], file: FileId, iface: Option<&Iface>, what: &str) -> Result<Prop> {
    let short_s = f.get(1).cloned().unwrap_or(Sexp::sym("?"));
    let short: Sym = short_s.as_sym().unwrap_or("?").into();
    let name: Sym = match iface {
      Some(i) => format!("{}.{short}", i.name).into(),
      None => self.check_fresh(&short_s, what)?,
    };
    if f.len() == 3 {
      return Err(err(&name, "E001", format!("{what} {name} has no parameter list: write ({what} {name} ((x Type) ..) statement), with () for no parameters")).about(&f[2]));
    }
    let params = self.params(f.get(2).unwrap_or(&Sexp::sym("?")), &name, true)?;
    let Some(body_s) = f.get(3) else { return Err(err(&name, "E001", format!("{what} {name} has no body"))) };

    if let Some(o) = f.get(4) {
      let none = if what == "deftest" { " (a deftest is run, not proved: it takes no hints)" } else { "" };
      return Err(err(&name, "E001", format!("{what} {name}: unknown option {o}{none}")).about(o));
    }
    let mut scope = Scope::default();
    for p in &params {
      scope = scope.with(p.name.clone(), local_of(&p.ty));
    }
    let cx = Cx { where_: name.clone(), self_: None, io: false, iface: iface.map(|i| i.name.clone()), in_prop: true, group: vec![], lams: vec![] };
    self.matches.clear();
    // (an interface's own methods are visible inside its properties)
    let mut body = self.ex_in_iface(body_s, &scope, &cx, iface)?;
    self.expect_at(&cx, body_s, &body.ty, &bool_(), &format!("the statement of {name} must be"), None)?;
    self.finish(&mut body);
    self.check_matches(&name)?;
    let mut tvs = BTreeSet::new();
    for p in &params {
      type_vars(&p.ty, &mut tvs);
    }
    let prop = Prop {
      name: name.clone(),
      short,
      params,
      body,
      file,
      tvs,
      iface: iface.map(|i| i.name.clone()),
      src: Sexp::list(f.to_vec()),
    };
    if what == "deftest" {
      self.tests.insert(name.clone(), prop.clone());
      if !self.files[file].base {
        self.items.push(Item { kind: ItemKind::Test, name, file, form: 0 });
      }
    } else if iface.is_none() {
      self.props.insert(name.clone(), prop.clone());
      if !self.files[file].base {
        self.items.push(Item { kind: ItemKind::Prop, name, file, form: 0 });
      }
    }
    Ok(prop)
  }

  fn ex_in_iface(&mut self, x: &Sexp, scope: &Scope, cx: &Cx, iface: Option<&Iface>) -> Result<Expr> {
    match iface {
      Some(i) => {
        // the interface under construction is not in `ifaces` yet
        let had = self.ifaces.insert(i.name.clone(), i.clone());
        let r = self.ex(x, scope, cx);
        match had {
          Some(h) => {
            self.ifaces.insert(i.name.clone(), h);
          }
          None => {
            self.ifaces.remove(&i.name);
          }
        }
        r
      }
      None => self.ex(x, scope, cx),
    }
  }

  /// `(defthm name (params) body [:hints ..] [:rule-classes ..] [:otf-flg ..])`:
  /// a property proved by the waterfall (ADR 0003), with its options in `thms`.
  fn defthm(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let name: Sym = f.get(1).and_then(Sexp::as_sym).unwrap_or("?").into();
    // (an error in the options opens this theorem only: it is no rule, and the gate reports the error)
    let spec = crate::hints::parse(&name, &f[4.min(f.len())..]).and_then(|spec| {
      for g in &spec.hints {
        for h in &g.hints {
          if let crate::hints::Hint::InTheory(x) = h {
            crate::hints::apply_theory(x, &mut self.theory.clone(), |n| self.theory_name(n)).map_err(|m| err(&name, "E020", format!("defthm {name}: :in-theory: {m}")).about(x))?;
          }
        }
      }
      Ok(spec)
    });
    let mut spec = spec.unwrap_or_else(|e| {
      self.thm_errors.insert(name.clone(), e);
      crate::hints::ThmSpec { rule_classes: vec![], ..Default::default() }
    });
    spec.disabled = self.theory.clone();
    if let Some(t) = f.get(3).filter(|t| f.len() > 4 && t.as_sym().is_some_and(|s| s != "true" && s != "false" && !s.starts_with(':')) && self.ptype(t, &name).is_ok() && !f[4].as_sym().is_some_and(|s| s.starts_with(':'))) {
      return Err(err(&name, "E001", format!("defthm {name}: a defthm has no return type (its statement is a Bool): remove {t}")).about(t));
    }
    let prop = self.defprop(&f[..4.min(f.len())], file, None)?;
    self.thms.insert(prop.name.clone(), spec);
    Ok(())
  }

  /// A name a theory may mention: a theorem (or property) or a def.
  fn theory_name(&self, n: &str) -> bool { self.props.contains_key(n) || self.defs.contains_key(n) }

  /// `(in-theory (disable name ..))`, `(in-theory (enable name ..))`: the
  /// theory of the `defthm`s after it (`hints::apply_theory`).
  fn in_theory(&mut self, f: &[Sexp]) -> Result<()> {
    let [_, x] = f else { return Err(err("in-theory", "E020", format!("in-theory takes one theory expression, as (in-theory (disable name ..))"))) };
    let mut t = self.theory.clone();
    crate::hints::apply_theory(x, &mut t, |n| self.theory_name(n)).map_err(|m| err("in-theory", "E020", format!("in-theory: {m}")).about(x))?;
    self.theory = t;
    Ok(())
  }

  // -------------------------------------------------------------------------
  // interfaces

  fn definterface(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let head = f.get(1).cloned().unwrap_or(Sexp::sym("?"));
    let (name_s, tparams): (Sexp, Vec<Sym>) = match head.as_list() {
      Some(l) if !l.is_empty() => (l[0].clone(), l[1..].iter().map(|x| x.as_sym().unwrap_or("?").into()).collect()),
      _ => (head.clone(), vec![]),
    };
    let name = self.check_fresh(&name_s, "definterface")?;
    let mut iface = Iface { name: name.clone(), tparams, methods: vec![], props: vec![], file };
    // registered while its members are checked, so that types may mention it
    self.ifaces.insert(name.clone(), iface.clone());
    let res = (|| -> Result<()> {
      for m in &f[2..] {
        if m.head() == Some("defprop") {
          let p = self.defprop(m.as_list().unwrap(), file, Some(&iface))?;
          iface.props.push(p);
          self.ifaces.insert(name.clone(), iface.clone());
          continue;
        }
        let Some(l) = m.as_list().filter(|l| l.first().and_then(Sexp::as_sym).is_some()) else {
          return Err(err(&name, "E001", format!("definterface {name}: expected a method (name (params) Ret) or a defprop")));
        };
        let mname = l[0].as_sym().unwrap();
        let w = format!("{name}.{mname}");
        let params = self.params(l.get(1).unwrap_or(&Sexp::sym("?")), &w, false)?;
        let ret = self.ptype(l.get(2).unwrap_or(&Sexp::sym("?")), &w)?;
        iface.methods.push(Method { name: mname.into(), params, ret });
        self.ifaces.insert(name.clone(), iface.clone());
      }
      Ok(())
    })();
    if let Err(e) = res {
      self.ifaces.remove(&name);
      return Err(e);
    }
    self.ifaces.insert(name.clone(), iface);
    self.items.push(Item { kind: ItemKind::Iface, name, file, form: 0 });
    Ok(())
  }

  fn defimpl(&mut self, f: &[Sexp], file: FileId) -> Result<()> {
    let name = self.check_fresh(f.get(1).unwrap_or(&Sexp::sym("?")), "defimpl")?;
    let spec = f.get(2).cloned().unwrap_or(Sexp::sym("?"));
    let (iname, targs_s): (Sym, Vec<Sexp>) = match spec.as_list() {
      Some(l) if !l.is_empty() => (l[0].as_sym().unwrap_or("?").into(), l[1..].to_vec()),
      _ => (spec.as_sym().unwrap_or("?").into(), vec![]),
    };
    let Some(iface) = self.ifaces.get(&iname).cloned() else { return Err(err(&name, "E002", format!("unknown interface {iname}"))) };
    let targs = targs_s.iter().map(|t| self.ptype(t, &name)).collect::<Result<Vec<_>>>()?;
    let tmap: HashMap<Sym, Ty> = iface.tparams.iter().cloned().zip(targs.iter().cloned()).collect();
    let mut imp = Impl { name: name.clone(), iface: iname.clone(), targs, methods: vec![], file };
    for m in &f[3.min(f.len())..] {
      let Some(l) = m.as_list().filter(|l| !l.is_empty()) else { return Err(err(&name, "E001", format!("defimpl {name}: expected a method, got {m}"))) };
      let mname: Sym = l[0].as_sym().unwrap_or("?").into();
      let Some(sig_i) = iface.method(&mname).cloned() else { return Err(err(&name, "E002", format!("{iname} has no method {mname}"))) };
      let dname: Sym = format!("{name}.{mname}").into();
      let (params, ret, tvs) = self.signature(&dname, l, 1)?;
      let want: Vec<Param> = sig_i.params.iter().map(|p| Param { name: p.name.clone(), ty: subst(&p.ty, &tmap) }).collect();
      let want_ret = subst(&sig_i.ret, &tmap);
      if params.len() != want.len()
        || params.iter().zip(&want).any(|(a, b)| self.metas.show(&a.ty) != self.metas.show(&b.ty))
        || self.metas.show(&ret) != self.metas.show(&want_ret)
      {
        return Err(err(&dname, "E010", format!("{dname} must have the signature {}", self.sig_string(&want, &want_ret))));
      }
      let def = Def {
        name: dname.clone(),
        params,
        ret,
        tvs,
        body: None,
        measure: None,
        file,
        io: false,
        self_calls: 0,
        src_body: l.get(3).cloned(),
        templates: vec![],
        impl_of: Some(name.clone()),
        group: vec![],
        constant: false,
      };
      let missing = Sexp::sym("?");
      let def = self.elab_def(def, l.get(3).unwrap_or(&missing), None)?;
      self.defs.insert(dname.clone(), def);
      self.def_order.push(dname.clone());
      imp.methods.push((mname, dname));
    }
    for m in &iface.methods {
      if !imp.methods.iter().any(|(n, _)| *n == m.name) {
        return Err(err(&name, "E002", format!("{name} does not define {iname}.{}", m.name)));
      }
    }
    self.impls.insert(name.clone(), imp);
    self.impl_order.push(name.clone());
    if !self.files[file].base {
      for p in &iface.props {
        self.items.push(Item { kind: ItemKind::Impl { impl_: name.clone(), prop: p.name.clone() }, name: format!("{name}.{}", p.short).into(), file, form: 0 });
      }
    }
    Ok(())
  }

  // -------------------------------------------------------------------------
  // expressions

  fn ex(&mut self, x: &Sexp, scope: &Scope, cx: &Cx) -> Result<Expr> { self.ex_want(x, scope, cx, None) }

  /// Elaborate `x`; `want` is the type its value must have, which an `if`,
  /// `match` or `let` checks at each branch (so that an error names the
  /// branch). The caller checks the value's type itself. An error is about
  /// `x` unless it names an inner form.
  fn ex_want(&mut self, x: &Sexp, scope: &Scope, cx: &Cx, want: Option<&Want>) -> Result<Expr> { self.ex1(x, scope, cx, want).map_err(|e| e.about(x)) }

  /// `got` must be `want`, else an E003 error about `x`: "X has type G, but
  /// ROLE W, WHY." `role` ends in its verb ("argument xs of len must be").
  fn expect_at(&mut self, cx: &Cx, x: &Sexp, got: &Ty, want: &Ty, role: &str, why: Option<&str>) -> Result<()> {
    if self.metas.unify(got, want) {
      return Ok(());
    }
    let hint = self.wrap_hint(x, got, want);
    let why = why.map(|w| format!(", {w}")).unwrap_or_default();
    Err(err(&cx.where_, "E003", format!("{} has type {}, but {role} {}{why}.{hint}", short(x), self.metas.show(got), self.metas.show(want))).about(x))
  }

  /// " Did you mean (C x)?" when the expected type is a datatype with just
  /// one constructor of one field, and that constructor applied to `x` has
  /// the expected type (as `(some e)` for a `(Maybe T)`).
  fn wrap_hint(&self, x: &Sexp, got: &Ty, want: &Ty) -> String {
    let w = self.metas.prune(want);
    let Some(d) = w.con_name().and_then(|n| self.types.get(n)) else { return String::new() };
    let ones: Vec<&Ctor> = d.ctors.iter().map(|c| &self.ctors[c]).filter(|c| c.fields.len() == 1).collect();
    let [c] = ones[..] else { return String::new() };
    let Ty::Con(_, targs) = &w else { return String::new() };
    let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
    let mut metas = self.metas.clone();
    if !metas.unify(got, &subst(&c.fields[0].ty, &m)) {
      return String::new();
    }
    let s = show(x);
    if s.chars().count() > 60 {
      return format!(" Did you mean to wrap it in ({} ...)?", c.name);
    }
    format!(" Did you mean ({} {s})?", c.name)
  }

  /// A name of the program or the scope close to `s` (a likely typo), for "did you mean".
  fn near_name(&self, s: &str, scope: &Scope, funs: bool) -> String {
    if s.chars().count() < 3 {
      return String::new();
    }
    let limit = if s.chars().count() <= 5 { 1 } else { 2 };
    let mut names: Vec<&str> = scope.0.iter().map(|(n, _)| &**n).collect();
    names.extend(self.defs.keys().filter(|n| !n.contains('.')).map(|n| &**n));
    names.extend(self.ctors.keys().map(|n| &**n));
    if funs {
      names.extend(SPECIAL.iter().copied());
    }
    let mut best: Vec<(usize, &str)> = names.into_iter().map(|n| (edit_distance(s, n), n)).filter(|(d, _)| *d <= limit && *d > 0).collect();
    best.sort();
    best.dedup();
    match &best[..] {
      [(d, n), rest @ ..] if rest.first().is_none_or(|r| r.0 > *d) => format!(". Did you mean {n}?"),
      _ => String::new(),
    }
  }

  fn ex1(&mut self, x: &Sexp, scope: &Scope, cx: &Cx, want: Option<&Want>) -> Result<Expr> {
    let where_ = &*cx.where_;
    match x {
      Sexp::Num(n) => {
        let ty = if n.is_negative() { int() } else { self.metas.fresh(true) };
        return Ok(mk(ExprK::Num(n.clone()), ty));
      }
      Sexp::Str(s) => return Ok(mk(ExprK::Str(s.clone()), string())),
      Sexp::Sym(s) => {
        // (a function's name where a value goes: say so, with the type the place needs)
        let is_fn = scope.get(s).is_none() && !self.ctors.contains_key(&**s) && (OPS.iter().any(|o| o.0 == &**s) || self.defs.get(&**s).is_some_and(|d| !d.constant));
        if is_fn {
          let place = match want { Some(w) => format!("{} is {}", w.why, self.metas.show(&w.ty)), None => "this place needs a value".to_string() };
          return Err(err(where_, "E003", format!("{s} is a function, but {place}; call it as ({s} ...)")));
        }
        return self.symbol(s, scope, cx);
      }
      Sexp::List(_) => {}
    }
    let items = x.as_list().unwrap();
    if items.is_empty() {
      return Err(err(where_, "E001", format!("unexpected {x}")));
    }
    let Some(h) = items[0].as_sym() else { return Err(err(where_, "E001", format!("cannot call {}", items[0]))) };
    let a = &items[1..];
    let arity = |n: usize| -> Result<()> {
      if a.len() != n {
        Err(err(where_, "E001", format!("{h} takes {}, but {} gives it {}", args_n(n), short(x), a.len())))
      } else {
        Ok(())
      }
    };
    if !scope.has(h) && SPECIAL.contains(&h) {
      match h {
        "if" => {
          arity(3)?;
          let c = self.ex(&a[0], scope, cx)?;
          self.expect_at(cx, &a[0], &c.ty, &bool_(), "the test of an if must be", None)?;
          let t = self.ex_want(&a[1], scope, cx, want)?;
          if let Some(w) = want {
            self.expect_at(cx, &a[1], &t.ty, &w.ty, "the then branch must return", Some(&w.why))?;
          }
          let w2 = want.cloned().unwrap_or_else(|| Want { ty: t.ty.clone(), why: "the type of the then branch".into() });
          let e = self.ex_want(&a[2], scope, cx, Some(&w2))?;
          self.expect_at(cx, &a[2], &e.ty, &w2.ty, "the else branch must return", Some(&w2.why))?;
          let ty = t.ty.clone();
          return Ok(mk(ExprK::If(Box::new(c), Box::new(t), Box::new(e)), ty));
        }
        "let" => {
          arity(2)?;
          let Some(binds) = a[0].as_list() else { return Err(err(where_, "E001", "let: expected ((x e) ...)")) };
          return self.let_(binds, 0, &a[1], scope, cx, want);
        }
        "match" => return self.match_(x, scope, cx, want),
        "get" => return self.get_(a, scope, cx),
        "change" => return self.change_(a, scope, cx),
        "list" => {
          let el = self.metas.fresh(false);
          let mut its = vec![];
          for y in a {
            let it = self.ex(y, scope, cx)?;
            let why = (!its.is_empty()).then_some("the type of the elements before it");
            self.expect_at(cx, y, &it.ty, &el, "an element of the list must be", why)?;
            its.push(it);
          }
          let mut e = mk(ExprK::Ctor { name: "nil".into(), args: vec![] }, list_of(el.clone()));
          for it in its.into_iter().rev() {
            e = mk(ExprK::Ctor { name: "cons".into(), args: vec![it, e] }, list_of(el.clone()));
          }
          return Ok(e);
        }
        "and" | "or" => {
          if a.is_empty() {
            return Ok(mk(ExprK::Bool(h == "and"), bool_()));
          }
          let mut its = vec![];
          for y in a {
            let it = self.ex(y, scope, cx)?;
            self.expect_at(cx, y, &it.ty, &bool_(), &format!("an argument of {h} must be"), None)?;
            its.push(it);
          }
          let op = if h == "and" { Prim::And } else { Prim::Or };
          let mut acc = its.pop().unwrap();
          while let Some(it) = its.pop() {
            acc = mk(ExprK::Prim { op, args: vec![it, acc], nty: None }, bool_());
          }
          return Ok(acc);
        }
        "not" => {
          arity(1)?;
          let e = self.ex(&a[0], scope, cx)?;
          self.expect_at(cx, &a[0], &e.ty, &bool_(), "the argument of not must be", None)?;
          return Ok(mk(ExprK::Prim { op: Prim::Not, args: vec![e], nty: None }, bool_()));
        }
        "implies" => {
          arity(2)?;
          let p = self.ex(&a[0], scope, cx)?;
          let q = self.ex(&a[1], scope, cx)?;
          self.expect_at(cx, &a[0], &p.ty, &bool_(), "the hypothesis of implies must be", None)?;
          self.expect_at(cx, &a[1], &q.ty, &bool_(), "the conclusion of implies must be", None)?;
          return Ok(mk(ExprK::Prim { op: Prim::Implies, args: vec![p, q], nty: None }, bool_()));
        }
        "=" => {
          arity(2)?;
          let p = self.ex(&a[0], scope, cx)?;
          let q = self.ex(&a[1], scope, cx)?;
          let why = format!("as the left side {} has", short(&a[0]));
          self.expect_at(cx, &a[1], &q.ty, &p.ty, "the right side of = must have type", Some(&why))?;
          return Ok(mk(ExprK::Prim { op: Prim::Eq, args: vec![p, q], nty: None }, bool_()));
        }
        "??" => {
          arity(2)?;
          let m = self.ex(&a[0], scope, cx)?;
          let d = self.ex(&a[1], scope, cx)?;
          let why = format!("as the default {} has type {}", short(&a[1]), self.metas.show(&d.ty));
          self.expect_at(cx, &a[0], &m.ty, &maybe_of(d.ty.clone()), "the first argument of ?? must be", Some(&why))?;
          let ty = d.ty.clone();
          return Ok(mk(ExprK::Prim { op: Prim::Default, args: vec![m, d], nty: None }, ty));
        }
        "size" => {
          arity(1)?;
          let e = self.ex(&a[0], scope, cx)?;
          return Ok(mk(ExprK::Prim { op: Prim::Size, args: vec![e], nty: None }, nat()));
        }
        "print" => {
          arity(1)?;
          if !cx.io {
            return Err(err(where_, "E012", format!("print is IO, and {where_} is not an IO def")));
          }
          let e = self.ex(&a[0], scope, cx)?;
          return Ok(mk(ExprK::Prim { op: Prim::Print, args: vec![e], nty: None }, io_of(unit())));
        }
        "fn" => return Err(err(where_, "E003", "a (fn ...) lambda can only be the argument of a function parameter")),
        "do" => return Err(err(where_, "E016", "do blocks are not implemented yet")),
        _ => {
          let n = self.metas.fresh(true);
          if let Some(op) = Prim::arith(h) {
            if matches!(op, Prim::Add | Prim::Mul) {
              if a.len() < 2 {
                arity(2)?;
              }
            } else {
              arity(2)?;
            }
            let mut its = vec![];
            for y in a {
              let it = self.ex(y, scope, cx)?;
              self.expect_at(cx, y, &it.ty, &n, &format!("an argument of {h} must be"), None)?;
              its.push(it);
            }
            let mut it = its.into_iter();
            let mut acc = it.next().unwrap();
            for y in it {
              acc = mk(ExprK::Prim { op, args: vec![acc, y], nty: None }, n.clone());
            }
            return Ok(acc);
          }
          if let Some(op) = Prim::compare(h) {
            arity(2)?;
            let mut its = vec![];
            for y in a {
              let it = self.ex(y, scope, cx)?;
              self.expect_at(cx, y, &it.ty, &n, &format!("an argument of {h} must be"), None)?;
              its.push(it);
            }
            return Ok(mk(ExprK::Prim { op, args: its, nty: Some(n) }, bool_()));
          }
        }
      }
    }
    // a function parameter
    if let Some(local) = scope.get(h).cloned() {
      if local.kind == LocalKind::Fn {
        let Ty::Fn(targs, tret) = &local.ty else { unreachable!() };
        if a.len() != targs.len() {
          return Err(err(where_, "E001", format!("{h} takes {}, but {} gives it {}", args_n(targs.len()), short(x), a.len())));
        }
        let mut args = vec![];
        for (k, y) in a.iter().enumerate() {
          let e = self.ex(y, scope, cx)?;
          self.expect_at(cx, y, &e.ty, &targs[k], &format!("argument {} of {h} must be", k + 1), None)?;
          args.push(e);
        }
        return Ok(mk(ExprK::TCall { param: h.into(), args }, (**tret).clone()));
      }
      return Err(err(where_, "E003", format!("{h} is not a function")));
    }
    // a method: O.le with O an interface parameter, or le inside an interface
    if let Some(dot) = h.rfind('.').filter(|&d| d > 0) {
      let (pre, mname) = (&h[..dot], &h[dot + 1..]);
      if let Some(ip) = scope.get(pre).filter(|l| l.kind == LocalKind::Iface).cloned() {
        return self.icall(pre, &ip.ty, mname, a, scope, cx);
      }
    }
    if let Some(iname) = &cx.iface {
      let iface = self.ifaces[iname].clone();
      if iface.method(h).is_some() {
        let tself = Ty::Iface(iface.name.clone(), iface.tparams.iter().map(|p| Ty::Tv(p.clone())).collect());
        return self.icall("$self", &tself, h, a, scope, cx);
      }
    }
    if self.ctors.contains_key(h) {
      return self.ctor_app(h, a, scope, cx);
    }
    if self.defs.contains_key(h) {
      return self.call_def(h, a, scope, cx);
    }
    if self.props.contains_key(h) {
      return Err(err(where_, "E003", format!("{h} is a theorem, not a function; cite it in a proof with :use")).about(&items[0]));
    }
    if self.all_names.contains(h) {
      return Err(err(where_, "E006", format!("{h} is used before its definition (definitions come before use)")).about(&items[0]));
    }
    let other = match h {
      "cond" => Some("write nested ifs, as (if a x (if b y z))"),
      "lambda" => Some("a function passed to a def is (fn (x) ..)"),
      "let*" => Some("let binds in order, so (let ((x 1) (y x)) ..) does it"),
      "equal" | "eq" | "eql" | "==" => Some("equality is ="),
      "car" | "cdr" | "first" | "rest" | "null" | "endp" | "consp" => Some("take a list apart with (match xs (nil ..) ((cons h t) ..))"),
      "when" | "unless" => Some("an if has both branches: (if test then else)"),
      "case" => Some("take a value apart with match"),
      "quote" => Some("write a list as (list 1 2 3)"),
      _ => None,
    };
    if let Some(o) = other {
      return Err(err(where_, "E002", format!("unknown function {h}: {o}")).about(&items[0]));
    }
    Err(err(where_, "E002", format!("unknown function {h}{}", self.near_name(h, scope, true))).about(&items[0]))
  }

  fn let_(&mut self, binds: &[Sexp], k: usize, body: &Sexp, scope: &Scope, cx: &Cx, want: Option<&Want>) -> Result<Expr> {
    if k == binds.len() {
      return self.ex_want(body, scope, cx, want);
    }
    let b = &binds[k];
    let Some(pair) = b.as_list().filter(|l| l.len() == 2 && l[0].as_sym().is_some()) else {
      return Err(err(&cx.where_, "E001", format!("let: a binding is (x e), got {b}")).about(b));
    };
    let value = self.ex(&pair[1], scope, cx)?;
    let name: Sym = pair[0].as_sym().unwrap().into();
    let sc2 = scope.with(name.clone(), Local { ty: value.ty.clone(), kind: LocalKind::Val });
    let body = self.let_(binds, k + 1, body, &sc2, cx, want)?;
    let ty = body.ty.clone();
    Ok(mk(ExprK::Let { name, value: Box::new(value), body: Box::new(body) }, ty))
  }

  fn symbol(&mut self, s: &str, scope: &Scope, cx: &Cx) -> Result<Expr> {
    let where_ = &*cx.where_;
    if s == "true" || s == "false" {
      return Ok(mk(ExprK::Bool(s == "true"), bool_()));
    }
    if let Some(local) = scope.get(s) {
      if local.kind != LocalKind::Val {
        let what = if local.kind == LocalKind::Fn { "function" } else { "interface" };
        return Err(err(where_, "E003", format!("{s} is a {what} parameter; call it, or pass it to a def")));
      }
      return Ok(mk(ExprK::Var(s.into()), local.ty.clone()));
    }
    if self.ctors.contains_key(s) {
      return self.ctor_app(s, &[], scope, cx);
    }
    // (a constant: its def, called)
    if let Some(d) = self.defs.get(s).filter(|d| d.constant) {
      return Ok(mk(ExprK::Call { name: s.into(), targs: vec![], args: vec![] }, d.ret.clone()));
    }
    if self.defs.contains_key(s) {
      return Err(err(where_, "E003", format!("{s} is a def; call it as ({s} ...)")));
    }
    if self.all_names.contains(s) {
      return Err(err(where_, "E006", format!("{s} is used before its definition (definitions come before use)")));
    }
    if s.starts_with('\'') {
      return Err(err(where_, "E001", format!("there is no quote: write a list as (list 1 2 3), and nil for the empty list")));
    }
    Err(err(where_, "E002", format!("unknown name {s}{}", self.near_name(s, scope, false))))
  }

  fn ctor_app(&mut self, name: &str, a: &[Sexp], scope: &Scope, cx: &Cx) -> Result<Expr> {
    let (result, fields) = self.ctor_type(name);
    if a.len() != fields.len() {
      let n = fields.len();
      return Err(err(&cx.where_, "E001", format!("{name} takes {}, but is given {}", args_n(n), a.len())));
    }
    let fnames: Vec<Sym> = self.ctors[name].fields.iter().map(|f| f.name.clone()).collect();
    let mut args = vec![];
    for (k, y) in a.iter().enumerate() {
      let w = Want { ty: fields[k].clone(), why: format!("the type of field {} of {name}", fnames[k]) };
      let e = self.ex_want(y, scope, cx, Some(&w))?;
      self.expect_at(cx, y, &e.ty, &fields[k], &format!("field {} of {name} must be", fnames[k]), None)?;
      args.push(e);
    }
    Ok(mk(ExprK::Ctor { name: name.into(), args }, result))
  }

  fn icall(&mut self, param: &str, itype: &Ty, mname: &str, a: &[Sexp], scope: &Scope, cx: &Cx) -> Result<Expr> {
    let Ty::Iface(iname, iargs) = itype else { unreachable!() };
    let iface = self.ifaces[iname].clone();
    let Some(m) = iface.method(mname).cloned() else { return Err(err(&cx.where_, "E002", format!("{} has no method {mname}", iface.name))) };
    let tm: HashMap<Sym, Ty> = iface.tparams.iter().cloned().zip(iargs.iter().cloned()).collect();
    if a.len() != m.params.len() {
      return Err(err(&cx.where_, "E001", format!("{param}.{mname} takes {}, but is given {}", args_n(m.params.len()), a.len())));
    }
    let mut args = vec![];
    for (k, y) in a.iter().enumerate() {
      let e = self.ex(y, scope, cx)?;
      self.expect_at(cx, y, &e.ty, &subst(&m.params[k].ty, &tm), &format!("argument {} of {mname} must be", m.params[k].name), None)?;
      args.push(e);
    }
    Ok(mk(ExprK::ICall { param: param.into(), iface: iface.name.clone(), method: mname.into(), args }, subst(&m.ret, &tm)))
  }

  fn call_def(&mut self, name: &str, a: &[Sexp], scope: &Scope, cx: &Cx) -> Result<Expr> {
    let where_ = cx.where_.clone();
    let d = self.defs[name].clone();
    if d.io && !cx.io {
      let who = if cx.in_prop { "properties" } else { "pure defs" };
      return Err(err(&where_, "E012", format!("{name} returns IO, which {who} cannot use")));
    }
    if a.len() != d.params.len() {
      let n = d.params.len();
      return Err(err(&where_, "E001", format!("{name} takes {}, but is given {}", args_n(n), a.len())));
    }
    let tm = self.metas.instantiate(&d.tvs);
    let mut targs = vec![];
    let mut args = vec![];
    for (k, p) in d.params.iter().enumerate() {
      let pt = subst(&p.ty, &tm);
      if pt.is_template() {
        targs.push(self.targ(&a[k], &pt, scope, cx, &format!("argument {} of {name}", p.name))?);
      } else {
        let w = Want { ty: pt.clone(), why: format!("the type of argument {} of {name}", p.name) };
        let e = self.ex_want(&a[k], scope, cx, Some(&w))?;
        self.expect_at(cx, &a[k], &e.ty, &pt, &format!("argument {} of {name} must be", p.name), None)?;
        args.push(e);
      }
    }
    let node = mk(ExprK::Call { name: name.into(), targs, args }, subst(&d.ret, &tm));
    if let Some((sname, templates)) = &cx.self_ {
      if &**sname == name {
        self.self_call(&node, sname, templates)?;
      }
    }
    // a call of another def of the group: no argument calls the group (nested recursion)
    if cx.group.iter().any(|g| &**g == name) {
      let ExprK::Call { args, .. } = &node.k else { unreachable!() };
      if let Some(g) = cx.group.iter().find(|g| args.iter().any(|y| mentions_call(y, g))) {
        return Err(err(&where_, "E009", format!("nested recursion: an argument of a call of {name} calls {g}, of the same mutual group")));
      }
    }
    Ok(node)
  }

  fn self_call(&self, node: &Expr, sname: &str, templates: &[Sym]) -> Result<()> {
    let ExprK::Call { args, targs, .. } = &node.k else { unreachable!() };
    // nested recursion: an argument mentions the def itself
    if args.iter().any(|y| mentions_call(y, sname)) {
      return Err(err(sname, "E009", format!("nested recursion: an argument of a recursive call of {sname} calls {sname}")));
    }
    // a template argument of a recursive call is the parameter itself, or does not mention the template parameters
    for (k, t) in targs.iter().enumerate() {
      let p = &templates[k];
      if matches!(t, Targ::TParam(n) | Targ::IParam(n) if n == p) {
        continue;
      }
      if mentions_templates(t, templates) {
        return Err(err(
          sname,
          "E008",
          format!(
            "the recursive call passes {} for {p}; it must be {p} itself or not mention {}, or each level would need a new function",
            t.name(),
            templates.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(", ")
          ),
        ));
      }
    }
    Ok(())
  }

  fn targ(&mut self, x: &Sexp, pt: &Ty, scope: &Scope, cx: &Cx, what: &str) -> Result<Targ> { self.targ1(x, pt, scope, cx, what).map_err(|e| e.about(x)) }

  fn targ1(&mut self, x: &Sexp, pt: &Ty, scope: &Scope, cx: &Cx, what: &str) -> Result<Targ> {
    let where_ = cx.where_.clone();
    if let Ty::Fn(pargs, pret) = pt {
      if let Some(s) = x.as_sym() {
        if let Some(local) = scope.get(s).cloned() {
          if local.kind == LocalKind::Fn {
            self.expect_at(cx, x, &local.ty, pt, &format!("{what} must be"), None)?;
            return Ok(Targ::TParam(s.into()));
          }
          return Err(err(&where_, "E003", format!("{what}: {s} is not a function")));
        }
        let Some(d) = self.defs.get(s).cloned() else {
          if let Some(n) = OPS.iter().find(|o| o.0 == s).map(|o| o.1).or_else(|| self.ctors.get(s).map(|c| c.fields.len())) {
            return self.op_targ(s, n, pt, scope, cx, what);
          }
          let code = if self.all_names.contains(s) { "E006" } else { "E002" };
          return Err(err(&where_, code, format!("{what}: unknown function {s}{}", self.near_name(s, scope, true))));
        };
        if d.params.iter().any(|p| p.ty.is_template()) {
          return Err(err(&where_, "E003", format!("{what}: {s} takes function parameters itself; pass (fn ...) instead")));
        }
        let tm = self.metas.instantiate(&d.tvs);
        let fty = Ty::Fn(d.params.iter().map(|p| subst(&p.ty, &tm)).collect(), Rc::new(subst(&d.ret, &tm)));
        self.expect_at(cx, x, &fty, pt, &format!("{what} must be"), None)?;
        if d.io {
          return Err(err(&where_, "E012", format!("{what}: {s} returns IO")));
        }
        // (a def passing itself: its compiled function would need itself first, M9.2)
        if *s == *where_ {
          return Err(err(&where_, "E008", format!("{what}: {s} passes itself to a higher-order def; recursion through a function argument is not supported: write the list case as a def of its own in a mutual-recursion group")));
        }
        return Ok(Targ::Def(s.into()));
      }
      if x.head() == Some("fn") {
        let l = x.as_list().unwrap();
        let ps = l.get(1).and_then(Sexp::as_list);
        let Some(ps) = ps.filter(|ps| ps.len() == pargs.len() && l.len() == 3) else {
          let names: Vec<String> = (0..pargs.len()).map(|k| format!("x{}", k + 1)).collect();
          return Err(err(&where_, "E001", format!("{what} is a function of {}, {}: write (fn ({}) body)", args_n(pargs.len()), self.metas.show(pt), names.join(" "))));
        };
        let mut sc = scope.clone();
        let mut names = vec![];
        for (k, p) in ps.iter().enumerate() {
          let n: Sym = match p.as_list() {
            Some(pl) => {
              let t = self.ptype(pl.get(1).unwrap_or(&Sexp::sym("?")), &where_)?;
              self.expect_at(cx, p, &t, &pargs[k], &format!("parameter {} of {what} must be", k + 1), None)?;
              pl.first().and_then(Sexp::as_sym).unwrap_or("?").into()
            }
            None => p.as_sym().unwrap_or("?").into(),
          };
          sc = sc.with(n.clone(), Local { ty: pargs[k].clone(), kind: LocalKind::Val });
          names.push(n);
        }
        let w = Want { ty: (**pret).clone(), why: format!("the result type of {what}") };
        let mut cx2 = cx.clone();
        cx2.lams.extend(names.iter().cloned());
        let b = self.ex_want(&l[2], &sc, &cx2, Some(&w))?;
        // (a lambda in a def's body that captures a value of the def: the def
        // runs, but the logic cannot state its equation yet)
        if cx.self_.is_some() && !cx.in_prop && !self.capture_errors.contains_key(&where_) {
          let mut free = vec![];
          free_vals(&b, &mut cx2.lams.clone(), &mut free);
          let captured: Vec<Sym> = free.into_iter().filter(|n| scope.get(n).is_some_and(|l| l.kind == LocalKind::Val)).collect();
          if let Some(k) = captured.first() {
            let e = err(
              &where_,
              "E016",
              format!(
                "{what}: the lambda captures {k} from {where_}, and proofs about a def whose lambda captures a parameter are not supported yet ({where_} still runs and tests). Either prove the generic theorem, with the function as a parameter of the theorem ((f (-> ..))), or write the step as a named def that takes {k} as an argument and recurses itself, in place of the lambda"
              ),
            )
            .about(x);
            self.capture_errors.insert(where_.clone(), e);
          }
        }
        self.expect_at(cx, &l[2], &b.ty, pret, &format!("the lambda's body for {what} must return"), None)?;
        if mentions_call(&b, &where_) {
          return Err(err(&where_, "E008", format!("{what}: the lambda calls {where_} itself; recursion through a function argument is not supported: write the list case as a def of its own in a mutual-recursion group")));
        }
        return Ok(Targ::Lam { params: names, body: Box::new(b), ty: pt.clone() });
      }
      return Err(err(&where_, "E003", format!("{what} must be a def name or a (fn ...) lambda")));
    }
    // an interface
    let Ty::Iface(pname, _) = pt else { unreachable!() };
    let Some(s) = x.as_sym() else { return Err(err(&where_, "E003", format!("{what} must be an impl of {pname}"))) };
    if let Some(local) = scope.get(s).filter(|l| l.kind == LocalKind::Iface).cloned() {
      self.expect_at(cx, x, &local.ty, pt, &format!("{what} must be"), None)?;
      return Ok(Targ::IParam(s.into()));
    }
    let Some(imp) = self.impls.get(s).cloned() else { return Err(err(&where_, "E002", format!("{what}: unknown impl {s}"))) };
    self.expect_at(cx, x, &Ty::Iface(imp.iface.clone(), imp.targs.clone().into()), pt, &format!("{what} must be"), None)?;
    Ok(Targ::Impl(s.into()))
  }

  /// A built-in operator or a constructor `s` of arity `n` passed for a
  /// function parameter of type `pt`: the lambda `(fn (x1 .. xn) (s x1 .. xn))`.
  fn op_targ(&mut self, s: &str, n: usize, pt: &Ty, scope: &Scope, cx: &Cx, what: &str) -> Result<Targ> {
    let Ty::Fn(pargs, pret) = pt else { unreachable!() };
    let names: Vec<Sym> = (1..=pargs.len()).map(|k| format!("x{k}").into()).collect();
    let vars = names.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ");
    let write = format!("write (fn ({vars}) ...) instead");
    let what_ty = format!("{what} is a function of {}, {}", args_n(pargs.len()), self.metas.show(pt));
    if n != pargs.len() {
      let kind = if self.ctors.contains_key(s) { "the constructor" } else { "the operator" };
      return Err(err(&cx.where_, "E003", format!("{what_ty}, but {kind} {s} takes {}: {write}", args_n(n))));
    }
    let mut sc = scope.clone();
    for (k, v) in names.iter().enumerate() {
      sc = sc.with(v.clone(), Local { ty: pargs[k].clone(), kind: LocalKind::Val });
    }
    let mut call = vec![Sexp::sym(s)];
    call.extend(names.iter().map(|v| Sexp::Sym(v.clone())));
    let call = Sexp::list(call);
    let kind = if self.ctors.contains_key(s) { "the constructor" } else { "the operator" };
    let misfit = || err(&cx.where_, "E003", format!("{what_ty}, and {kind} {s} does not fit it: {write}"));
    let Ok(b) = self.ex(&call, &sc, cx) else { return Err(misfit()) };
    if !self.metas.unify(&b.ty, pret) {
      return Err(misfit());
    }
    Ok(Targ::Lam { params: names, body: Box::new(b), ty: pt.clone() })
  }

  fn match_(&mut self, x: &Sexp, scope: &Scope, cx: &Cx, want: Option<&Want>) -> Result<Expr> {
    let where_ = cx.where_.clone();
    let items = x.as_list().unwrap();
    if items.len() < 3 {
      return Err(err(&where_, "E004", "match needs at least one case"));
    }
    let scrut = self.ex(&items[1], scope, cx)?;
    let res = self.metas.fresh(false);
    let mut w = want.cloned();
    if let Some(w) = &w {
      self.metas.unify(&res, &w.ty);
    }
    let mut clauses = vec![];
    for cl in &items[2..] {
      let Some(pair) = cl.as_list().filter(|l| l.len() == 2) else {
        return Err(err(&where_, "E001", format!("a match case is (pattern body), got {cl}")).about(cl));
      };
      let mut sc = scope.clone();
      let mut bound = vec![];
      let pat = self.pattern(&pair[0], &scrut.ty, &mut sc, &mut bound, cx).map_err(|e| e.about(&pair[0]))?;
      let body = self.ex_want(&pair[1], &sc, cx, w.as_ref())?;
      let why = w.as_ref().map(|w| w.why.clone());
      self.expect_at(cx, &pair[1], &body.ty, &res, &format!("the case {} must return", short(&pair[0])), why.as_deref())?;
      if w.is_none() {
        w = Some(Want { ty: res.clone(), why: "the type of the cases before it".into() });
      }
      clauses.push(Clause { pat, body });
    }
    // (exhaustiveness is checked once the def's types are known: check_matches)
    self.matches.push((scrut.ty.clone(), clauses.iter().map(|c| c.pat.clone()).collect(), node_key(x), items[2..].iter().map(|cl| (node_key(&cl.as_list().unwrap()[0]), short(&cl.as_list().unwrap()[0]))).collect()));
    Ok(mk(ExprK::Match { scrut: Box::new(scrut), clauses }, res))
  }

  fn pattern(&mut self, p: &Sexp, ty: &Ty, sc: &mut Scope, bound: &mut Vec<Sym>, cx: &Cx) -> Result<Pat> {
    let where_ = cx.where_.clone();
    if p.is_sym("_") {
      return Ok(Pat::Wild(ty.clone()));
    }
    if let Some(s) = p.as_sym().filter(|s| !self.ctors.contains_key(*s)) {
      if s.starts_with(':') {
        return Err(err(&where_, "E001", format!("{s} is not a pattern: a pattern gives all its fields by position, or names each, as (c :f p ..)")).about(p));
      }
      if bound.iter().any(|b| &**b == s) {
        return Err(err(&where_, "E011", format!("{s} appears twice in a pattern")));
      }
      bound.push(s.into());
      *sc = sc.with(s.into(), Local { ty: ty.clone(), kind: LocalKind::Val });
      return Ok(Pat::Var(s.into(), ty.clone()));
    }
    let (cn, ps): (Sexp, &[Sexp]) = match p.as_list() {
      Some(l) if !l.is_empty() => (l[0].clone(), &l[1..]),
      _ => (p.clone(), &[]),
    };
    if matches!(p, Sexp::Num(_) | Sexp::Str(_)) {
      return Err(err(&where_, "E001", format!("{p} is not a pattern: a pattern is a constructor with its fields, or a name; compare a number or a string with if and =")).about(p));
    }
    let Some(c) = cn.as_sym().filter(|c| self.ctors.contains_key(*c)) else {
      return Err(err(&where_, "E002", format!("unknown constructor {cn} in a pattern{}", self.near_name(&cn.to_string(), &Scope::default(), false))).about(p));
    };
    let c: Sym = c.into();
    let (result, fields) = self.ctor_type(&c);
    if !self.metas.unify(&result, ty) {
      return Err(err(&where_, "E003", format!("the pattern {} matches a {}, but the value matched has type {}", short(p), self.metas.show(&result), self.metas.show(ty))).about(p));
    }
    if ps.first().and_then(fields::keyword).is_some() {
      let args = self.keyword_fields(&c, ps, &fields, sc, bound, cx)?;
      return Ok(Pat::Ctor(c, args, ty.clone()));
    }
    if ps.len() != fields.len() {
      let n = fields.len();
      return Err(err(&where_, "E001", format!("{c} has {n} field{}, but the pattern {} gives {}", if n == 1 { "" } else { "s" }, short(p), ps.len())).about(p));
    }
    let mut args = vec![];
    for (k, q) in ps.iter().enumerate() {
      args.push(self.pattern(q, &fields[k], sc, bound, cx)?);
    }
    Ok(Pat::Ctor(c, args, ty.clone()))
  }

  /// Every match elaborated since `self.matches` was cleared is exhaustive
  /// (once types are known); an error is about the match.
  fn check_matches(&mut self, where_: &str) -> Result<()> {
    let ms = std::mem::take(&mut self.matches);
    for (ty, pats, key, cases) in ms {
      let rows: Vec<Vec<Pat>> = pats.into_iter().map(|p| vec![p]).collect();
      // (a case that the cases before it cover never runs: E022)
      for k in 1..rows.len() {
        if !self.useful(&rows[..k], &rows[k], std::slice::from_ref(&ty)) {
          let (ckey, text) = &cases[k];
          let mut e = err(where_, "E022", format!("the case {text} is never reached: the cases before it cover every value it matches"));
          e.node = Some(*ckey);
          return Err(e);
        }
      }
      if let Some(missing) = self.uncovered(&rows, &[ty]) {
        let m = missing[0].clone();
        let mut e = err(where_, "E004", format!("match is not exhaustive: {} is not covered", show(&m))).with_extra(vec![Sexp::sym(":missing"), m]);
        e.node = Some(key);
        return Err(e);
      }
    }
    Ok(())
  }

  /// Whether some value matches the row `q` and none of `rows`.
  fn useful(&self, rows: &[Vec<Pat>], q: &[Pat], tys: &[Ty]) -> bool {
    if tys.is_empty() {
      return rows.is_empty();
    }
    let t = self.metas.prune(&tys[0]);
    let d = t.con_name().and_then(|n| self.types.get(n)).filter(|d| !d.opaque);
    let on = |cname: &Sym, d: &TypeDef| -> bool {
      let Ty::Con(_, targs) = &t else { unreachable!() };
      let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
      let ftys: Vec<Ty> = self.ctors[cname].fields.iter().map(|f| subst(&f.ty, &m)).collect();
      let spec = |r: &[Pat]| -> Option<Vec<Pat>> {
        let mut row = match &r[0] {
          Pat::Ctor(n, args, _) => {
            if n != cname {
              return None;
            }
            args.clone()
          }
          _ => ftys.iter().map(|t| Pat::Wild(t.clone())).collect(),
        };
        row.extend(r[1..].iter().cloned());
        Some(row)
      };
      let sub: Vec<Vec<Pat>> = rows.iter().filter_map(|r| spec(r)).collect();
      let Some(q2) = spec(q) else { return false };
      let mut tys2 = ftys.clone();
      tys2.extend(tys[1..].iter().cloned());
      self.useful(&sub, &q2, &tys2)
    };
    if let Some(d) = d {
      if let Pat::Ctor(c, ..) = &q[0] {
        return on(c, d);
      }
      if rows.iter().any(|r| matches!(r[0], Pat::Ctor(..))) {
        return d.ctors.iter().any(|c| on(c, d));
      }
    }
    let rest: Vec<Vec<Pat>> = rows.iter().filter(|r| !matches!(r[0], Pat::Ctor(..))).map(|r| r[1..].to_vec()).collect();
    self.useful(&rest, &q[1..], &tys[1..])
  }

  /// A row of patterns (as s-expressions) that `rows` do not cover, or None.
  fn uncovered(&self, rows: &[Vec<Pat>], tys: &[Ty]) -> Option<Vec<Sexp>> {
    if tys.is_empty() {
      return if rows.is_empty() { Some(vec![]) } else { None };
    }
    let t = self.metas.prune(&tys[0]);
    let d = t.con_name().and_then(|n| self.types.get(n));
    let has_ctor = rows.iter().any(|r| matches!(r[0], Pat::Ctor(..)));
    if let (Some(d), true) = (d, has_ctor) {
      if !d.opaque {
        let Ty::Con(_, targs) = &t else { unreachable!() };
        for cname in &d.ctors {
          let c = &self.ctors[cname];
          let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
          let ftys: Vec<Ty> = c.fields.iter().map(|f| subst(&f.ty, &m)).collect();
          let mut sub = vec![];
          for r in rows {
            match &r[0] {
              Pat::Ctor(n, args, _) => {
                if n == cname {
                  let mut row = args.clone();
                  row.extend(r[1..].iter().cloned());
                  sub.push(row);
                }
              }
              _ => {
                let mut row: Vec<Pat> = ftys.iter().map(|t| Pat::Wild(t.clone())).collect();
                row.extend(r[1..].iter().cloned());
                sub.push(row);
              }
            }
          }
          let mut tys2 = ftys.clone();
          tys2.extend(tys[1..].iter().cloned());
          if let Some(miss) = self.uncovered(&sub, &tys2) {
            let n = c.fields.len();
            let head = if n > 0 {
              let mut v = vec![Sexp::Sym(c.name.clone())];
              v.extend(miss[..n].iter().cloned());
              Sexp::list(v)
            } else {
              Sexp::Sym(c.name.clone())
            };
            let mut out = vec![head];
            out.extend(miss[n..].iter().cloned());
            return Some(out);
          }
        }
        return None;
      }
    }
    let rest: Vec<Vec<Pat>> = rows.iter().filter(|r| !matches!(r[0], Pat::Ctor(..))).map(|r| r[1..].to_vec()).collect();
    let miss = self.uncovered(&rest, &tys[1..])?;
    let mut out = vec![Sexp::sym("_")];
    out.extend(miss);
    Some(out)
  }

  /// Resolve types once a definition is checked; numeric literals default to `Nat`.
  fn finish(&mut self, e: &mut Expr) {
    let metas = &mut self.metas;
    walk_mut(e, &mut |n| {
      n.ty = metas.zonk(&n.ty, true);
      match &mut n.k {
        ExprK::Prim { nty: Some(t), .. } => *t = metas.zonk(t, true),
        ExprK::Call { targs, .. } => {
          for t in targs {
            if let Targ::Lam { ty, .. } = t {
              *ty = metas.zonk(ty, true);
            }
          }
        }
        ExprK::Match { clauses, .. } => {
          for c in clauses {
            walk_pat_mut(&mut c.pat, &mut |t| *t = metas.zonk(t, true));
          }
        }
        _ => {}
      }
    });
  }

  /// Elaborate a term for a query, with the given variables in scope.
  pub fn term(&mut self, x: &Sexp, vars: &[(Sym, Ty)], where_: &str) -> Result<Expr> {
    let mut scope = Scope::default();
    for (n, t) in vars {
      scope = scope.with(n.clone(), local_of(t));
    }
    let cx = Cx { where_: where_.into(), self_: None, io: false, iface: None, in_prop: true, group: vec![], lams: vec![] };
    self.matches.clear();
    let mut e = self.ex(x, &scope, &cx)?;
    self.finish(&mut e);
    self.check_matches(where_)?;
    Ok(e)
  }

  /// Elaborate a query term whose free variables get inferred types: the
  /// variables (in order of appearance) with their types, and the term.
  pub fn term_free(&mut self, x: &Sexp, where_: &str) -> Result<(Vec<Param>, Expr)> { self.term_typed(x, &[], where_) }

  /// As [`Program::term_free`], the variables in `known` with their given types.
  /// Whether a name is defined anywhere in the files loaded (a def, type,
  /// constructor, interface, impl or theorem, before or after this point).
  pub fn name_taken(&self, n: &str) -> bool {
    self.all_names.contains(n) || self.defs.contains_key(n) || self.props.contains_key(n) || self.ctors.contains_key(n) || self.types.contains_key(n) || self.ifaces.contains_key(n) || self.impls.contains_key(n)
  }

  /// The free variables of a term, in order of appearance.
  pub fn free_names(&self, x: &Sexp) -> Vec<Sym> {
    let mut names = vec![];
    self.free_vars(x, &mut vec![], &mut names);
    names
  }

  pub fn term_typed(&mut self, x: &Sexp, known: &[(Sym, Ty)], where_: &str) -> Result<(Vec<Param>, Expr)> {
    let mut names: Vec<Sym> = vec![];
    self.free_vars(x, &mut vec![], &mut names);
    let vars: Vec<(Sym, Ty)> = names.iter().map(|n| (n.clone(), known.iter().find(|(m, _)| m == n).map_or_else(|| self.metas.fresh(false), |(_, t)| t.clone()))).collect();
    let e = self.term(x, &vars, where_)?;
    let params = vars.iter().map(|(n, t)| Param { name: n.clone(), ty: self.metas.zonk(t, true) }).collect();
    Ok((params, e))
  }

  fn free_vars(&self, x: &Sexp, bound: &mut Vec<Sym>, acc: &mut Vec<Sym>) {
    let known = |s: &str| s == "true" || s == "false" || s == "_" || s.starts_with(':') || self.ctors.contains_key(s) || self.defs.contains_key(s) || self.impls.contains_key(s);
    match x {
      Sexp::Sym(s) => {
        let op = s.starts_with(|c: char| "-+*/%<>=?".contains(c));
        if !known(s) && !bound.contains(s) && !acc.contains(s) && !op {
          acc.push(s.clone());
        }
      }
      Sexp::List(items) if !items.is_empty() => {
        let n = bound.len();
        match items[0].as_sym() {
          Some("let") if items.len() == 3 && items[1].as_list().is_some() => {
            for b in items[1].as_list().unwrap() {
              if let Some(pair) = b.as_list().filter(|l| l.len() == 2) {
                self.free_vars(&pair[1], bound, acc);
                if let Some(v) = pair[0].as_sym() {
                  bound.push(v.into());
                }
              }
            }
            self.free_vars(&items[2], bound, acc);
          }
          Some("fn") if items.len() == 3 && items[1].as_list().is_some() => {
            for p in items[1].as_list().unwrap() {
              let v = p.as_list().and_then(|l| l.first()).unwrap_or(p);
              if let Some(v) = v.as_sym() {
                bound.push(v.into());
              }
            }
            self.free_vars(&items[2], bound, acc);
          }
          Some("match") if items.len() >= 2 => {
            self.free_vars(&items[1], bound, acc);
            for cl in &items[2..] {
              if let Some(pair) = cl.as_list().filter(|l| l.len() == 2) {
                let m = bound.len();
                self.pat_vars(&pair[0], bound);
                self.free_vars(&pair[1], bound, acc);
                bound.truncate(m);
              }
            }
          }
          Some(_) => items[1..].iter().for_each(|y| self.free_vars(y, bound, acc)),
          None => items.iter().for_each(|y| self.free_vars(y, bound, acc)),
        }
        bound.truncate(n);
      }
      _ => {}
    }
  }

  fn pat_vars(&self, p: &Sexp, bound: &mut Vec<Sym>) {
    match p {
      Sexp::Sym(s) if !self.ctors.contains_key(&**s) && !s.starts_with(':') => bound.push(s.clone()),
      Sexp::List(l) => l[1.min(l.len())..].iter().for_each(|q| self.pat_vars(q, bound)),
      _ => {}
    }
  }

  /// The impls of an interface, in definition order.
  pub fn impls_of(&self, iface: &str) -> Vec<&Impl> {
    self.impl_order.iter().map(|n| &self.impls[n]).filter(|i| &*i.iface == iface).collect()
  }

  /// The files `file` imports, transitively, and itself.
  pub fn closure(&self, file: FileId) -> HashSet<FileId> {
    let mut seen = HashSet::new();
    let mut stack = vec![file];
    while let Some(f) = stack.pop() {
      if seen.insert(f) {
        stack.extend(self.files[f].imports.iter().copied());
      }
    }
    seen
  }
}

fn mentions_call(e: &Expr, name: &str) -> bool {
  let mut found = false;
  walk(e, &mut |n| {
    if let ExprK::Call { name: m, .. } = &n.k {
      if &**m == name {
        found = true;
      }
    }
  });
  found
}

fn mentions_templates(t: &Targ, names: &[Sym]) -> bool {
  match t {
    Targ::TParam(n) | Targ::IParam(n) => names.contains(n),
    Targ::Lam { body, .. } => {
      let mut found = false;
      walk(body, &mut |n| match &n.k {
        ExprK::TCall { param, .. } | ExprK::ICall { param, .. } if names.contains(param) => found = true,
        ExprK::Call { targs, .. } => {
          if targs.iter().any(|u| mentions_templates(u, names)) {
            found = true;
          }
        }
        _ => {}
      });
      found
    }
    _ => false,
  }
}

pub fn absolute(p: &Path) -> PathBuf {
  let p = if p.is_absolute() { p.to_path_buf() } else { std::env::current_dir().unwrap_or_default().join(p) };
  // normalize . and .. without touching the file system
  let mut out = PathBuf::new();
  for c in p.components() {
    match c {
      std::path::Component::ParentDir => {
        out.pop();
      }
      std::path::Component::CurDir => {}
      c => out.push(c),
    }
  }
  out
}

fn base_name(p: &Path) -> String { p.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default() }

#[cfg(test)]
mod tests {
  use super::*;

  struct Mem(HashMap<PathBuf, String>);
  impl Source for Mem {
    fn read(&self, path: &Path) -> Option<String> { self.0.get(path).cloned() }
  }

  fn load(src: &str) -> Result<Program> {
    let mut p = Program::new();
    p.load_base()?;
    let path = PathBuf::from("/t/main.provable");
    let mem = Mem([(path.clone(), src.to_string())].into());
    p.load_file(&path, &mem)?;
    Ok(p)
  }

  #[test]
  fn base_loads() {
    let p = load("").unwrap();
    assert!(p.defs.contains_key("len"));
    assert!(p.impls.contains_key("NatOrder"));
  }

  #[test]
  fn recursive_def_has_measure_item() {
    let p = load("(defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))").unwrap();
    assert_eq!(p.defs["ln"].self_calls, 1);
    assert!(p.items.iter().any(|i| &*i.name == "ln.measure.1"));
  }

  #[test]
  fn errors() {
    let e = load("(defun f ((x Nat)) Bool x)").err().unwrap();
    assert_eq!((e.code, e.message.as_str()), ("E003", "x has type Nat, but f must return Bool."));
    assert_eq!(e.at.map(|a| (a.line, a.col)), Some((1, 25)));
    let e = load("(defun f ((x Nat)) (Maybe Nat)\n  (match x (_ x)))").err().unwrap();
    assert_eq!(e.message, "x has type Nat, but the case _ must return (Maybe Nat), the result type of f. Did you mean (some x)?");
    assert_eq!(e.at.map(|a| (a.line, a.col)), Some((2, 15)));
    let e = load("(defun f ((xs (List Nat))) Nat (match xs (nil 0)))").err().unwrap();
    assert_eq!(e.code, "E004");
    assert_eq!(e.message, "match is not exhaustive: (cons _ _) is not covered");
    let e = load("(defun f (x) Nat x)").err().unwrap();
    assert_eq!(e.code, "E007");
    let e = load("(defun f ((x Nat)) Nat (g x)) (defun g ((x Nat)) Nat x)").err().unwrap();
    assert_eq!(e.code, "E006");
    let e = load("(deftype T (mk (x T)))").err().unwrap();
    assert_eq!(e.code, "E005");
  }

  #[test]
  fn aliases_expand_where_types_are_written() {
    let p = load(
      "(deftype (Entry K V) (entry (key K) (val V)))
       (defalias (Map K V) (List (Entry K V)))
       (defalias (Flip A B) (Map B A))
       (defun f ((m (Map Nat Bool)) (g (-> (Flip K V) Nat))) (Flip K V) nil)",
    )
    .unwrap();
    let f = &p.defs["f"];
    let shown: Vec<String> = f.params.iter().map(|q| p.metas.show(&q.ty)).chain([p.metas.show(&f.ret)]).collect();
    assert_eq!(shown, ["(List (Entry Nat Bool))", "(-> (List (Entry V K)) Nat)", "(List (Entry V K))"]);
    assert!(!p.types.contains_key("Map") && p.aliases.contains_key("Flip"));
  }
}
