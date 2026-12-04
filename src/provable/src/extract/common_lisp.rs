//! The Common Lisp target, `--target common-lisp`, the default (ADR 0008): Provable Lisp's checked
//! types and defuns as Common Lisp code, which `sbcl --script` runs.
//!
//! The mapping (ADR 0008 points 5 and 6, made precise by running it):
//!
//! - **Packages.** The runtime is the package `provable-prelude`, emitted with
//!   the base file. The extracted code is in `provable-user`, which uses
//!   `common-lisp` and the prelude and *shadows* every `common-lisp` symbol
//!   the code defines (`append`, `nth`, ..), so names are kept. Any
//!   `common-lisp` operator the code needs whose name it shadows is written
//!   `cl:op`. Common Lisp reads names without case: two names that fold to
//!   one in the same namespace are E040.
//! - **Values.** `Nat`/`Int` are integers, `Bool` is `t`/`nil`, `String` a
//!   string, `(List A)` a list, `none` is `nil` and `(some x)` a `some`
//!   struct, `unit` a `unit` struct. Each other constructor is a `defstruct`
//!   with a positional constructor, `(make-point x y)`, its predicate
//!   `point-p` and its accessors `point-x`.
//! - **Variables** whose names are `common-lisp` symbols (`t`, `list`, ..) are
//!   renamed with a `%` suffix, since some (`t`, `pi`) cannot be bound.
//! - **Equality, size and printing** follow Provable Lisp, not Common Lisp: `=` is
//!   `=` at numbers, `eq` at Bools and the prelude's generic `provable=`
//!   elsewhere (a method per struct; `equalp` would compare strings without
//!   case). `print` shows a value as `provable run` does, `(list 1 2)`,
//!   `(some 3)`, `"a"`, by its static type, since `nil` is false, the empty
//!   list and `none` alike: each type gets a `provable-show-..` function.
//! - **Arithmetic.** Nat `-` truncates at 0; `/` and `%` are `floor` and
//!   `mod`, with `(/ x 0) = 0` and `(% x 0) = x`.
//! - **Constants** are functions of no arguments, `(limit)`, whose value is
//!   computed once, when the file loads (`load-time-value`).
//! - **Files.** With `-o DIR`, each file loads what it imports (once,
//!   relative to itself). The file asked for ends with `(main)` when the
//!   closure has a `main`, so `sbcl --script DIR/main.lisp` runs what
//!   `provable run` runs.

use super::{show_ty, Target};
use crate::elab::{Clause, Def, Expr, ExprK, FileId, Iface, Impl, ItemKind, Pat, Prim, Program, Targ, TypeDef};
use crate::syntax::{Error, Result};
use crate::types::Ty;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub struct CommonLisp;

pub const COMMON_LISP: CommonLisp = CommonLisp;

/// The `common-lisp` package's external symbols (SBCL 2.6.9), lowercase.
const CL_SYMBOLS: &str = include_str!("cl-symbols.txt");

fn cl_symbols() -> &'static HashSet<&'static str> {
  static S: std::sync::OnceLock<HashSet<&'static str>> = std::sync::OnceLock::new();
  S.get_or_init(|| CL_SYMBOLS.lines().map(str::trim).filter(|l| !l.is_empty()).collect())
}

/// The names the prelude defines; the extracted code may not define them.
const PRELUDE_NAMES: &[&str] = &[
  "some", "make-some", "some-p", "some-value", "copy-some", "unit", "make-unit", "unit-p", "copy-unit", "provable=", "provable-size", "provable-default",
  "provable-show-int", "provable-show-bool", "provable-show-string", "provable-show-unit", "provable-show-list", "provable-show-maybe", "provable-show-any",
];

thread_local! {
  /// The extraction's state: the shadowed names, and a counter for `match`
  /// temporaries (`%mv0`, ..).
  static CX: RefCell<(HashSet<String>, u32)> = RefCell::new((HashSet::new(), 0));
}

/// The prelude: Provable Lisp's built-in types and operators, with Provable Lisp's semantics.
const PRELUDE: &str = r#"(cl:in-package :cl-user)
(defpackage :provable-prelude
  (:use :common-lisp)
  (:shadow #:some)
  (:export #:some #:make-some #:some-p #:some-value #:unit #:make-unit #:unit-p
           #:provable= #:provable-size #:provable-default
           #:provable-show-int #:provable-show-bool #:provable-show-string #:provable-show-unit
           #:provable-show-list #:provable-show-maybe #:provable-show-any))
(in-package :provable-prelude)

;; (some x) is a struct, none is nil; unit is a struct
(defstruct (some (:constructor make-some (value))) value)
(defstruct (unit (:constructor make-unit ())))

;; Provable Lisp's =: structural, strings with case (a method per extracted struct)
(defgeneric provable= (a b))
(defmethod provable= (a b) (eql a b))
(defmethod provable= ((a number) (b number)) (= a b))
(defmethod provable= ((a string) (b string)) (string= a b))
(defmethod provable= ((a cons) (b cons)) (and (provable= (car a) (car b)) (provable= (cdr a) (cdr b))))
(defmethod provable= ((a some) (b some)) (provable= (some-value a) (some-value b)))
(defmethod provable= ((a unit) (b unit)) t)

;; size: constructors count 1, numbers, Bools and strings 0 (a method per
;; extracted struct; nil counts as the empty list's constructor)
(defgeneric provable-size (x))
(defmethod provable-size (x) 0)
(defmethod provable-size ((x null)) 1)
(defmethod provable-size ((x cons)) (+ 1 (provable-size (car x)) (provable-size (cdr x))))
(defmethod provable-size ((x some)) (+ 1 (provable-size (some-value x))))
(defmethod provable-size ((x unit)) 1)

;; (?? m d)
(defun provable-default (m d) (if (some-p m) (some-value m) d))

;; values shown as provable run prints them, by type
(defun provable-show-int (x) (format nil "~d" x))
(defun provable-show-bool (x) (if x "true" "false"))
(defun provable-show-unit (x) (declare (ignore x)) "unit")
(defun provable-show-string (s)
  (with-output-to-string (o)
    (write-char #\" o)
    (loop for c across s
          for k = (char-code c)
          do (case c
               (#\" (write-string "\\\"" o))
               (#\\ (write-string "\\\\" o))
               (#\Newline (write-string "\\n" o))
               (#\Return (write-string "\\r" o))
               (#\Tab (write-string "\\t" o))
               (#\Backspace (write-string "\\b" o))
               (#\Page (write-string "\\f" o))
               (t (if (< k 32) (format o "\\u~4,'0x" k) (write-char c o)))))
    (write-char #\" o)))
(defun provable-show-list (show xs)
  (if (null xs) "nil" (format nil "(list~{ ~a~})" (mapcar show xs))))
(defun provable-show-maybe (show m)
  (if (some-p m) (format nil "(some ~a)" (funcall show (some-value m))) "none"))
(defun provable-show-any (x) (format nil "~a" x))
"#;

/// The `defpackage` of the extracted code, the same in every file of one
/// extraction: it shadows the `common-lisp` symbols the code defines.
fn user_package(shadow: &HashSet<String>) -> String {
  let mut names: Vec<&String> = shadow.iter().collect();
  names.sort();
  let mut s = String::from("(cl:defpackage :provable-user\n  (:use :common-lisp :provable-prelude)\n  (:shadowing-import-from :provable-prelude #:some)");
  if !names.is_empty() {
    s.push_str("\n  (:shadow");
    for n in names {
      s.push_str(&format!(" #:{n}"));
    }
    s.push(')');
  }
  s.push_str(")\n(cl:in-package :provable-user)\n");
  s
}

/// How a file loads another beside it, once, wherever it is run from.
const LOADER: &str = r#"(cl:in-package :cl-user)
(defvar *provable-loaded* nil)
(unless (fboundp 'provable-load)
  (defun provable-load (name)
    (let ((p (namestring (merge-pathnames name *load-truename*))))
      (unless (member p *provable-loaded* :test #'string=)
        (push p *provable-loaded*)
        (load p)))))
"#;

/// A `common-lisp` operator as the extracted code writes it: `cl:op` when the
/// code shadows its name.
fn cl(op: &str) -> String {
  CX.with(|c| if c.borrow().0.contains(&op.to_ascii_lowercase()) { format!("cl:{op}") } else { op.to_string() })
}

/// A variable: renamed with `%` when it is a `common-lisp` symbol.
fn var(v: &str) -> String {
  if cl_symbols().contains(v.to_ascii_lowercase().as_str()) { format!("{v}%") } else { v.to_string() }
}

fn gensym() -> String {
  CX.with(|c| {
    let mut c = c.borrow_mut();
    c.1 += 1;
    format!("%mv{}", c.1 - 1)
  })
}

/// A function of one argument that shows a value of type `t` as `provable run`
/// prints it; `tvars` names the show functions of the type variables in scope.
fn show_fn(t: &Ty, tvars: &HashMap<String, String>) -> String {
  match t {
    Ty::Con(n, a) => match (&**n, &a[..]) {
      ("Nat" | "Int", _) => "#'provable-show-int".into(),
      ("Bool", _) => "#'provable-show-bool".into(),
      ("String", _) => "#'provable-show-string".into(),
      ("Unit", _) => "#'provable-show-unit".into(),
      ("List", [x]) => format!("(lambda (x) (provable-show-list {} x))", show_fn(x, tvars)),
      ("Maybe", [x]) => format!("(lambda (x) (provable-show-maybe {} x))", show_fn(x, tvars)),
      (_, []) => format!("#'provable-show-{}", n.to_ascii_lowercase()),
      (_, args) => format!("(lambda (x) (provable-show-{} {} x))", n.to_ascii_lowercase(), args.iter().map(|x| show_fn(x, tvars)).collect::<Vec<_>>().join(" ")),
    },
    Ty::Tv(v) => tvars.get(&**v).cloned().unwrap_or_else(|| "#'provable-show-any".into()),
    _ => "#'provable-show-any".into(),
  }
}

/// A struct field's (or slot's) name in Common Lisp.
fn slot(f: &str) -> String { var(f) }

impl CommonLisp {
  fn targ(&self, prog: &Program, t: &Targ, out: &mut String) {
    match t {
      Targ::Def(n) => out.push_str(&format!("#'{n}")),
      Targ::Lam { params, body, .. } => {
        out.push_str(&format!("({} ({}) ", cl("lambda"), params.iter().map(|p| var(p)).collect::<Vec<_>>().join(" ")));
        self.expr(prog, body, out);
        out.push(')');
      }
      Targ::TParam(p) | Targ::IParam(p) => out.push_str(&var(p)),
      Targ::Impl(n) => out.push_str(&format!("({n})")),
    }
  }

  fn call(&self, prog: &Program, f: &str, args: &[Expr], out: &mut String) {
    out.push_str(&format!("({f}"));
    for a in args {
      out.push(' ');
      self.expr(prog, a, out);
    }
    out.push(')');
  }

  fn prim(&self, prog: &Program, op: Prim, args: &[Expr], nty: &Ty, out: &mut String) {
    let ex = |e: &Expr| {
      let mut s = String::new();
      self.expr(prog, e, &mut s);
      s
    };
    let a: Vec<String> = args.iter().map(ex).collect();
    let s = match op {
      Prim::Add => format!("({} {} {})", cl("+"), a[0], a[1]),
      Prim::Mul => format!("({} {} {})", cl("*"), a[0], a[1]),
      // (Provable Lisp's Nat `-` truncates at 0)
      Prim::Sub if nty.is_con("Nat") => format!("({} 0 ({} {} {}))", cl("max"), cl("-"), a[0], a[1]),
      Prim::Sub => format!("({} {} {})", cl("-"), a[0], a[1]),
      // (floor division, with (/ x 0) = 0 and (% x 0) = x; a and b are
      // evaluated once)
      Prim::Div => format!("({} ((%a {}) (%b {})) ({} ({} %b 0) 0 ({} ({} %a %b))))", cl("let"), a[0], a[1], cl("if"), cl("="), cl("values"), cl("floor")),
      Prim::Mod => format!("({} ((%a {}) (%b {})) ({} ({} %b 0) %a ({} %a %b)))", cl("let"), a[0], a[1], cl("if"), cl("="), cl("mod")),
      Prim::Lt => format!("({} {} {})", cl("<"), a[0], a[1]),
      Prim::Le => format!("({} {} {})", cl("<="), a[0], a[1]),
      Prim::Gt => format!("({} {} {})", cl(">"), a[0], a[1]),
      Prim::Ge => format!("({} {} {})", cl(">="), a[0], a[1]),
      Prim::Eq => {
        let t = &args[0].ty;
        if t.is_con("Nat") || t.is_con("Int") {
          format!("({} {} {})", cl("="), a[0], a[1])
        } else if t.is_con("Bool") {
          // (t and nil, or any non-nil value from a predicate: as Booleans)
          format!("({} ({} {}) ({} {}))", cl("eq"), cl("not"), a[0], cl("not"), a[1])
        } else {
          format!("(provable= {} {})", a[0], a[1])
        }
      }
      Prim::And => format!("({}{})", cl("and"), a.iter().map(|x| format!(" {x}")).collect::<String>()),
      Prim::Or => format!("({}{})", cl("or"), a.iter().map(|x| format!(" {x}")).collect::<String>()),
      Prim::Not => format!("({} {})", cl("not"), a[0]),
      Prim::Implies => format!("({} ({} {}) {})", cl("or"), cl("not"), a[0], a[1]),
      Prim::Default => format!("(provable-default {} {})", a[0], a[1]),
      // (a Bool counts 0, though false is nil, which counts as a list)
      Prim::Size if args[0].ty.is_con("Bool") => "0".into(),
      Prim::Size => format!("(provable-size {})", a[0]),
      // (a string prints without quotes, any other value as provable run shows it)
      Prim::Print if args[0].ty.is_con("String") => format!("({} ({} {} \"~a~%\" {}) (make-unit))", cl("progn"), cl("format"), cl("t"), a[0]),
      Prim::Print => format!("({} ({} {} \"~a~%\" ({} {} {})) (make-unit))", cl("progn"), cl("format"), cl("t"), cl("funcall"), show_fn(&args[0].ty, &HashMap::new()), a[0]),
    };
    out.push_str(&s);
  }

  /// One `match` clause's pattern: the tests on `scrut` and the bindings its
  /// fields get, accumulated into `tests` and `binds`.
  fn pat(&self, prog: &Program, p: &Pat, scrut: &str, tests: &mut Vec<String>, binds: &mut Vec<String>) {
    match p {
      Pat::Wild(_) => {}
      Pat::Var(v, _) => binds.push(format!("({} {scrut})", var(v))),
      Pat::Ctor(name, subs, _) => match &**name {
        "nil" | "none" => tests.push(format!("({} {scrut})", cl("null"))),
        "true" => tests.push(scrut.to_string()),
        "false" => tests.push(format!("({} {scrut})", cl("not"))),
        "cons" => {
          tests.push(format!("({} {scrut})", cl("consp")));
          self.pat(prog, &subs[0], &format!("({} {scrut})", cl("car")), tests, binds);
          self.pat(prog, &subs[1], &format!("({} {scrut})", cl("cdr")), tests, binds);
        }
        "some" => {
          tests.push(format!("(some-p {scrut})"));
          self.pat(prog, &subs[0], &format!("(some-value {scrut})"), tests, binds);
        }
        "unit" => tests.push(format!("(unit-p {scrut})")),
        _ => {
          tests.push(format!("({name}-p {scrut})"));
          let c = &prog.ctors[name];
          for (f, sub) in c.fields.iter().zip(subs.iter()) {
            self.pat(prog, sub, &format!("({name}-{} {scrut})", slot(&f.name)), tests, binds);
          }
        }
      },
    }
  }

  fn match_(&self, prog: &Program, scrut: &Expr, clauses: &[Clause], out: &mut String) {
    let (s, pre) = match &scrut.k {
      ExprK::Var(v) => (var(v), String::new()),
      _ => {
        let mut e = String::new();
        self.expr(prog, scrut, &mut e);
        let g = gensym();
        (g.clone(), format!("({} (({g} {e})) ", cl("let")))
      }
    };
    out.push_str(&pre);
    out.push_str(&format!("({}", cl("cond")));
    for c in clauses {
      let (mut tests, mut binds) = (vec![], vec![]);
      self.pat(prog, &c.pat, &s, &mut tests, &mut binds);
      let test = match tests.len() {
        0 => cl("t"),
        1 => tests.remove(0),
        _ => format!("({} {})", cl("and"), tests.join(" ")),
      };
      out.push_str(&format!(" ({test} "));
      if binds.is_empty() {
        self.expr(prog, &c.body, out);
      } else {
        out.push_str(&format!("({} ({}) ", cl("let*"), binds.join(" ")));
        self.expr(prog, &c.body, out);
        out.push(')');
      }
      out.push(')');
    }
    out.push(')');
    if !pre.is_empty() {
      out.push(')');
    }
  }
}

/// Names defined in Common Lisp, each with the Provable Lisp item it comes from.
type Names = Vec<(String, String)>;

/// The names one extraction defines in Common Lisp: functions, and types.
fn defined_names(prog: &Program, files: &[FileId]) -> (Names, Names) {
  let (mut funs, mut types) = (vec![], vec![]);
  let in_files = |f: FileId| files.contains(&f);
  for it in &prog.items {
    if !in_files(it.file) {
      continue;
    }
    match &it.kind {
      ItemKind::Type => {
        let t = &prog.types[&it.name];
        if t.builtin {
          continue;
        }
        if !t.ctors.iter().any(|c| c.eq_ignore_ascii_case(&t.name)) {
          types.push((t.name.to_string(), format!("type {}", t.name)));
        }
        funs.push((format!("provable-show-{}", t.name), format!("type {}", t.name)));
        for cn in &t.ctors {
          let why = format!("constructor {cn}");
          types.push((cn.to_string(), why.clone()));
          for f in [format!("make-{cn}"), format!("{cn}-p"), format!("copy-{cn}")] {
            funs.push((f, why.clone()));
          }
          for fl in &prog.ctors[cn].fields {
            funs.push((format!("{cn}-{}", slot(&fl.name)), why.clone()));
          }
        }
      }
      ItemKind::Iface => {
        let i = &prog.ifaces[&it.name];
        let why = format!("interface {}", i.name);
        types.push((i.name.to_string(), why.clone()));
        for f in [format!("make-{}", i.name), format!("{}-p", i.name), format!("copy-{}", i.name)] {
          funs.push((f, why.clone()));
        }
        for m in &i.methods {
          funs.push((format!("{}-{}", i.name, slot(&m.name)), why.clone()));
        }
      }
      _ => {}
    }
  }
  for n in &prog.impl_order {
    if in_files(prog.impls[n].file) {
      funs.push((n.to_string(), format!("impl {n}")));
    }
  }
  for n in &prog.def_order {
    if in_files(prog.defs[n].file) {
      funs.push((n.to_string(), format!("def {n}")));
    }
  }
  (funs, types)
}

impl Target for CommonLisp {
  fn name(&self) -> &'static str { "common-lisp" }
  fn ext(&self) -> &'static str { "lisp" }
  fn comment(&self, text: &str) -> String { format!(";; {text}") }
  fn header(&self, name: &str) -> String { format!(";;;; {name}") }
  fn load(&self, stem: &str) -> String { format!("(cl-user::provable-load \"{stem}.lisp\")") }
  fn prelude(&self) -> String { PRELUDE.to_string() }

  /// The names this extraction defines: two that Common Lisp reads as one
  /// (in one namespace), or one the prelude defines, are E040; those that are
  /// `common-lisp` symbols are shadowed.
  fn prepare(&self, prog: &Program, files: &[FileId]) -> Result<()> {
    let (funs, types) = defined_names(prog, files);
    let file = files.last().map(|&f| prog.file(f).name.clone()).unwrap_or_default();
    let mut shadow = HashSet::new();
    for (space, names) in [("function", &funs), ("type", &types)] {
      let mut seen: HashMap<String, (&str, &str)> = HashMap::new();
      for (n, why) in names {
        let k = n.to_ascii_lowercase();
        if PRELUDE_NAMES.contains(&k.as_str()) {
          return Err(Error::new(file.as_str(), "E040", format!("{why} defines {n}, which the Common Lisp prelude defines: rename it")));
        }
        if let Some((other, spelt)) = seen.insert(k.clone(), (why, n))
          && other != why
        {
          let case = if spelt != n { ", which reads names without case" } else { "" };
          return Err(Error::new(file.as_str(), "E040", format!("{other} and {why} both define the {space} {n} in Common Lisp{case}: rename one")));
        }
        if cl_symbols().contains(k.as_str()) {
          shadow.insert(k);
        }
      }
    }
    CX.with(|c| *c.borrow_mut() = (shadow, 0));
    Ok(())
  }

  fn emit_file(&self, prog: &Program, file: FileId, top: bool, standalone: bool, out: &mut String) {
    let fi = prog.file(file);
    out.push_str(&format!("{}\n{}\n", self.header(&fi.name), self.comment(&format!("extracted by provable extract common-lisp from {}", fi.name))));
    if fi.base {
      out.push_str(PRELUDE);
      out.push('\n');
    } else if standalone {
      out.push_str(LOADER);
      for d in super::closure(prog, file) {
        if prog.file(d).base || prog.file(file).imports.contains(&d) {
          out.push_str(&self.load(super::stem(&prog.file(d).name)));
          out.push('\n');
        }
      }
      out.push('\n');
    }
    out.push_str(&CX.with(|c| user_package(&c.borrow().0)));
    out.push('\n');
    self.emit_items(prog, file, out);
    if top && prog.defs.contains_key("main") {
      out.push_str("(main)\n");
    }
  }

  fn emit_type(&self, prog: &Program, t: &TypeDef, out: &mut String) {
    let head = if t.params.is_empty() { t.name.to_string() } else { format!("({} {})", t.name, t.params.iter().map(|p| &**p).collect::<Vec<_>>().join(" ")) };
    let ctors = t
      .ctors
      .iter()
      .map(|cn| {
        let c = &prog.ctors[cn];
        if c.fields.is_empty() { cn.to_string() } else { format!("({cn} {})", c.fields.iter().map(|f| format!("({} {})", f.name, show_ty(&f.ty))).collect::<Vec<_>>().join(" ")) }
      })
      .collect::<Vec<_>>()
      .join(" ");
    out.push_str(&self.comment(&format!("(deftype {head} {ctors})")));
    out.push('\n');
    for cn in &t.ctors {
      let c = &prog.ctors[cn];
      let fields: Vec<String> = c.fields.iter().map(|f| slot(&f.name)).collect();
      out.push_str(&format!("({} ({cn} (:constructor make-{cn} ({}))){})\n", cl("defstruct"), fields.join(" "), fields.iter().map(|f| format!(" {f}")).collect::<String>()));
      let size = if fields.is_empty() { "1".to_string() } else { format!("(+ 1 {})", fields.iter().map(|f| format!("(provable-size ({cn}-{f} x))")).collect::<Vec<_>>().join(" ")) };
      out.push_str(&format!("({} provable-size ((x {cn})) {size})\n", cl("defmethod")));
      let eq = if fields.is_empty() { cl("t") } else { format!("({} {})", cl("and"), fields.iter().map(|f| format!("(provable= ({cn}-{f} a) ({cn}-{f} b))")).collect::<Vec<_>>().join(" ")) };
      out.push_str(&format!("({} provable= ((a {cn}) (b {cn})) {eq})\n", cl("defmethod")));
    }
    if !t.ctors.iter().any(|c| c.eq_ignore_ascii_case(&t.name)) {
      out.push_str(&format!("({} {} () '({} {}))\n", cl("deftype"), t.name, cl("or"), t.ctors.iter().map(|c| &**c).collect::<Vec<_>>().join(" ")));
    }
    // (how provable run prints a value of the type: a show function per type parameter)
    let tvars: HashMap<String, String> = t.params.iter().map(|p| (p.to_string(), format!("show-{}", p.to_ascii_lowercase()))).collect();
    let mut params: Vec<String> = t.params.iter().map(|p| format!("show-{}", p.to_ascii_lowercase())).collect();
    params.push("x".into());
    out.push_str(&format!("({} provable-show-{} ({}) ({}", cl("defun"), t.name.to_ascii_lowercase(), params.join(" "), cl("cond")));
    for cn in &t.ctors {
      let c = &prog.ctors[cn];
      let shown = if c.fields.is_empty() {
        format!("\"{cn}\"")
      } else {
        let parts: Vec<String> = c.fields.iter().map(|f| format!("({} {} ({cn}-{} x))", cl("funcall"), show_fn(&f.ty, &tvars), slot(&f.name))).collect();
        format!("({} {} \"({cn}~{{ ~a~}})\" ({} {}))", cl("format"), cl("nil"), cl("list"), parts.join(" "))
      };
      out.push_str(&format!(" (({cn}-p x) {shown})"));
    }
    out.push_str("))\n\n");
  }

  fn emit_iface(&self, _prog: &Program, i: &Iface, out: &mut String) {
    let head = if i.tparams.is_empty() { i.name.to_string() } else { format!("({} {})", i.name, i.tparams.iter().map(|p| &**p).collect::<Vec<_>>().join(" ")) };
    let methods = i.methods.iter().map(|m| format!("({} ({}) {})", m.name, m.params.iter().map(|p| format!("({} {})", p.name, show_ty(&p.ty))).collect::<Vec<_>>().join(" "), show_ty(&m.ret))).collect::<Vec<_>>().join(" ");
    out.push_str(&self.comment(&format!("(definterface {head} {methods})")));
    out.push('\n');
    out.push_str(&format!("({} {}{})\n\n", cl("defstruct"), i.name, i.methods.iter().map(|m| format!(" {}", slot(&m.name))).collect::<String>()));
  }

  fn emit_impl(&self, _prog: &Program, im: &Impl, out: &mut String) {
    out.push_str(&self.comment(&format!("(defimpl {} ({} {}))", im.name, im.iface, im.targs.iter().map(show_ty).collect::<Vec<_>>().join(" "))));
    out.push('\n');
    let slots = im.methods.iter().map(|(m, d)| format!(" :{} #'{d}", slot(m))).collect::<String>();
    out.push_str(&format!("({} {} () (make-{}{slots}))\n\n", cl("defun"), im.name, im.iface));
  }

  fn emit_def(&self, prog: &Program, d: &Def, out: &mut String) {
    // (a constant: a function of no arguments whose value is computed once,
    // when the file loads; it uses only what comes before it)
    if d.constant {
      out.push_str(&self.comment(&format!("(defconstant {} {})", d.name, show_ty(&d.ret))));
      out.push('\n');
      out.push_str(&format!("({} {} () ({} ", cl("defun"), d.name, cl("load-time-value")));
      if let Some(b) = &d.body {
        self.expr(prog, b, out);
      }
      out.push_str(&format!(" {}))\n\n", cl("t")));
      return;
    }
    let sig = d.params.iter().map(|p| format!("({} {})", p.name, show_ty(&p.ty))).collect::<Vec<_>>().join(" ");
    out.push_str(&self.comment(&format!("(defun {} ({sig}) {}){}", d.name, show_ty(&d.ret), if d.io { " ; IO" } else { "" })));
    out.push('\n');
    let Some(body) = &d.body else {
      out.push_str(&self.comment(&format!("{} has no body", d.name)));
      out.push_str("\n\n");
      return;
    };
    let params = d.params.iter().map(|p| var(&p.name)).collect::<Vec<_>>().join(" ");
    out.push_str(&format!("({} {} ({params}) ", cl("defun"), d.name));
    self.expr(prog, body, out);
    out.push_str(")\n\n");
  }

  fn expr(&self, prog: &Program, e: &Expr, out: &mut String) {
    match &e.k {
      ExprK::Var(v) => out.push_str(&var(v)),
      ExprK::Num(n) => out.push_str(&n.to_string()),
      ExprK::Bool(b) => out.push_str(&cl(if *b { "t" } else { "nil" })),
      ExprK::Str(s) => {
        out.push('"');
        for c in s.chars() {
          match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            _ => out.push(c),
          }
        }
        out.push('"');
      }
      ExprK::Ctor { name, args } => match &**name {
        "nil" | "none" => out.push_str(&cl("nil")),
        "cons" => self.call(prog, &cl("cons"), args, out),
        "some" => self.call(prog, "make-some", args, out),
        "unit" => out.push_str("(make-unit)"),
        _ => self.call(prog, &format!("make-{name}"), args, out),
      },
      ExprK::Call { name, targs, args } => {
        out.push_str(&format!("({name}"));
        // (the template arguments and the value arguments merge back into
        // the parameter order)
        if let Some(d) = prog.defs.get(name) {
          let (mut ti, mut ai) = (0, 0);
          for p in &d.params {
            out.push(' ');
            if p.ty.is_template() {
              self.targ(prog, &targs[ti], out);
              ti += 1;
            } else {
              self.expr(prog, &args[ai], out);
              ai += 1;
            }
          }
        } else {
          for t in targs {
            out.push(' ');
            self.targ(prog, t, out);
          }
          for a in args {
            out.push(' ');
            self.expr(prog, a, out);
          }
        }
        out.push(')');
      }
      ExprK::TCall { param, args } => self.call(prog, &format!("{} {}", cl("funcall"), var(param)), args, out),
      ExprK::ICall { param, iface, method, args } => self.call(prog, &format!("{} ({iface}-{} {})", cl("funcall"), slot(method), var(param)), args, out),
      // (as the typer does: a numeric prim's type is its `nty`, else its own)
      ExprK::Prim { op, args, nty } => self.prim(prog, *op, args, nty.as_ref().unwrap_or(&e.ty), out),
      ExprK::If(c, t, f) => {
        out.push_str(&format!("({} ", cl("if")));
        self.expr(prog, c, out);
        out.push(' ');
        self.expr(prog, t, out);
        out.push(' ');
        self.expr(prog, f, out);
        out.push(')');
      }
      ExprK::Let { name, value, body } => {
        out.push_str(&format!("({} (({} ", cl("let"), var(name)));
        self.expr(prog, value, out);
        out.push_str(")) ");
        self.expr(prog, body, out);
        out.push(')');
      }
      ExprK::Match { scrut, clauses } => self.match_(prog, scrut, clauses, out),
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn names() {
    assert!(cl_symbols().contains("append") && cl_symbols().contains("t") && cl_symbols().len() == 978);
    assert_eq!(var("t"), "t%");
    assert_eq!(var("xs"), "xs");
    assert_eq!(show_fn(&crate::types::list_of(crate::types::nat()), &HashMap::new()), "(lambda (x) (provable-show-list #'provable-show-int x))");
  }
}
