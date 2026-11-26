//! `canon audit SPEC.canon`: how strong is the spec? (the JS `audit.js`)
//!
//! ```text
//! vacuous        a property whose hypotheses never held in testing, or whose
//!                interface has no impl (A001)
//! independent    a property that still passes when the code's functions are
//!                replaced by random ones (A002)
//! survivor       a small change to the code that still meets the whole spec (A003)
//! uncovered      a def reachable from main that no property mentions (A004)
//! unverified-io  every IO def (A005)
//! ```
//!
//! The code is every `.canon` file in the spec's directory that imports it and
//! has no `defproof` (a file of proofs, such as PROOF.canon, is not code).

use crate::elab::{absolute, walk, Def, Expr, ExprK, FileId, FsSource, ItemKind, Pat, Prim, Program, Prop, Targ};
use crate::eval::{value_sexp, Closure, Interp, Override, Value};
use crate::syntax::{read, Result, Sexp, Sym};
use crate::testing::{Options, Rng, Tester};
use crate::types::Ty;
use num_bigint::BigInt;
use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;

const TESTS: usize = 300;

fn sym(s: &str) -> Sexp { Sexp::sym(s) }
fn list(v: Vec<Sexp>) -> Sexp { Sexp::list(v) }

/// Load the code files that import the spec (and hold no defproof).
fn load_code(prog: &mut Program, spec: FileId) -> Result<()> {
  let spath = prog.files[spec].path.clone();
  let Some(dir) = spath.parent().map(|d| d.to_path_buf()) else { return Ok(()) };
  let Ok(rd) = std::fs::read_dir(&dir) else { return Ok(()) };
  let mut names: Vec<String> = rd.filter_map(|e| e.ok()?.file_name().into_string().ok()).filter(|n| n.ends_with(".canon")).collect();
  names.sort();
  for f in names {
    let p = absolute(&dir.join(&f));
    if prog.files.iter().any(|x| x.path == p) {
      continue;
    }
    let Ok(text) = std::fs::read_to_string(&p) else { continue };
    let Ok(forms) = read(&text, &f) else { continue };
    if forms.iter().any(|x| x.head() == Some("defproof")) {
      continue;
    }
    let imports_spec = forms.iter().filter(|x| x.head() == Some("import")).any(|x| match x.as_list().and_then(|l| l.get(1)) {
      Some(Sexp::Str(rel)) => absolute(&dir.join(&**rel)) == spath,
      _ => false,
    });
    if imports_spec {
      prog.load_file(&p, &FsSource)?;
    }
  }
  Ok(())
}

fn calls_in(e: &Expr) -> Vec<Sym> {
  let mut s: Vec<Sym> = vec![];
  walk(e, &mut |n| {
    if let ExprK::Call { name, targs, .. } = &n.k {
      if !s.contains(name) {
        s.push(name.clone());
      }
      for t in targs {
        if let Targ::Def(d) = t {
          if !s.contains(d) {
            s.push(d.clone());
          }
        }
      }
    }
  });
  s
}

/// The defs reachable from `names`, in the order found.
fn closure(prog: &Program, names: &[Sym]) -> Vec<Sym> {
  fn go(prog: &Program, n: &Sym, seen: &mut Vec<Sym>) {
    if seen.contains(n) {
      return;
    }
    seen.push(n.clone());
    if let Some(b) = prog.defs.get(n).and_then(|d| d.body.as_ref()) {
      for m in calls_in(b) {
        go(prog, &m, seen);
      }
    }
  }
  let mut seen = vec![];
  for n in names {
    go(prog, n, &mut seen);
  }
  seen
}

fn no_witness(prog: &Program, p: &Prop) -> Option<Sym> {
  p.params.iter().find_map(|q| match &q.ty {
    Ty::Iface(i, _) if prog.impls_of(i).is_empty() => Some(i.clone()),
    _ => None,
  })
}

fn pat_sexp(p: &Pat) -> Sexp {
  match p {
    Pat::Wild(_) => sym("_"),
    Pat::Var(n, _) => Sexp::Sym(n.clone()),
    Pat::Ctor(c, ps, _) if ps.is_empty() => Sexp::Sym(c.clone()),
    Pat::Ctor(c, ps, _) => list(std::iter::once(Sexp::Sym(c.clone())).chain(ps.iter().map(pat_sexp)).collect()),
  }
}

/// A def's body with small changes, each with a description (in the order
/// of the JS: the nodes in preorder, and at each node a replaced branch, a
/// flipped comparison, swapped arguments, off by one, a dropped recursive call).
struct Mutator<'a> {
  prog: &'a Program,
  metas: crate::types::Metas,
  d: &'a Def,
}

impl Mutator<'_> {
  fn simple_value(&self, t: &Ty) -> Option<(Sexp, Expr)> {
    let Ty::Con(n, _) = t else { return None };
    let mk = |k| Expr { k, ty: t.clone() };
    match &**n {
      "Nat" | "Int" => return Some((Sexp::num(0), mk(ExprK::Num(BigInt::from(0))))),
      "Bool" => return Some((sym("false"), mk(ExprK::Bool(false)))),
      _ => {}
    }
    let td = self.prog.types.get(n)?;
    let c = td.ctors.iter().find(|c| self.prog.ctors[*c].fields.is_empty())?;
    Some((Sexp::Sym(c.clone()), mk(ExprK::Ctor { name: c.clone(), args: vec![] })))
  }

  /// The mutants of `e`, a branch body labelled `branch` when it is one.
  fn muts(&mut self, e: &Expr, branch: Option<&Sexp>, out: &mut Vec<(Sexp, Expr)>) {
    let t = self.metas.zonk(&e.ty, false);
    if let Some(label) = branch {
      if let Some((s, core)) = self.simple_value(&t) {
        let cur = match &e.k {
          ExprK::Ctor { name, args } if args.is_empty() => Some(Sexp::Sym(name.clone())),
          ExprK::Num(n) => Some(Sexp::Num(n.clone())),
          ExprK::Bool(b) => Some(sym(if *b { "true" } else { "false" })),
          _ => None,
        };
        if cur.as_ref() != Some(&s) {
          out.push((list(vec![sym("replace-branch"), label.clone(), s]), core));
        }
      }
    }
    let with = |k: ExprK| Expr { k, ty: e.ty.clone() };
    match &e.k {
      ExprK::Prim { op, args, nty } => {
        let flip = match op {
          Prim::Lt => Some(Prim::Le),
          Prim::Le => Some(Prim::Lt),
          Prim::Gt => Some(Prim::Ge),
          Prim::Ge => Some(Prim::Gt),
          _ => None,
        };
        if let Some(f) = flip {
          out.push((list(vec![sym("flip"), sym(op.name()), sym(f.name())]), with(ExprK::Prim { op: f, args: args.clone(), nty: nty.clone() })));
        }
      }
      ExprK::TCall { param, args } if args.len() == 2 => {
        out.push((list(vec![sym("swap-arguments"), Sexp::Sym(param.clone())]), with(ExprK::TCall { param: param.clone(), args: vec![args[1].clone(), args[0].clone()] })));
      }
      ExprK::ICall { param, iface, method, args } if args.len() == 2 => {
        out.push((list(vec![sym("swap-arguments"), sym(&format!("{param}.{method}"))]), with(ExprK::ICall { param: param.clone(), iface: iface.clone(), method: method.clone(), args: vec![args[1].clone(), args[0].clone()] })));
      }
      ExprK::Num(n) => {
        let m: BigInt = n + 1u32;
        out.push((list(vec![sym("off-by-one"), Sexp::Num(n.clone()), Sexp::Num(m.clone())]), with(ExprK::Num(m))));
      }
      ExprK::Call { name, args, .. } if *name == self.d.name => {
        for a in args {
          let at = self.metas.zonk(&a.ty, false);
          if at == t {
            out.push((list(vec![sym("drop-call"), Sexp::Sym(name.clone())]), a.clone()));
            break;
          }
        }
      }
      _ => {}
    }
    // the children's mutants, each in a copy of this node
    match &e.k {
      ExprK::Ctor { name, args } => self.args_muts(args, out, |a| with(ExprK::Ctor { name: name.clone(), args: a })),
      ExprK::Prim { op, args, nty } => self.args_muts(args, out, |a| with(ExprK::Prim { op: *op, args: a, nty: nty.clone() })),
      ExprK::TCall { param, args } => self.args_muts(args, out, |a| with(ExprK::TCall { param: param.clone(), args: a })),
      ExprK::ICall { param, iface, method, args } => self.args_muts(args, out, |a| with(ExprK::ICall { param: param.clone(), iface: iface.clone(), method: method.clone(), args: a })),
      ExprK::Call { name, targs, args } => self.args_muts(args, out, |a| with(ExprK::Call { name: name.clone(), targs: targs.clone(), args: a })),
      ExprK::If(c, a, b) => {
        let mut v = vec![];
        self.muts(c, None, &mut v);
        out.extend(v.into_iter().map(|(s, x)| (s, with(ExprK::If(Box::new(x), a.clone(), b.clone())))));
        let mut v = vec![];
        self.muts(a, Some(&sym("then")), &mut v);
        out.extend(v.into_iter().map(|(s, x)| (s, with(ExprK::If(c.clone(), Box::new(x), b.clone())))));
        let mut v = vec![];
        self.muts(b, Some(&sym("else")), &mut v);
        out.extend(v.into_iter().map(|(s, x)| (s, with(ExprK::If(c.clone(), a.clone(), Box::new(x))))));
      }
      ExprK::Let { name, value, body } => {
        let mut v = vec![];
        self.muts(value, None, &mut v);
        out.extend(v.into_iter().map(|(s, x)| (s, with(ExprK::Let { name: name.clone(), value: Box::new(x), body: body.clone() }))));
        let mut v = vec![];
        self.muts(body, None, &mut v);
        out.extend(v.into_iter().map(|(s, x)| (s, with(ExprK::Let { name: name.clone(), value: value.clone(), body: Box::new(x) }))));
      }
      ExprK::Match { scrut, clauses } => {
        for (k, cl) in clauses.iter().enumerate() {
          let mut v = vec![];
          self.muts(&cl.body, Some(&pat_sexp(&cl.pat)), &mut v);
          for (s, x) in v {
            let mut cls = clauses.clone();
            cls[k].body = x;
            out.push((s, with(ExprK::Match { scrut: scrut.clone(), clauses: cls })));
          }
        }
      }
      _ => {}
    }
  }

  fn args_muts(&mut self, args: &[Expr], out: &mut Vec<(Sexp, Expr)>, mk: impl Fn(Vec<Expr>) -> Expr) {
    for (k, a) in args.iter().enumerate() {
      let mut v = vec![];
      self.muts(a, None, &mut v);
      for (s, x) in v {
        let mut aa = args.to_vec();
        aa[k] = x;
        out.push((s, mk(aa)));
      }
    }
  }
}

/// A def with the same signature whose body is a random table.
fn random_def<'p>(prog: &'p Program, d: &Def, seed: u32) -> Override<'p> {
  let ret = d.ret.clone();
  let table: RefCell<(Rng, Vec<(Vec<Value>, Value)>)> = RefCell::new((Rng::new(seed.wrapping_mul(7919)), vec![]));
  Override::Native(Rc::new(move |args: &[Value]| {
    if let Some((_, v)) = table.borrow().1.iter().find(|(a, _)| a.as_slice() == args) {
      return v.clone();
    }
    let mut t = table.borrow_mut();
    let v = Tester::new(prog).generate(&ret, 3, &mut t.0).unwrap_or(Value::Bool(false));
    t.1.push((args.to_vec(), v.clone()));
    v
  }))
}

/// The inputs of d that some property is about: a property calling d on its
/// own parameters, `(member x t)`, is about the inputs where its hypothesis
/// holds. A difference elsewhere is behaviour the spec leaves open. `None`:
/// every input.
struct View<'p> {
  hyp: &'p Expr,
  args: Vec<Sym>,
}

fn domain<'p>(props: &[&'p Prop], d: &Def) -> Option<Vec<View<'p>>> {
  let nv = d.value_params().count();
  let mut views: Vec<Option<View<'p>>> = vec![];
  for p in props {
    let hyp = match &p.body.k {
      ExprK::Prim { op: Prim::Implies, args, .. } => Some(&args[0]),
      _ => None,
    };
    let pvals: HashSet<&str> = p.params.iter().map(|q| &*q.name).collect();
    walk(&p.body, &mut |n| {
      let ExprK::Call { name, args, .. } = &n.k else { return };
      if *name != d.name {
        return;
      }
      let args = &args[args.len().saturating_sub(nv)..];
      let names: Option<Vec<Sym>> = args.iter().map(|a| match &a.k {
        ExprK::Var(v) if pvals.contains(&**v) => Some(v.clone()),
        _ => None,
      }).collect();
      let (Some(names), Some(hyp)) = (names, hyp) else {
        views.push(None);
        return;
      };
      let mut free = HashSet::new();
      walk(hyp, &mut |h| {
        if let ExprK::Var(v) = &h.k {
          free.insert(v.clone());
        }
      });
      if free.iter().any(|v| pvals.contains(&**v) && !names.contains(v)) {
        views.push(None);
        return;
      }
      views.push(Some(View { hyp, args: names }));
    });
  }
  if views.is_empty() || views.iter().any(Option::is_none) {
    return None;
  }
  Some(views.into_iter().flatten().collect())
}

/// An input on which the mutant and the original differ: `(name value) ..
/// :original a :mutant b`.
fn find_difference<'p>(prog: &'p Program, tester: &Tester<'p>, d: &'p Def, body: &'p Expr, dom: Option<&[View<'p>]>) -> Option<Sexp> {
  let vals: Vec<_> = d.value_params().collect();
  let mut tenv = vec![];
  let mut tm = std::collections::HashMap::new();
  for p in d.params.iter().filter(|p| p.ty.is_template()) {
    let Ty::Iface(i, targs) = &p.ty else { return None };
    let imp = *prog.impls_of(i).first()?;
    tenv.push((p.name.clone(), Closure::Impl(imp.name.clone())));
    for (j, a) in targs.iter().enumerate() {
      if let Ty::Tv(v) = a {
        tm.insert(v.clone(), imp.targs[j].clone());
      }
    }
  }
  let tenv = Rc::new(tenv);
  let mut r = Rng::new(7);
  let mut interp = Interp::quiet(prog);
  let orig = d.body.as_ref()?;
  // smallest inputs first, so the difference shown is small
  for i in 0..400 {
    let n = (i / 40).min(6);
    let mut vs = vec![];
    for p in &vals {
      vs.push(tester.generate(&crate::types::subst(&p.ty, &tm), n, &mut r).ok()?);
    }
    let env = Rc::new(vals.iter().map(|p| p.name.clone()).zip(vs.iter().cloned()).collect::<Vec<_>>());
    interp.fuel = 100_000;
    let Ok(a) = interp.ev(orig, &env, &tenv) else { continue };
    interp.fuel = 100_000;
    let Ok(b) = interp.ev(body, &env, &tenv) else { continue };
    if a == b {
      continue;
    }
    let inside = match dom {
      None => true,
      Some(views) => views.iter().any(|v| {
        let e2 = Rc::new(v.args.iter().cloned().zip(vs.iter().cloned()).collect::<Vec<_>>());
        interp.fuel = 100_000;
        interp.ev(v.hyp, &e2, &tenv).map(|x| x.as_bool()).unwrap_or(true)
      }),
    };
    if inside {
      let mut out: Vec<Sexp> = vals.iter().zip(&vs).map(|(p, v)| list(vec![Sexp::Sym(p.name.clone()), value_sexp(v)])).collect();
      out.extend([sym(":original"), value_sexp(&a), sym(":mutant"), value_sexp(&b)]);
      return Some(list(out));
    }
  }
  None
}

pub fn audit(prog: &mut Program, spec: FileId) -> Result<Sexp> {
  load_code(prog, spec)?;
  let spec_name = prog.files[spec].name.clone();
  let mut metas = prog.metas.clone();
  let prog: &Program = prog;
  let base = |f: FileId| prog.files[f].base;
  let props: Vec<&Prop> = prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop)).map(|it| &prog.props[&it.name]).filter(|p| p.file == spec).collect();
  let code_defs: Vec<&Def> = prog.def_order.iter().filter_map(|n| prog.defs.get(n)).filter(|d| d.body.is_some() && d.file != spec && !base(d.file) && d.impl_of.is_none()).collect();
  // the mutants of each code def (made first: testing borrows them)
  let mut mutants: Vec<Vec<(Sexp, Expr)>> = vec![];
  for d in &code_defs {
    let mut m = Mutator { prog, metas: std::mem::take(&mut metas), d };
    let mut out = vec![];
    if !d.io {
      m.muts(d.body.as_ref().unwrap(), None, &mut out);
    }
    metas = m.metas;
    mutants.push(out);
  }
  // (`not hyp` of each property with a hypothesis)
  let negs: Vec<Option<Expr>> = props
    .iter()
    .map(|p| match &p.body.k {
      ExprK::Prim { op: Prim::Implies, args, .. } => Some(Expr { k: ExprK::Prim { op: Prim::Not, args: vec![args[0].clone()], nty: None }, ty: args[0].ty.clone() }),
      _ => None,
    })
    .collect();
  let tester = Tester::new(prog);
  let mut out = vec![sym("audit"), sym(&spec_name)];

  // vacuity
  for (p, neg) in props.iter().zip(&negs) {
    let nw = no_witness(prog, p);
    if let Some(i) = &nw {
      out.push(list(vec![sym("vacuous"), Sexp::Sym(p.name.clone()), sym(":code"), sym("A001"), sym(":no-witness"), Sexp::Sym(i.clone())]));
    }
    if let (Some(neg), None) = (neg, &nw) {
      let r = tester.test(&p.params, neg, Options { tests: 1000, ..Options::default() })?;
      if r.ok && r.tested > 0 {
        out.push(list(vec![sym("vacuous"), Sexp::Sym(p.name.clone()), sym(":code"), sym("A001"), sym(":hyps-true"), Sexp::num(0), sym(":tested"), Sexp::num(r.tested)]));
      }
    }
  }

  // independence: the code's functions replaced by random ones
  let declared: Vec<Sym> = code_defs.iter().filter(|d| d.declared_file == Some(spec)).map(|d| d.name.clone()).collect();
  for p in &props {
    let mentioned: Vec<Sym> = calls_in(&p.body).into_iter().filter(|n| declared.contains(n)).collect();
    if mentioned.is_empty() {
      continue;
    }
    let mut all_pass = true;
    for seed in 1..=5u32 {
      let overrides = mentioned.iter().map(|n| (n.clone(), random_def(prog, &prog.defs[n], seed))).collect();
      let r = tester.test(&p.params, &p.body, Options { tests: 200, seed, overrides, ..Options::default() })?;
      if !r.ok {
        all_pass = false;
        break;
      }
    }
    if all_pass {
      out.push(list(vec![sym("independent"), Sexp::Sym(p.name.clone()), sym(":code"), sym("A002")]));
    }
  }

  // mutation
  let testable: Vec<&&Prop> = props.iter().filter(|p| no_witness(prog, p).is_none()).collect();
  let passes_all = |ov: Vec<(Sym, Override<'_>)>| -> Result<bool> {
    for p in &testable {
      if !tester.test(&p.params, &p.body, Options { tests: TESTS, overrides: ov.clone(), ..Options::default() })?.ok {
        return Ok(false);
      }
    }
    Ok(true)
  };
  if !props.is_empty() && passes_all(vec![])? {
    for (d, ms) in code_defs.iter().zip(&mutants) {
      let dom = domain(&props, d);
      for (desc, body) in ms {
        if !passes_all(vec![(d.name.clone(), Override::Body(body))])? {
          continue;
        }
        // (an equivalent mutant, or one differing only where the spec is silent)
        let Some(differs) = find_difference(prog, &tester, d, body, dom.as_deref()) else { continue };
        out.push(list(vec![
          sym("survivor"),
          Sexp::Sym(d.name.clone()),
          sym(":code"),
          sym("A003"),
          sym(":mutant"),
          desc.clone(),
          sym(":differs-on"),
          differs,
          sym(":passes"),
          list(props.iter().map(|p| Sexp::Sym(p.name.clone())).collect()),
        ]));
        break; // one survivor per def is enough to report
      }
    }
  }

  // coverage: defs reachable from main that no property mentions, directly or through a def
  if prog.defs.contains_key("main") {
    let reach = closure(prog, &["main".into()]);
    let all: Vec<Sym> = prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop)).flat_map(|it| calls_in(&prog.props[&it.name].body)).collect();
    let covered = closure(prog, &all);
    for n in reach {
      let Some(d) = prog.defs.get(&n) else { continue };
      if d.io || covered.contains(&n) || base(d.file) {
        continue;
      }
      out.push(list(vec![sym("uncovered"), Sexp::Sym(n), sym(":code"), sym("A004")]));
    }
  }

  // IO
  for n in &prog.def_order {
    let d = &prog.defs[n];
    if d.io && !base(d.file) {
      out.push(list(vec![sym("unverified-io"), Sexp::Sym(n.clone()), sym(":code"), sym("A005")]));
    }
  }
  Ok(list(out))
}
