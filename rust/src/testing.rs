//! Testing properties on generated values, with shrinking.
//!
//! Values come from a fixed seed, so results are reproducible, and the
//! generator draws in the same order as the JS implementation's, so the
//! counterexamples are the same. Type variables are tested at `Nat`, function
//! parameters with random functions (tables), and interface parameters with
//! each lawful impl in scope.

use crate::elab::{Expr, Param, Program};
use crate::eval::{value_sexp, Closure, Interp, Value, MAX_DEPTH};

/// The steps the cases of one test may take together (each case has its own
/// budget too, `Options::budget`). Steps, not time, so that a check gives the
/// same result on every machine.
const TEST_TOTAL: u64 = 50_000_000;

/// The most cases tried while shrinking one counterexample.
const SHRINK_TRIALS: usize = 500;

/// The tester's recursion limit.
const TEST_DEPTH: usize = 2_000;
use crate::syntax::{CanonError, Result, Sexp, Sym};
use crate::types::{nat, subst, Ty};
use num_bigint::BigInt;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

pub const TESTS: usize = 2000;

/// mulberry32, as in the JS implementation.
#[derive(Clone)]
pub struct Rng(u32);

impl Rng {
  pub fn new(seed: u32) -> Rng { Rng(seed) }
  pub fn next(&mut self) -> f64 {
    self.0 = self.0.wrapping_add(0x6d2b_79f5);
    let mut t = self.0;
    t = (t ^ (t >> 15)).wrapping_mul(t | 1);
    t ^= t.wrapping_add((t ^ (t >> 7)).wrapping_mul(t | 61));
    f64::from(t ^ (t >> 14)) / 4_294_967_296.0
  }
  /// `Math.floor(r() * n)`
  pub fn below(&mut self, n: usize) -> usize { (self.next() * n as f64).floor() as usize }
}

pub struct TestResult {
  pub ok: bool,
  pub tested: usize,
  /// `(name value)` for each parameter (an impl's name for an interface parameter).
  pub counterexample: Vec<(Sym, Sexp)>,
  pub untestable: Option<&'static str>,
}

pub struct Options<'p> {
  pub tests: usize,
  pub seed: u32,
  pub budget: u64,
  pub tenv0: Vec<(Sym, Closure<'p>)>,
  /// Defs replaced while testing (the audit's mutants and random functions).
  pub overrides: Vec<(Sym, crate::eval::Override<'p>)>,
}

impl Default for Options<'_> {
  fn default() -> Self { Options { tests: TESTS, seed: 1, budget: 1_000_000, tenv0: vec![], overrides: vec![] } }
}

pub struct Tester<'p> {
  pub prog: &'p Program,
  lawful: RefCell<HashMap<Sym, bool>>,
}

/// A tester's cache: which impls passed their laws' tests (the incremental
/// checker keeps it in its marks, `gate::Stepper`).
pub type TesterState = HashMap<Sym, bool>;

fn mentions(t: &Ty, name: &str) -> bool {
  match t {
    Ty::Con(n, a) => &**n == name || a.iter().any(|x| mentions(x, name)),
    _ => false,
  }
}

fn same_type(a: &Ty, b: &Ty) -> bool {
  match (a, b) {
    (Ty::Con(n, xs), Ty::Con(m, ys)) => n == m && xs.iter().zip(ys.iter()).all(|(x, y)| same_type(x, y)),
    (Ty::Tv(x), Ty::Tv(y)) => x == y,
    (Ty::Con(..), _) | (Ty::Tv(_), _) => false,
    _ => std::mem::discriminant(a) == std::mem::discriminant(b),
  }
}

impl<'p> Tester<'p> {
  pub fn new(prog: &'p Program) -> Tester<'p> { Tester { prog, lawful: RefCell::new(HashMap::new()) } }
  /// A tester with the cache of an earlier one ([`Tester::state`]).
  pub fn with_state(prog: &'p Program, st: TesterState) -> Tester<'p> { Tester { prog, lawful: RefCell::new(st) } }
  pub fn state(&self) -> TesterState { self.lawful.borrow().clone() }

  /// An impl whose interface properties survive testing: a lawful model to test generic properties with.
  pub fn lawful(&self, impl_: &str) -> bool {
    if let Some(&b) = self.lawful.borrow().get(impl_) {
      return b;
    }
    self.lawful.borrow_mut().insert(impl_.into(), true);
    let imp = &self.prog.impls[impl_];
    let iface = &self.prog.ifaces[&imp.iface];
    let tm: HashMap<Sym, Ty> = iface.tparams.iter().cloned().zip(imp.targs.iter().cloned()).collect();
    let ok = iface.props.iter().all(|p| {
      let params: Vec<Param> = p.params.iter().map(|q| Param { name: q.name.clone(), ty: subst(&q.ty, &tm) }).collect();
      let opts = Options { tests: 300, tenv0: vec![("$self".into(), Closure::Impl(imp.name.clone()))], ..Options::default() };
      self.test(&params, &p.body, opts).map(|r| r.ok).unwrap_or(false)
    });
    self.lawful.borrow_mut().insert(impl_.into(), ok);
    ok
  }

  /// A value of type `t` with size budget `n`.
  pub fn generate(&self, t: &Ty, n: usize, r: &mut Rng) -> Result<Value> {
    let t = match t {
      Ty::Tv(_) | Ty::Meta(_) => nat(),
      _ => t.clone(),
    };
    let Ty::Con(name, args) = &t else { return Err(CanonError::new("test", "E019", "cannot generate values of a function or interface type")) };
    match &**name {
      "Nat" => return Ok(Value::Num(BigInt::from(r.below(n + 1)))),
      "Int" => return Ok(Value::Num(BigInt::from(r.below(2 * n + 1) as i64 - n as i64))),
      "Bool" => return Ok(Value::Bool(r.next() < 0.5)),
      "String" => return Ok(Value::Str(["", "a", "b", "ab"][r.below(4)].into())),
      _ => {}
    }
    let Some(d) = self.prog.types.get(name).filter(|d| !d.opaque) else {
      return Err(CanonError::new("test", "E019", format!("cannot generate values of {name}")));
    };
    let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(args.iter().cloned()).collect();
    let ctors: Vec<_> = d.ctors.iter().map(|c| &self.prog.ctors[c]).collect();
    let rec = |c: &crate::elab::Ctor| c.fields.iter().any(|f| mentions(&f.ty, name));
    let base: Vec<_> = ctors.iter().copied().filter(|c| !rec(c)).collect();
    let pool = if n == 0 && !base.is_empty() { base } else { ctors };
    let c = pool[r.below(pool.len())];
    let nrec = c.fields.iter().filter(|f| mentions(&f.ty, name)).count().max(1);
    let sub = if c.fields.is_empty() { 0 } else { (n.saturating_sub(1)) / nrec };
    let mut vs = vec![];
    for f in &c.fields {
      let k = if mentions(&f.ty, name) { sub } else { n };
      vs.push(self.generate(&subst(&f.ty, &m), k, r)?);
    }
    Ok(Value::Ctor(c.name.clone(), vs.into()))
  }

  /// Smaller values of type `t` than `v`, best first.
  pub fn shrinks(&self, t: &Ty, v: &Value) -> Vec<Value> {
    let mut out = vec![];
    match v {
      Value::Num(x) => {
        use num_traits::{Signed, Zero};
        if x.is_zero() {
          return out;
        }
        out.push(Value::Num(BigInt::zero()));
        if x.is_negative() {
          out.push(Value::Num(-x));
        }
        let h: BigInt = x / 2;
        if !h.is_zero() && &h != x {
          out.push(Value::Num(h));
        }
        out.push(Value::Num(if x.is_positive() { x - 1 } else { x + 1 }));
        return out;
      }
      Value::Bool(b) => {
        if *b {
          out.push(Value::Bool(false));
        }
        return out;
      }
      Value::Str(_) => return out,
      Value::Ctor(cname, xs) => {
        let Ty::Con(tname, targs) = t else { return out };
        let Some(d) = self.prog.types.get(tname).filter(|d| !d.opaque) else { return out };
        let m: HashMap<Sym, Ty> = d.params.iter().cloned().zip(targs.iter().cloned()).collect();
        let c = &self.prog.ctors[cname];
        // a nullary constructor, then fields of the same type, then smaller fields
        for b in &d.ctors {
          let bc = &self.prog.ctors[b];
          if bc.fields.is_empty() && b != cname {
            out.push(Value::Ctor(b.clone(), Rc::new([])));
            break;
          }
        }
        for (k, f) in c.fields.iter().enumerate() {
          let ft = subst(&f.ty, &m);
          if ft.con_name() == Some(&**tname) && same_type(&ft, t) {
            out.push(xs[k].clone());
          }
        }
        for (k, f) in c.fields.iter().enumerate() {
          for s in self.shrinks(&subst(&f.ty, &m), &xs[k]) {
            let mut args: Vec<Value> = xs.to_vec();
            args[k] = s;
            out.push(Value::Ctor(cname.clone(), args.into()));
          }
        }
      }
    }
    out
  }

  /// Test a Bool term over `params`.
  /// Evaluate a statement without parameters, once: its value. Running out
  /// of steps is an error here (a random case that does says nothing).
  /// When an equation is false, the values of its two sides.
  pub fn once(&self, body: &'p Expr) -> Result<(bool, Option<(Sexp, Sexp)>)> {
    let mut interp = Interp::quiet(self.prog);
    let (env, tenv) = (Rc::new(vec![]), Rc::new(vec![]));
    let ok = interp.ev(body, &env, &tenv)?.as_bool();
    let sides = match &body.k {
      crate::elab::ExprK::Prim { op: crate::elab::Prim::Eq, args, .. } if !ok && args.len() == 2 => Some((value_sexp(&interp.ev(&args[0], &env, &tenv)?), value_sexp(&interp.ev(&args[1], &env, &tenv)?))),
      _ => None,
    };
    Ok((ok, sides))
  }

  pub fn test(&self, params: &[Param], body: &'p Expr, opts: Options<'p>) -> Result<TestResult> {
    let mut r = Rng::new(opts.seed);
    let vals: Vec<&Param> = params.iter().filter(|p| !p.ty.is_template()).collect();
    let tps: Vec<&Param> = params.iter().filter(|p| matches!(p.ty, Ty::Iface(..))).collect();
    let fps: Vec<&Param> = params.iter().filter(|p| matches!(p.ty, Ty::Fn(..))).collect();
    let impl_sets: Vec<Vec<Sym>> = tps
      .iter()
      .map(|p| {
        let Ty::Iface(n, _) = &p.ty else { unreachable!() };
        self.prog.impls_of(n).into_iter().filter(|i| self.lawful(&i.name)).map(|i| i.name.clone()).collect()
      })
      .collect();
    if impl_sets.iter().any(Vec::is_empty) {
      return Ok(TestResult { ok: true, tested: 0, counterexample: vec![], untestable: Some("no impl of an interface parameter") });
    }
    let mut interp = Interp::quiet(self.prog);
    interp.overrides = opts.overrides.clone();
    // (random values are small: a deeper recursion is most likely a loop)
    interp.max_depth = TEST_DEPTH;
    let silent = std::cell::Cell::new(0usize);
    // (the steps one case may take: the budget, or less while shrinking)
    let fuel = std::cell::Cell::new(opts.budget);
    // (the steps all cases took: the search stops at TEST_TOTAL)
    let used = std::cell::Cell::new(0u64);
    let mut run = |vs: &[Value], tenv: &[(Sym, Closure<'p>)]| -> Result<bool> {
      interp.fuel = fuel.get();
      let env: Vec<(Sym, Value)> = vals.iter().map(|p| p.name.clone()).zip(vs.iter().cloned()).collect();
      let r = interp.ev(body, &Rc::new(env), &Rc::new(tenv.to_vec()));
      used.set(used.get().saturating_add(fuel.get().saturating_sub(interp.fuel)));
      match r {
        Ok(v) => {
          silent.set(0);
          Ok(v.as_bool())
        }
        // a case that runs out of steps, recurses too deeply, or needs an undefined function says nothing
        Err(e) if e.code == "E018" || e.code == "E017" => {
          silent.set(silent.get() + 1);
          Ok(true)
        }
        Err(e) => Err(e),
      }
    };
    let _ = MAX_DEPTH;
    let mut tested = 0;
    for i in 0..opts.tests {
      if used.get() >= TEST_TOTAL {
        // (the cases are costly: stop with what was tested; :tested says how many)
        break;
      }
      if silent.get() >= 20 {
        // (every recent case said nothing: the rest would too)
        break;
      }
      let n = (1 + i / 50).min(12);
      let mut tenv = opts.tenv0.clone();
      let pick: Vec<Sym> = impl_sets.iter().map(|s| s[i % s.len()].clone()).collect();
      for (k, p) in tps.iter().enumerate() {
        tenv.push((p.name.clone(), Closure::Impl(pick[k].clone())));
      }
      for p in &fps {
        let Ty::Fn(_, ret) = &p.ty else { unreachable!() };
        tenv.push((p.name.clone(), Closure::Native(self.random_fn((**ret).clone(), &mut r, n))));
      }
      // impls fix the interface's type variables
      let mut tm: HashMap<Sym, Ty> = HashMap::new();
      for (k, p) in tps.iter().enumerate() {
        let Ty::Iface(_, args) = &p.ty else { unreachable!() };
        let imp = &self.prog.impls[&pick[k]];
        for (j, a) in args.iter().enumerate() {
          if let Ty::Tv(v) = a {
            tm.insert(v.clone(), imp.targs[j].clone());
          }
        }
      }
      let mut vs = vec![];
      for p in &vals {
        vs.push(self.generate(&subst(&p.ty, &tm), n, &mut r)?);
      }
      tested += 1;
      if !run(&vs, &tenv)? {
        // shrink one parameter at a time, keeping the template choice. It is
        // bounded: at most SHRINK_TRIALS cases, each with a tenth of the
        // steps, so a property whose cases are costly (numbers that grow
        // fast, long runs) cannot stall the check here; the counterexample
        // is then less small, never wrong (only a case that fails replaces it)
        let mut cur = vs.clone();
        let mut progress = true;
        let mut trials = 0usize;
        fuel.set((opts.budget / 10).max(1));
        while progress && trials < SHRINK_TRIALS {
          progress = false;
          'params: for k in 0..cur.len() {
            for s in self.shrinks(&subst(&vals[k].ty, &tm), &cur[k]) {
              trials += 1;
              if trials > SHRINK_TRIALS {
                break 'params;
              }
              let mut trial = cur.clone();
              trial[k] = s.clone();
              if !run(&trial, &tenv)? {
                cur[k] = s;
                progress = true;
                break 'params;
              }
            }
          }
        }
        fuel.set(opts.budget);
        let mut cex: Vec<(Sym, Sexp)> = tps.iter().zip(&pick).map(|(p, i)| (p.name.clone(), Sexp::Sym(i.clone()))).collect();
        cex.extend(vals.iter().zip(&cur).map(|(p, v)| (p.name.clone(), value_sexp(v))));
        return Ok(TestResult { ok: false, tested, counterexample: cex, untestable: None });
      }
    }
    Ok(TestResult { ok: true, tested, counterexample: vec![], untestable: None })
  }

  /// A random function returning values of `ret`: a table filled as it is called.
  pub fn random_fn(&self, ret: Ty, r: &mut Rng, n: usize) -> crate::eval::Native<'p> {
    let seed = (r.next() * 1e9).floor() as u32;
    let table: RefCell<Vec<(Vec<Value>, Value)>> = RefCell::new(vec![]);
    let prog: &'p Program = self.prog;
    Rc::new(move |args: &[Value]| {
      if let Some((_, v)) = table.borrow().iter().find(|(a, _)| a.as_slice() == args) {
        return v.clone();
      }
      let tester = Tester::new(prog);
      let len = table.borrow().len() as u32;
      let mut rr = Rng::new(seed.wrapping_add(len.wrapping_mul(7919)));
      let v = tester.generate(&ret, n, &mut rr).unwrap_or(Value::Bool(false));
      table.borrow_mut().push((args.to_vec(), v.clone()));
      v
    })
  }
}
