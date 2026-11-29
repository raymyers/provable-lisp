//! `canon check`: test every item, check every proof, print the gate.

use crate::elab::{ItemKind, Param, Program};
use crate::eval::Closure;
use crate::logic::Logic;
use crate::proof::{Session, Status};
use crate::syntax::{CanonError, Sexp, Sym};
use crate::testing::{Options, Tester};
use crate::types::subst;
use std::collections::HashMap;

#[derive(Default)]
pub struct GateResult {
  pub proven: bool,
  /// With `GateOptions::session`: the proof (`.mmb`) and its statements
  /// (`.mm0`), for a verifier the caller runs (the browser's mm0-c).
  pub session: Option<(Vec<u8>, String)>,
}

fn line(status: &str, name: &Sym, rest: Vec<Sexp>) -> Sexp {
  let mut v = vec![Sexp::sym(status), Sexp::Sym(name.clone())];
  v.extend(rest);
  Sexp::list(v)
}

fn code(c: &str) -> Vec<Sexp> { vec![Sexp::sym(":code"), Sexp::sym(c)] }

fn counterexample(cex: &[(Sym, Sexp)]) -> Vec<Sexp> {
  vec![Sexp::sym(":counterexample"), Sexp::list(cex.iter().map(|(n, v)| Sexp::list(vec![Sexp::Sym(n.clone()), v.clone()])).collect())]
}

/// The property an impl must satisfy: the interface property at the impl's type arguments.
pub fn impl_obligation(prog: &Program, impl_: &str, prop: &str) -> (Vec<Param>, Sym) {
  let imp = &prog.impls[impl_];
  let iface = &prog.ifaces[&imp.iface];
  let p = iface.props.iter().find(|q| &*q.name == prop).expect("interface property");
  let tm: HashMap<Sym, _> = iface.tparams.iter().cloned().zip(imp.targs.iter().cloned()).collect();
  (p.params.iter().map(|q| Param { name: q.name.clone(), ty: subst(&q.ty, &tm) }).collect(), p.name.clone())
}

/// `--verdict` (mm0-c checks every theorem) and `-o CERT` (write the proof).
#[derive(Default)]
pub struct GateOptions {
  pub verdict: bool,
  pub cert: Option<String>,
  /// Check only these items (and what they cite, proven on demand; for a
  /// `defthm`, the properties before it, for their rules): a quick run while
  /// working on a proof. It ends ITEMS-PROVEN or ITEMS-OPEN.
  pub only: Option<Vec<String>>,
  /// Return the proof in `GateResult::session` (the browser build, which
  /// runs mm0-c itself).
  pub session: bool,
}

pub fn gate(prog: &Program, file: usize, print: &mut dyn FnMut(&Sexp)) -> GateResult { gate_with(prog, file, &GateOptions::default(), print) }

pub fn gate_with(prog: &Program, file: usize, opts: &GateOptions, print: &mut dyn FnMut(&Sexp)) -> GateResult {
  let files = prog.closure(file);
  let tester = Tester::new(prog);
  let mut lines = vec![];
  let mut lg = match Logic::new(prog) {
    Ok(l) => l,
    Err(e) => panic!("the base theory: {}", e.0),
  };
  let mut sess = Session::new(&mut lg);
  let wanted = |n: &Sym| opts.only.as_ref().is_none_or(|o| o.iter().any(|x| x.as_str() == &**n));
  if let Some(o) = &opts.only {
    for n in o {
      if !prog.items.iter().any(|it| files.contains(&it.file) && &*it.name == n.as_str()) {
        let e = CanonError::new(n.as_str(), "E002", format!("--only {n}: no property, measure obligation or impl obligation of that name"));
        print(&e.to_sexp());
      }
    }
  }
  // (--only and a defthm: every property before the last such item is
  // tested and proved first, silently, as in the full check, so that the
  // rules of the theorems before it are there; their results are not printed)
  let mine: Vec<&crate::elab::Item> = prog.items.iter().filter(|it| files.contains(&it.file)).collect();
  let before = opts.only.as_ref().and_then(|_| mine.iter().rposition(|it| wanted(&it.name) && prog.thms.contains_key(&it.name))).unwrap_or(0);
  for it in mine[..before].iter().filter(|it| !wanted(&it.name)) {
    match &it.kind {
      ItemKind::Prop => {
        let p = &prog.props[&it.name];
        if matches!(tester.test(&p.params, &p.body, Options::default()), Ok(t) if t.ok) {
          let _ = sess.prove_prop(&it.name);
        }
      }
      // (a def is admitted where it is defined, with the rules before it)
      ItemKind::Measure { def, .. } => {
        let _ = sess.prove_measure(def);
      }
      _ => {}
    }
    let _ = sess.take_reports();
  }
  for it in mine.into_iter().filter(|it| wanted(&it.name)) {
    let l = match &it.kind {
      ItemKind::Prop => {
        let p = &prog.props[&it.name];
        match tester.test(&p.params, &p.body, Options::default()) {
          Err(e) => error_line(it, e, print),
          Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
          Ok(_) => {
            let r = sess.prove_prop(&it.name);
            for x in sess.take_reports() {
              print(&x);
            }
            match r {
              Err(e) => error_line(it, e, print),
              Ok(st @ Status::Proven { .. }) => match p.params.iter().find_map(|q| match &q.ty {
                crate::types::Ty::Iface(i, _) if !has_witness(prog, &mut sess, i) => Some(i.clone()),
                _ => None,
              }) {
                Some(i) => line("vacuous-risk", &it.name, vec![Sexp::sym(":interface"), Sexp::Sym(i)]),
                None => status_line(&it.name, &st),
              },
              Ok(st) => status_line(&it.name, &st),
            }
          }
        }
      }
      ItemKind::Impl { impl_, prop } => {
        let (params, pname) = impl_obligation(prog, impl_, prop);
        let iface = &prog.ifaces[&prog.impls[impl_].iface];
        let body = &iface.props.iter().find(|q| q.name == pname).unwrap().body;
        let opts = Options { tenv0: vec![("$self".into(), Closure::Impl(impl_.clone()))], ..Options::default() };
        match tester.test(&params, body, opts) {
          Err(e) => error_line(it, e, print),
          Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
          Ok(_) => {
            let r = sess.prove_impl(impl_, prop);
            for x in sess.take_reports() {
              print(&x);
            }
            match r {
              Err(e) => error_line(it, e, print),
              Ok(st) => status_line(&it.name, &st),
            }
          }
        }
      }
      ItemKind::Measure { def, .. } => {
        // (structural termination is not listed unless it fails)
        let r = sess.prove_measure(def);
        for x in sess.take_reports() {
          print(&x);
        }
        match r {
          Err(e) => error_line(it, e, print),
          Ok(None) => continue,
          Ok(Some(st)) => status_line(&it.name, &st),
        }
      }
      ItemKind::Type | ItemKind::Iface => continue,
    };
    lines.push(l);
  }
  let proven = lines.iter().all(|l| l.as_list().unwrap()[0].is_sym("proven"));
  let mut g = vec![Sexp::sym("gate"), Sexp::sym(&prog.file(file).name)];
  g.extend(lines);
  if opts.only.is_some() {
    g.push(Sexp::sym(if proven && g.len() > 2 { "ITEMS-PROVEN" } else { "ITEMS-OPEN" }));
    print(&Sexp::list(g));
    return GateResult { proven: false, ..Default::default() };
  }
  g.push(Sexp::sym(if proven { "PROVEN" } else { "OPEN" }));
  print(&Sexp::list(g));
  drop(sess);
  if opts.session {
    return GateResult { proven, session: Some((lg.env.mmb_bytes(), lg.env.mm0_text())) };
  }
  if !opts.verdict && opts.cert.is_none() {
    return GateResult { proven, ..Default::default() };
  }
  let mmb = lg.env.mmb_bytes();
  let text = lg.env.mm0_text();
  // every run with -o leaves its certificate, checked or not (the guide, "Kernel")
  let mut wrote = true;
  if let Some(cert) = &opts.cert {
    if let Err(e) = std::fs::write(cert, &mmb).and_then(|_| std::fs::write(format!("{cert}.mm0"), &text)) {
      eprintln!("canon: could not write the certificate {cert}: {e}");
      wrote = false; // the exit status says the run did not do what was asked
    }
  }
  if opts.verdict {
    let dir = std::env::temp_dir().join(format!("canon-verdict-{}", std::process::id()));
    let (ok, mut v) = match crate::verify::check(&mmb, &text, &dir) {
      Ok(r) if r.ok => (true, vec![]),
      Ok(r) => (false, vec![Sexp::list(vec![Sexp::sym("rejected"), Sexp::str(&r.output.trim().chars().take(500).collect::<String>())])]),
      Err(e) => (false, vec![Sexp::list(vec![Sexp::sym("rejected"), Sexp::str(&format!("could not run mm0-c: {e}"))])]),
    };
    let _ = std::fs::remove_dir_all(&dir);
    let mut l = vec![Sexp::sym("verdict"), Sexp::sym(&prog.file(file).name)];
    l.append(&mut v);
    l.push(Sexp::sym(if proven && ok { "PROVEN" } else { "OPEN" }));
    print(&Sexp::list(l));
    return GateResult { proven: proven && ok && wrote, ..Default::default() };
  }
  GateResult { proven: proven && wrote, ..Default::default() }
}

/// An impl of the interface whose laws are all proven (an impl in a base file counts).
fn has_witness(prog: &Program, sess: &mut Session<'_, '_>, iface: &str) -> bool {
  for imp in prog.impls.values() {
    if imp.iface.as_ref() != iface {
      continue;
    }
    if prog.file(imp.file).base {
      return true;
    }
    let laws: Vec<Sym> = prog.ifaces[iface].props.iter().map(|q| q.name.clone()).collect();
    if laws.iter().all(|l| matches!(sess.prove_impl(&imp.name, l), Ok(Status::Proven { .. }))) {
      let _ = sess.take_reports();
      return true;
    }
    let _ = sess.take_reports();
  }
  false
}

fn status_line(name: &Sym, st: &Status) -> Sexp {
  match st {
    Status::Proven { uses } if uses.is_empty() => line("proven", name, vec![]),
    Status::Proven { uses } => line("proven", name, vec![Sexp::sym(":uses"), Sexp::list(uses.iter().map(|u| Sexp::Sym(u.clone())).collect())]),
    Status::Blocked { waits_on } => line("blocked", name, vec![Sexp::sym(":waits-on"), Sexp::list(waits_on.iter().map(|u| Sexp::Sym(u.clone())).collect())]),
    Status::Open { code: c } => line("open", name, code(c)),
  }
}

fn error_line(it: &crate::elab::Item, e: CanonError, print: &mut dyn FnMut(&Sexp)) -> Sexp {
  print(&e.to_sexp());
  line("open", &it.name, code(e.code))
}
