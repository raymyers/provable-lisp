//! `canon check`: test every item, check every proof, print the gate.

use crate::elab::{ItemKind, Param, Program};
use crate::eval::Closure;
use crate::syntax::{CanonError, Sexp, Sym};
use crate::testing::{Options, Tester};
use crate::types::subst;
use std::collections::HashMap;

pub struct GateResult {
  pub proven: bool,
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

pub fn gate(prog: &Program, file: usize, print: &mut dyn FnMut(&Sexp)) -> GateResult {
  let files = prog.closure(file);
  let tester = Tester::new(prog);
  let mut lines = vec![];
  for it in prog.items.iter().filter(|it| files.contains(&it.file)) {
    let l = match &it.kind {
      ItemKind::Prop => {
        let p = &prog.props[&it.name];
        match tester.test(&p.params, &p.body, Options::default()) {
          Err(e) => error_line(it, e, print),
          Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
          Ok(_) if !prog.proofs.contains_key(&it.name) => line("open", &it.name, code("E031")),
          // (milestone 4: proofs)
          Ok(_) => line("open", &it.name, code("E021")),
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
          Ok(_) => line("open", &it.name, code("E021")),
        }
      }
      ItemKind::Measure { def, .. } => {
        // structural termination is not listed unless it fails (milestone 4: termination proofs)
        if prog.defs[def].measure.is_none() {
          continue;
        }
        line("open", &it.name, code("E030"))
      }
      ItemKind::Type | ItemKind::Iface => continue,
    };
    lines.push(l);
  }
  // a proof of nothing: its name is a typo, or the property was renamed
  let names: std::collections::HashSet<&Sym> = prog.items.iter().map(|it| &it.name).collect();
  for n in &prog.proof_order {
    let pf = &prog.proofs[n];
    if !files.contains(&pf.file) || names.contains(n) {
      continue;
    }
    let e = CanonError::new(&**n, "E023", format!("{n} is not a property, a measure obligation or an impl obligation"));
    print(&e.to_sexp());
    lines.push(line("open", n, code("E023")));
  }
  let proven = lines.iter().all(|l| l.as_list().unwrap()[0].is_sym("proven"));
  let mut g = vec![Sexp::sym("gate"), Sexp::sym(&prog.file(file).name)];
  g.extend(lines);
  g.push(Sexp::sym(if proven { "SPEC-PROVEN" } else { "SPEC-OPEN" }));
  print(&Sexp::list(g));
  GateResult { proven }
}

fn error_line(it: &crate::elab::Item, e: CanonError, print: &mut dyn FnMut(&Sexp)) -> Sexp {
  print(&e.to_sexp());
  line("open", &it.name, code(e.code))
}
