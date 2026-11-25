//! `canon ask`: queries.

use crate::elab::{FileId, Program};
use crate::eval::{value_sexp, Interp};
use crate::syntax::{CanonError, Result, Sexp};
use crate::testing::{Options, Tester};
use num_bigint::BigInt;
use std::rc::Rc;

/// The answers to a query: s-expressions, or (`Err` side of each) raw text lines.
pub enum Answer {
  Sexp(Sexp),
  Text(String),
}

pub fn ask(prog: &mut Program, _file: FileId, q: &Sexp) -> Result<Vec<Answer>> {
  let Some(l) = q.as_list().filter(|l| l.first().and_then(Sexp::as_sym).is_some()) else {
    return Err(CanonError::new("query", "E001", format!("unknown query {q}")));
  };
  let kind = l[0].as_sym().unwrap();
  let arg = l.get(1).cloned().unwrap_or(Sexp::sym("?"));
  match kind {
    "eval" => {
      let e = prog.term(&arg, &[], "query")?;
      let prog: &Program = prog;
      let v = Interp::new(prog).ev(&e, &Rc::new(vec![]), &Rc::new(vec![]))?;
      Ok(vec![Answer::Sexp(value_sexp(&v))])
    }
    "test" => {
      let (params, body, name) = match arg.as_sym().filter(|s| prog.props.contains_key(*s)) {
        Some(n) => {
          let p = prog.props[n].clone();
          (p.params, p.body, Some(p.name))
        }
        None => {
          let (params, body) = prog.term_free(&arg, "query")?;
          (params, body, None)
        }
      };
      let prog: &Program = prog;
      let r = Tester::new(prog).test(&params, &body, Options::default())?;
      let mut v = vec![Sexp::sym(if r.ok { "pass" } else { "fail" })];
      if let Some(n) = name {
        v.push(Sexp::Sym(n));
      }
      if r.ok {
        v.push(Sexp::sym(":tested"));
        v.push(Sexp::Num(BigInt::from(r.tested)));
      } else {
        v.push(Sexp::sym(":counterexample"));
        v.push(Sexp::list(r.counterexample.iter().map(|(n, x)| Sexp::list(vec![Sexp::Sym(n.clone()), x.clone()])).collect()));
      }
      Ok(vec![Answer::Sexp(Sexp::list(v))])
    }
    _ => Err(CanonError::new("query", "E016", format!("query {kind} is not implemented yet"))),
  }
}
