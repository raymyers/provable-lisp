//! `canon ask`: queries.

use crate::elab::{Expr, FileId, ItemKind, Program};
use crate::logic::Logic;
use crate::proof::Session;
use crate::eval::{value_sexp, Interp};
use crate::syntax::{read_spans, At, CanonError, Result, Sexp};
use crate::testing::{Options, Tester};
use num_bigint::BigInt;
use std::rc::Rc;

/// The answers to a query: s-expressions, or (`Err` side of each) raw text lines.
pub enum Answer {
  Sexp(Sexp),
  Text(String),
}

/// A query as written (`canon ask FILE QUERY`, the editor's query box): read,
/// then [`ask`]. An error's `:at` is in the query's text: where the
/// expression it is about starts, else where the query does.
pub fn ask_text(prog: &mut Program, file: FileId, text: &str) -> Result<Vec<Answer>> {
  let (q, spans) = read_spans(text, "query")?;
  if q.len() != 1 {
    return Err(CanonError::new("query", "E001", "a query is one form, such as (eval term)"));
  }
  ask(prog, file, &q[0]).map_err(|mut e| {
    if e.at.is_none() {
      let pos = e.node.and_then(|n| spans.get(n)).or_else(|| spans.get(crate::syntax::node_key(&q[0]))).unwrap_or(0);
      let (line, col) = spans.line_col(pos);
      e.at = Some(At { file: None, line, col });
    }
    e.node = None;
    e
  })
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
    "simp" => {
      let (params, body) = prog.term_free(&arg, "query")?;
      let body = Expr { ty: prog.metas.zonk(&body.ty, false), ..body };
      let prog: &Program = prog;
      let mut lg = Logic::new(prog).map_err(|e| CanonError::new("query", "E021", e.0))?;
      let mut sess = Session::new(&mut lg);
      // (the file's theorems, tested and proved first in file order, silently,
      // as `check --only` does: their rules are the query's)
      for it in prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop) && prog.thms.contains_key(&it.name)) {
        let p = &prog.props[&it.name];
        if matches!(Tester::new(prog).test(&p.params, &p.body, Options::default()), Ok(t) if t.ok) {
          let _ = sess.prove_prop(&it.name);
        }
        let _ = sess.take_reports();
      }
      Ok(vec![Answer::Sexp(sess.simp_query(&params, &body)?)])
    }
    "rules" => {
      let Some(f) = arg.as_sym().filter(|n| prog.defs.contains_key(*n)) else {
        return Err(CanonError::new("query", "E002", format!("unknown function {arg}")));
      };
      let mut out = vec![Sexp::sym("rules"), arg.clone(), Sexp::list(vec![Sexp::sym("defun"), arg.clone()])];
      for it in prog.items.iter().filter(|it| matches!(it.kind, ItemKind::Prop)) {
        let p = &prog.props[&it.name];
        let mut c = p.src.as_list().and_then(|l| l.get(3)).cloned().unwrap_or(Sexp::sym("?"));
        while c.head() == Some("implies") {
          c = c.as_list().unwrap().get(2).cloned().unwrap_or(Sexp::sym("?"));
        }
        let lhs = if c.head() == Some("=") { c.as_list().unwrap().get(1).cloned().unwrap_or(c.clone()) } else { c };
        if lhs.head() == Some(f) {
          out.push(Sexp::list(vec![Sexp::sym("defthm"), Sexp::Sym(p.name.clone())]));
        }
      }
      Ok(vec![Answer::Sexp(Sexp::list(out))])
    }
    _ => Err(CanonError::new("query", "E016", format!("query {kind} is not implemented yet"))),
  }
}
