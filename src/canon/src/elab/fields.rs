//! Fields by name: `(get e :f)`, `(change e :f v ..)` and keyword patterns
//! `(ctor :f p ..)` (ADR 0009). Each is sugar: it elaborates to the
//! constructor and `match` it stands for, so the prover, the kernel and the
//! MM0 encoding never see it.

use super::*;

/// A keyword symbol, `:name`, as the field name it gives.
pub(super) fn keyword(x: &Sexp) -> Option<&str> { x.as_sym().and_then(|s| s.strip_prefix(':')).filter(|s| !s.is_empty()) }

impl Program {
  /// The field arguments of a keyword form: `:f v :g w ..`, each field once.
  fn field_pairs<'a>(&self, form: &str, a: &'a [Sexp], cx: &Cx) -> Result<Vec<(Sym, &'a Sexp)>> {
    if a.is_empty() || a.len() % 2 != 0 {
      return Err(err(&cx.where_, "E001", format!("{form} takes fields as :name value pairs")));
    }
    let mut out: Vec<(Sym, &Sexp)> = vec![];
    for pair in a.chunks(2) {
      let Some(f) = keyword(&pair[0]) else {
        return Err(err(&cx.where_, "E001", format!("{form}: expected a field as :name, got {}", pair[0])).about(&pair[0]));
      };
      if out.iter().any(|(g, _)| &**g == f) {
        return Err(err(&cx.where_, "E011", format!("{form} names the field {f} twice")).about(&pair[0]));
      }
      out.push((f.into(), &pair[1]));
    }
    Ok(out)
  }

  /// The constructors of the type of `e`, a value whose fields are wanted by
  /// name. When the type is not known yet, the type whose constructors have
  /// field `f` decides it, if there is one.
  fn record_ctors(&mut self, form: &str, e: &Expr, at: &Sexp, f: &str, cx: &Cx) -> Result<Vec<Sym>> {
    let mut ty = self.metas.prune(&e.ty);
    if matches!(ty, Ty::Meta(_)) {
      let mut owners: Vec<Sym> = self.types.values().filter(|t| t.ctors.iter().any(|c| self.ctors[c].fields.iter().any(|g| &*g.name == f))).map(|t| t.name.clone()).collect();
      owners.sort();
      owners.dedup();
      if owners.len() != 1 {
        let which = if owners.is_empty() { "no type has it".to_string() } else { format!("{} have it", owners.join(", ")) };
        return Err(err(&cx.where_, "E003", format!("{form}: the type of {} is not known here, and the field {f} does not decide it ({which}); give it a type, as a parameter or with a let", short(at))).about(at));
      }
      let (result, _) = self.ctor_type(&self.types[&owners[0]].ctors[0].clone());
      self.metas.unify(&ty, &result);
      ty = self.metas.prune(&e.ty);
    }
    let Some(t) = ty.con_name().and_then(|n| self.types.get(n)) else {
      return Err(err(&cx.where_, "E003", format!("{form}: {} has type {}, which has no fields", short(at), self.metas.show(&ty))).about(at));
    };
    if t.opaque || t.ctors.iter().all(|c| self.ctors[c].fields.is_empty()) {
      return Err(err(&cx.where_, "E003", format!("{form}: {} has type {}, which has no fields", short(at), self.metas.show(&ty))).about(at));
    }
    Ok(t.ctors.clone())
  }

  /// The index of field `f` in constructor `c`: an error unless every
  /// constructor of the type has it (E002 when none has it, E004 when some
  /// lack it, since a union's value may be built by one of those).
  fn field_index(&self, form: &str, ctors: &[Sym], f: &str, at: &Sexp, cx: &Cx) -> Result<Vec<usize>> {
    let idx: Vec<Option<usize>> = ctors.iter().map(|c| self.ctors[c].fields.iter().position(|g| &*g.name == f)).collect();
    let tn = &self.ctors[&ctors[0]].ty_name;
    if idx.iter().all(Option::is_none) {
      let names: Vec<String> = ctors.iter().flat_map(|c| self.ctors[c].fields.iter().map(|g| g.name.to_string())).collect();
      return Err(err(&cx.where_, "E002", format!("{form}: {tn} has no field {f} (its fields: {})", names.join(", "))).about(at));
    }
    if let Some(k) = idx.iter().position(Option::is_none) {
      let c = &ctors[k];
      let e = err(&cx.where_, "E004", format!("{form}: the field {f} is not in every constructor of {tn}: {c} has no {f}; use a match, as (match x (({c} ..) ..) ..)"));
      return Err(e.with_extra(vec![Sexp::sym(":missing"), Sexp::Sym(c.clone())]).about(at));
    }
    Ok(idx.into_iter().map(Option::unwrap).collect())
  }

  /// A variable name for a constructor's field in a generated pattern: the
  /// field's own name unless it would capture or hide a name in scope.
  fn field_var(&self, base: &str, scope: &Scope, taken: &[Sym]) -> Sym {
    let busy = |n: &str| {
      scope.has(n) || taken.iter().any(|t| &**t == n) || self.ctors.contains_key(n) || self.defs.contains_key(n) || SPECIAL.contains(&n) || n == "true" || n == "false"
    };
    let mut n = base.to_string();
    let mut k = 1;
    while busy(&n) {
      n = format!("{base}{k}");
      k += 1;
    }
    n.into()
  }

  /// `(get e :f)`: the field `f` of `e`, as `(match e ((c .. f ..) f) ..)`.
  pub(super) fn get_(&mut self, a: &[Sexp], scope: &Scope, cx: &Cx) -> Result<Expr> {
    if a.len() != 2 || keyword(&a[1]).is_none() {
      return Err(err(&cx.where_, "E001", "get takes a value and a field, as (get p :x)"));
    }
    let f = keyword(&a[1]).unwrap();
    let e = self.ex(&a[0], scope, cx)?;
    let ctors = self.record_ctors("get", &e, &a[0], f, cx)?;
    let idx = self.field_index("get", &ctors, f, &a[1], cx)?;
    let res = self.metas.fresh(false);
    let v = self.field_var(f, scope, &[]);
    let mut clauses = vec![];
    for (c, &k) in ctors.iter().zip(&idx) {
      let (result, fields) = self.ctor_type(c);
      self.metas.unify(&result, &e.ty);
      if !self.metas.unify(&fields[k], &res) {
        return Err(err(&cx.where_, "E003", format!("get: the field {f} has type {} in {c} but {} in {}", self.metas.show(&fields[k]), self.metas.show(&res), ctors[0])).about(&a[1]));
      }
      let args = fields.iter().enumerate().map(|(j, t)| if j == k { Pat::Var(v.clone(), t.clone()) } else { Pat::Wild(t.clone()) }).collect();
      clauses.push(Clause { pat: Pat::Ctor(c.clone(), args, e.ty.clone()), body: mk(ExprK::Var(v.clone()), fields[k].clone()) });
    }
    Ok(mk(ExprK::Match { scrut: Box::new(e), clauses }, res))
  }

  /// `(change e :f v ..)`: `e` with the fields named replaced, as
  /// `(match e ((c x1 _ x3) (c x1 v x3)) ..)`.
  pub(super) fn change_(&mut self, a: &[Sexp], scope: &Scope, cx: &Cx) -> Result<Expr> {
    if a.len() < 3 {
      return Err(err(&cx.where_, "E001", "change takes a value and fields, as (change p :x 1)"));
    }
    let pairs = self.field_pairs("change", &a[1..], cx)?;
    let e = self.ex(&a[0], scope, cx)?;
    let ctors = self.record_ctors("change", &e, &a[0], &pairs[0].0, cx)?;
    let mut idxs = vec![];
    for (k, (f, _)) in pairs.iter().enumerate() {
      idxs.push(self.field_index("change", &ctors, f, &a[1 + 2 * k], cx)?);
    }
    // each new value once, at the field's type in the first constructor
    let (result0, fields0) = self.ctor_type(&ctors[0]);
    self.metas.unify(&result0, &e.ty);
    let mut vals = vec![];
    for (k, (f, x)) in pairs.iter().enumerate() {
      let t = fields0[idxs[k][0]].clone();
      let w = Want { ty: t.clone(), why: format!("the type of field {f} of {}", self.ctors[&ctors[0]].ty_name) };
      let v = self.ex_want(x, scope, cx, Some(&w))?;
      self.expect_at(cx, x, &v.ty, &t, &format!("field {f} must be"), None)?;
      vals.push(v);
    }
    let mut clauses = vec![];
    for (ci, c) in ctors.iter().enumerate() {
      let (result, fields) = self.ctor_type(c);
      self.metas.unify(&result, &e.ty);
      let names: Vec<Sym> = self.ctors[c].fields.iter().map(|g| g.name.clone()).collect();
      let mut pats = vec![];
      let mut args = vec![];
      let mut taken: Vec<Sym> = vec![];
      for (j, t) in fields.iter().enumerate() {
        if let Some(k) = idxs.iter().position(|ix| ix[ci] == j) {
          if !self.metas.unify(t, &vals[k].ty) {
            let f = &pairs[k].0;
            return Err(err(&cx.where_, "E003", format!("change: the field {f} has type {} in {c} but {} in {}", self.metas.show(t), self.metas.show(&vals[k].ty), ctors[0])).about(pairs[k].1));
          }
          pats.push(Pat::Wild(t.clone()));
          args.push(vals[k].clone());
        } else {
          let v = self.field_var(&names[j], scope, &taken);
          taken.push(v.clone());
          pats.push(Pat::Var(v.clone(), t.clone()));
          args.push(mk(ExprK::Var(v), t.clone()));
        }
      }
      clauses.push(Clause { pat: Pat::Ctor(c.clone(), pats, e.ty.clone()), body: mk(ExprK::Ctor { name: c.clone(), args }, e.ty.clone()) });
    }
    let ty = e.ty.clone();
    Ok(mk(ExprK::Match { scrut: Box::new(e), clauses }, ty))
  }

  /// The patterns of a keyword pattern's fields, `(c :f p ..)`, in field
  /// order, `_` for each field it leaves out.
  pub(super) fn keyword_fields(&mut self, c: &str, ps: &[Sexp], fields: &[Ty], sc: &mut Scope, bound: &mut Vec<Sym>, cx: &Cx) -> Result<Vec<Pat>> {
    let pairs = self.field_pairs(&format!("the pattern ({c} ..)"), ps, cx)?;
    let names: Vec<Sym> = self.ctors[c].fields.iter().map(|g| g.name.clone()).collect();
    let mut slots: Vec<Option<&Sexp>> = vec![None; names.len()];
    for (k, (f, p)) in pairs.iter().enumerate() {
      let Some(j) = names.iter().position(|g| g == f) else {
        let list = names.iter().map(|g| g.to_string()).collect::<Vec<_>>().join(", ");
        let has = if names.is_empty() { "no fields".to_string() } else { format!("fields {list}") };
        return Err(err(&cx.where_, "E002", format!("{c} has no field {f} (it has {has})")).about(&ps[2 * k]));
      };
      slots[j] = Some(p);
    }
    let mut out = vec![];
    for (j, s) in slots.into_iter().enumerate() {
      out.push(match s {
        Some(p) => self.pattern(p, &fields[j], sc, bound, cx)?,
        None => Pat::Wild(fields[j].clone()),
      });
    }
    Ok(out)
  }
}
