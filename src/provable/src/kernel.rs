//! The logical environment and proof construction.
//!
//! The environment starts from a base theory (an `.mm0` statement file and its
//! `.mmb` proofs, read with `mm0b_parser`) and grows by definitions and
//! theorems. Expressions are hash-consed within a declaration context
//! ([`Ctx`]), so equality is identity, as MMB's proof checker needs. A proof
//! is a tree of theorem applications and conversions; applying a theorem
//! checks its hypotheses against the statement, and a conversion (unfolding
//! definitions) is checked when the proof is written. mm0-c checks the
//! result: nothing here is trusted.
//!
//! The output is a new MMB file (the base proofs followed by the new
//! statements) and the `.mm0` text that states them. The MMB writer is our
//! own, modelled on `mm0b_parser`'s `Mm0Writer`.

use mm0b_parser::{cmd, write_cmd, write_cmd_bytes, BasicMmbFile, UnifyCmd};
use mm0_util::{SortId, TermId, ThmId};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;

/// The base theory: `acl2.mm0` and its proofs `acl2.mmb`.
pub const BASE_MM0: &str = include_str!("../../theories/acl2.mm0");
pub const BASE_MMB: &[u8] = include_bytes!("../../theories/acl2.mmb");

/// A cap on proof-size counts: 2^40 natively, 2^30 on 32-bit wasm.
const SIZE_CAP: usize = if usize::BITS >= 64 { 1usize << (usize::BITS - 24) } else { 1usize << 30 };

#[derive(Debug)]
pub struct KernelError(pub String);
pub type KResult<T> = Result<T, KernelError>;
fn kerr<T>(msg: impl Into<String>) -> KResult<T> { Err(KernelError(msg.into())) }

/// A statement template: an expression over the declaration's variables
/// (and, in a definition's body, its dummy variables).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Tmpl {
  Var(u32),
  Dummy(u32, u8),
  App(u32, Rc<[Tmpl]>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgTy {
  pub sort: u8,
  pub bound: bool,
  /// For a regular variable, the bound variables it may depend on (a bit set).
  pub deps: u64,
}

impl ArgTy {
  fn encode(self) -> u64 {
    let mut x = u64::from(self.sort & 0x7f) << 56;
    if self.bound {
      x |= 1 << 63;
    }
    x | (self.deps & ((1 << 56) - 1))
  }
  fn decode(x: u64) -> ArgTy { ArgTy { sort: ((x >> 56) & 0x7f) as u8, bound: x >> 63 == 1, deps: x & ((1 << 56) - 1) } }
}

#[derive(Clone, Debug)]
pub struct Term {
  pub name: String,
  pub args: Vec<ArgTy>,
  pub ret: ArgTy,
  /// A definition: its body and the sorts of its dummy variables.
  pub def: Option<(Tmpl, Vec<u8>)>,
  pub var_names: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Thm {
  pub name: String,
  pub args: Vec<ArgTy>,
  pub hyps: Vec<Tmpl>,
  pub concl: Tmpl,
  pub var_names: Vec<String>,
}

impl Thm {
  /// The number of its leading variables that are not bound: those of a
  /// def's defining equation `F_def` are the def's arguments, then the
  /// binders `w w1 ..` of its body's function terms.
  pub fn nfree(&self) -> usize { self.args.iter().take_while(|a| !a.bound).count() }

  /// The nesting depth whose function terms variable `i` binds, if it is
  /// such a binder (`w` 0, `w1` 1 ..: `Logic::lam_var_infos`).
  pub fn lam_var(&self, i: usize) -> Option<usize> {
    if !self.args[i].bound {
      return None;
    }
    let n = self.var_names.get(i)?.strip_prefix('w')?;
    if n.is_empty() { Some(0) } else { n.parse().ok().filter(|_| n.bytes().all(|c| c.is_ascii_digit())) }
  }
  pub fn is_lam_var(&self, i: usize) -> bool { self.lam_var(i).is_some() }
}

/// The heap mm0-c checks a theorem in (its HEAP_SIZE, 2^16), less a margin.
const HEAP_LIMIT: usize = 60_000;

/// A new statement, for output.
struct Stmt {
  cmd: u8,
  /// The term or theorem table entry it adds: `(is_thm, id)`.
  entry: (bool, u32),
  /// The `args` array and unify stream of the table entry.
  table_data: Vec<u8>,
  /// The proof stream body (after the statement command).
  body: Vec<u8>,
  mm0: Option<String>,
}

/// A new statement, for the MM0 view (`mm0view.rs`).
pub struct StmtInfo<'a> {
  pub name: &'a str,
  pub thm: bool,
  /// The theorem's or term's id.
  pub id: u32,
  pub local: bool,
  /// Its `.mm0` text (None for a local statement).
  pub mm0: Option<&'a str>,
  /// Its proof stream (a theorem) or value (a def).
  pub body: &'a [u8],
}

pub struct Env {
  pub sort_names: Vec<String>,
  sort_data: Vec<u8>,
  pub terms: Vec<Term>,
  pub thms: Vec<Thm>,
  term_ids: HashMap<String, u32>,
  thm_ids: HashMap<String, u32>,
  base: AlignedBytes,
  base_terms: usize,
  base_thms: usize,
  new: Vec<Stmt>,
}

/// Bytes with 8-byte alignment (MMB parsing needs it).
struct AlignedBytes {
  words: Vec<u64>,
  len: usize,
}
impl AlignedBytes {
  fn new(b: &[u8]) -> AlignedBytes {
    let mut words = vec![0u64; b.len().div_ceil(8)];
    let bytes: &mut [u8] = bytemuck_cast(&mut words);
    bytes[..b.len()].copy_from_slice(b);
    AlignedBytes { words, len: b.len() }
  }
  fn bytes(&self) -> &[u8] {
    // SAFETY: u64 storage reinterpreted as bytes, within its length
    unsafe { std::slice::from_raw_parts(self.words.as_ptr().cast::<u8>(), self.len) }
  }
}
fn bytemuck_cast(w: &mut [u64]) -> &mut [u8] {
  // SAFETY: any u64 storage is valid as bytes
  unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast::<u8>(), w.len() * 8) }
}

/// Decode a unify stream: the conclusion (or a definition's body) and the
/// hypotheses, as templates; the dummies' sorts are collected.
fn decode_unify(mut it: impl Iterator<Item = UnifyCmd>, nargs: usize, arity: &impl Fn(u32) -> usize, dummies: &mut Vec<u8>) -> KResult<(Tmpl, Vec<Tmpl>)> {
  let mut heap: Vec<Tmpl> = (0..nargs as u32).map(Tmpl::Var).collect();
  fn expr(it: &mut dyn Iterator<Item = UnifyCmd>, heap: &mut Vec<Tmpl>, arity: &dyn Fn(u32) -> usize, dummies: &mut Vec<u8>) -> KResult<Tmpl> {
    match it.next() {
      Some(UnifyCmd::Ref(i)) => heap.get(i as usize).cloned().ok_or_else(|| KernelError("bad unify ref".into())),
      Some(UnifyCmd::Term { tid, save }) => {
        let slot = if save {
          heap.push(Tmpl::Var(u32::MAX));
          Some(heap.len() - 1)
        } else {
          None
        };
        let n = arity(tid.0);
        let mut args = Vec::with_capacity(n);
        for _ in 0..n {
          args.push(expr(it, heap, arity, dummies)?);
        }
        let node = Tmpl::App(tid.0, args.into());
        if let Some(s) = slot {
          heap[s] = node.clone();
        }
        Ok(node)
      }
      Some(UnifyCmd::Dummy(s)) => {
        let node = Tmpl::Dummy(dummies.len() as u32, s.0);
        dummies.push(s.0);
        heap.push(node.clone());
        Ok(node)
      }
      _ => kerr("bad unify stream"),
    }
  }
  let concl = expr(&mut it, &mut heap, arity, dummies)?;
  let mut hyps = vec![];
  loop {
    match it.next() {
      None => break,
      Some(UnifyCmd::Hyp) => hyps.push(expr(&mut it, &mut heap, arity, dummies)?),
      Some(_) => return kerr("bad unify stream"),
    }
  }
  hyps.reverse();
  Ok((concl, hyps))
}

fn encode_tmpl(w: &mut Vec<u8>, t: &Tmpl, nvars: u32, dummies: &mut HashMap<u32, u32>) {
  match t {
    Tmpl::Var(v) => write_cmd(w, cmd::UNIFY_REF, *v).unwrap(),
    Tmpl::Dummy(d, s) => match dummies.get(d) {
      Some(&h) => write_cmd(w, cmd::UNIFY_REF, h).unwrap(),
      None => {
        write_cmd(w, cmd::UNIFY_DUMMY, u32::from(*s)).unwrap();
        let h = nvars + dummies.len() as u32;
        dummies.insert(*d, h);
      }
    },
    Tmpl::App(id, args) => {
      write_cmd(w, cmd::UNIFY_TERM, *id).unwrap();
      for a in args.iter() {
        encode_tmpl(w, a, nvars, dummies);
      }
    }
  }
}

impl Env {
  /// The base theory.
  pub fn base() -> KResult<Env> {
    let base = AlignedBytes::new(BASE_MMB);
    let f = BasicMmbFile::parse(base.bytes()).map_err(|e| KernelError(format!("base mmb: {e:?}")))?;
    let mut env = Env {
      sort_names: vec![],
      sort_data: vec![],
      terms: vec![],
      thms: vec![],
      term_ids: HashMap::new(),
      thm_ids: HashMap::new(),
      base_terms: 0,
      base_thms: 0,
      new: vec![],
      base: AlignedBytes::new(&[]),
    };
    let nsorts = f.sorts.len();
    for i in 0..nsorts {
      env.sort_names.push(f.try_sort_name(SortId(i as u8)).unwrap_or("?").to_string());
      env.sort_data.push(f.sorts[i].0);
    }
    let nterms = f.terms.len();
    for i in 0..nterms {
      let t = f.term(TermId(i as u32)).ok_or_else(|| KernelError("term".into()))?;
      let args: Vec<ArgTy> = t.args().iter().map(|a| ArgTy::decode(a.into_inner())).collect();
      let ret = ArgTy::decode(t.ret().into_inner());
      let var_names = names_of(f.term_vars_opt(TermId(i as u32)), args.len());
      let mut term = Term { name: f.try_term_name(TermId(i as u32)).unwrap_or("?").to_string(), args, ret, def: None, var_names };
      if t.def() {
        let mut dummies = vec![];
        let arity = |j: u32| if (j as usize) < env.terms.len() { env.terms[j as usize].args.len() } else { t.args().len() };
        let cmds: Vec<UnifyCmd> = t.unify().map(|c| c.map_err(|e| KernelError(format!("{e:?}")))).collect::<KResult<_>>()?;
        let (body, _) = decode_unify(cmds.into_iter(), term.args.len(), &arity, &mut dummies)?;
        term.def = Some((body, dummies));
      }
      env.term_ids.insert(term.name.clone(), i as u32);
      env.terms.push(term);
    }
    let nthms = f.thms.len();
    for i in 0..nthms {
      let t = f.thm(ThmId(i as u32)).ok_or_else(|| KernelError("thm".into()))?;
      let args: Vec<ArgTy> = t.args().iter().map(|a| ArgTy::decode(a.into_inner())).collect();
      let arity = |j: u32| env.terms[j as usize].args.len();
      let cmds: Vec<UnifyCmd> = t.unify().map(|c| c.map_err(|e| KernelError(format!("{e:?}")))).collect::<KResult<_>>()?;
      let (concl, hyps) = decode_unify(cmds.into_iter(), args.len(), &arity, &mut vec![])?;
      let var_names = names_of(f.thm_vars_opt(ThmId(i as u32)), args.len());
      let name = f.try_thm_name(ThmId(i as u32)).unwrap_or("?").to_string();
      env.thm_ids.insert(name.clone(), i as u32);
      env.thms.push(Thm { name, args, hyps, concl, var_names });
    }
    env.base_terms = nterms;
    env.base_thms = nthms;
    drop(f);
    env.base = base;
    Ok(env)
  }

  /// The theory only grows, so a snapshot is a set of lengths.
  pub fn snapshot(&self) -> (usize, usize, usize) { (self.terms.len(), self.thms.len(), self.new.len()) }
  pub fn restore(&mut self, s: (usize, usize, usize)) {
    for t in self.terms.drain(s.0..) {
      self.term_ids.remove(&t.name);
    }
    for t in self.thms.drain(s.1..) {
      self.thm_ids.remove(&t.name);
    }
    self.new.truncate(s.2);
  }

  pub fn sort_id(&self, name: &str) -> u8 { self.sort_names.iter().position(|s| s == name).unwrap_or_else(|| panic!("unknown sort {name}")) as u8 }
  pub fn term_id(&self, name: &str) -> u32 { *self.term_ids.get(name).unwrap_or_else(|| panic!("unknown term {name}")) }
  pub fn thm_id(&self, name: &str) -> u32 { *self.thm_ids.get(name).unwrap_or_else(|| panic!("unknown theorem {name}")) }
  pub fn has_term(&self, name: &str) -> bool { self.term_ids.contains_key(name) }
  pub fn has_thm(&self, name: &str) -> bool { self.thm_ids.contains_key(name) }

  // -------------------------------------------------------------------------
  // the kernel: applying theorems

  /// Apply theorem `name` to proofs of its hypotheses. `sub` gives values for
  /// variables by name; `target` is the expected conclusion, if known.
  /// Unassigned bound variables get fresh dummies.
  pub fn use_thm(&self, cx: &mut Ctx, name: &str, hyps: &[P], sub: &[(&str, E)], target: Option<E>) -> KResult<P> {
    let id = *self.thm_ids.get(name).ok_or_else(|| KernelError(format!("unknown theorem {name}")))?;
    let thm = &self.thms[id as usize];
    if hyps.len() != thm.hyps.len() {
      return kerr(format!("{name}: expected {} hypotheses, got {}", thm.hyps.len(), hyps.len()));
    }
    let mut subst: Vec<Option<E>> = vec![None; thm.args.len()];
    for (k, v) in sub {
      let i = thm.var_names.iter().position(|n| n == k).filter(|&i| i < thm.args.len());
      let Some(i) = i else { return kerr(format!("{name}: no variable {k}")) };
      subst[i] = Some(*v);
    }
    if let Some(t) = target {
      if !cx.match_tmpl(&thm.concl, t, &mut subst) {
        return kerr(format!("{name}: conclusion does not match\n  pattern: {}\n  actual:  {}", self.show_tmpl(&thm.concl, thm), self.show(cx, t)));
      }
    }
    for (i, h) in thm.hyps.iter().enumerate() {
      let c = cx.concl(hyps[i]);
      if !cx.match_tmpl(h, c, &mut subst) {
        return kerr(format!("{name}: hypothesis {} does not match\n  pattern: {}\n  actual:  {}", i + 1, self.show_tmpl(h, thm), self.show(cx, c)));
      }
    }
    let mut full = Vec::with_capacity(subst.len());
    for (i, a) in thm.args.iter().enumerate() {
      match subst[i] {
        Some(e) => full.push(e),
        // (a binder of function terms, as in a def's defining equation: the
        // context's filler, so that two uses give the same function term;
        // a fresh dummy where an argument mentions it)
        None if thm.is_lam_var(i) => {
          let f = cx.lam_filler(thm.lam_var(i).unwrap_or(0), a.sort);
          let clash = subst.iter().flatten().any(|&e| cx.mentions(e, f));
          full.push(if clash { cx.dummy(a.sort) } else { f });
        }
        None if a.bound => full.push(cx.dummy(a.sort)),
        None => return kerr(format!("{name}: cannot determine variable {}", thm.var_names.get(i).map_or("?", String::as_str))),
      }
    }
    let concl = cx.inst(self, &thm.concl, &full, &[])?;
    Ok(cx.add_proof(PNode::Thm { thm: id, subst: full.into(), hyps: hyps.into(), concl }))
  }

  /// Apply an implication-form theorem `A1 -> .. -> An -> C` (with no
  /// hypotheses) to proofs of `A1 .. An`, by modus ponens.
  pub fn use_mp(&self, cx: &mut Ctx, name: &str, args: &[P]) -> KResult<P> {
    let id = *self.thm_ids.get(name).ok_or_else(|| KernelError(format!("unknown theorem {name}")))?;
    let thm = &self.thms[id as usize];
    let im = self.term_id("im");
    let mut subst: Vec<Option<E>> = vec![None; thm.args.len()];
    let mut t = &thm.concl;
    for &a in args {
      let Tmpl::App(h, xs) = t else { return kerr(format!("{name}: too many arguments")) };
      if *h != im {
        return kerr(format!("{name}: too many arguments"));
      }
      let c = cx.concl(a);
      if !cx.match_tmpl(&xs[0], c, &mut subst) {
        return kerr(format!("{name}: argument does not match\n  pattern: {}\n  actual:  {}", self.show_tmpl(&xs[0], thm), self.show(cx, c)));
      }
      t = &xs[1];
    }
    let names: Vec<(String, E)> = subst.iter().enumerate().filter_map(|(i, e)| e.map(|e| (thm.var_names[i].clone(), e))).collect();
    let sub: Vec<(&str, E)> = names.iter().map(|(n, e)| (n.as_str(), *e)).collect();
    let mut p = self.use_thm(cx, name, &[], &sub, None)?;
    for &a in args {
      p = self.use_thm(cx, "ax_mp", &[p, a], &[], None)?;
    }
    Ok(p)
  }

  /// A proof of `target` from a proof of a definitionally equal expression.
  pub fn conv(&self, cx: &mut Ctx, target: E, p: P) -> P {
    if cx.concl(p) == target {
      p
    } else {
      cx.add_proof(PNode::Conv { concl: target, p })
    }
  }

  /// Unfold a definition application one step. With `like`, dummies are
  /// chosen to match it where possible.
  pub fn unfold(&self, cx: &mut Ctx, e: E, like: Option<E>) -> KResult<E> {
    let Node::App(t, args) = cx.node(e).clone() else { return kerr("not an application") };
    let Some((body, dsorts)) = &self.terms[t as usize].def else { return kerr(format!("{} is not a definition", self.terms[t as usize].name)) };
    let mut subst: Vec<Option<E>> = args.iter().map(|&a| Some(a)).collect();
    let mut dsubst: Vec<Option<E>> = vec![None; dsorts.len()];
    if let Some(l) = like {
      cx.match_tmpl_d(body, l, &mut subst, &mut dsubst);
    }
    // (a dummy left open: the same one at every unfolding of this def in this
    // context, so that two unfoldings of a def with a `(fn ..)` in its body
    // give the same term; a fresh one where an argument mentions it)
    let mut ds: Vec<E> = vec![];
    for (i, &s) in dsorts.iter().enumerate() {
      ds.push(match dsubst[i] {
        Some(d) => d,
        None => {
          let d = cx.def_dummy(t, i, s);
          if args.iter().any(|&a| cx.mentions(a, d)) { cx.dummy(s) } else { d }
        }
      });
    }
    cx.inst(self, body, &args, &ds)
  }

  // -------------------------------------------------------------------------
  // printing

  pub fn show(&self, cx: &Ctx, e: E) -> String {
    let mut s = String::new();
    self.show_into(cx, e, true, &mut s);
    s
  }
  fn show_into(&self, cx: &Ctx, e: E, top: bool, out: &mut String) {
    match cx.node(e) {
      Node::Var(i) => out.push_str(&cx.vars[*i as usize].name),
      Node::Dummy(i, _) => {
        let _ = write!(out, "_{i}");
      }
      Node::App(t, args) => {
        let name = &self.terms[*t as usize].name;
        if args.is_empty() {
          out.push_str(name);
          return;
        }
        if !top {
          out.push('(');
        }
        out.push_str(name);
        for &a in args.iter() {
          out.push(' ');
          self.show_into(cx, a, false, out);
        }
        if !top {
          out.push(')');
        }
      }
    }
  }
  /** A theorem's statement, for developers: `name {bound} (vars): hyps > concl`. */
  pub fn describe_thm(&self, name: &str) -> String {
    let Some(&id) = self.thm_ids.get(name) else { return format!("{name}: no such theorem") };
    let t = &self.thms[id as usize];
    let vars: Vec<String> = t.args.iter().enumerate().map(|(i, a)| {
      let n = t.var_names.get(i).cloned().unwrap_or_default();
      let s = &self.sort_names[a.sort as usize];
      if a.bound { format!("{{{n}: {s}}}") } else { format!("({n}: {s})") }
    }).collect();
    let mut out = format!("{name} {}:", vars.join(" "));
    for h in &t.hyps {
      out += &format!(" $ {} $ >", self.show_tmpl(h, t));
    }
    out += &format!(" $ {} $", self.show_tmpl(&t.concl, t));
    out
  }

  pub fn show_tmpl(&self, t: &Tmpl, decl: &Thm) -> String {
    match t {
      Tmpl::Var(v) => decl.var_names.get(*v as usize).cloned().unwrap_or_else(|| format!("v{v}")),
      Tmpl::Dummy(d, _) => format!(".d{d}"),
      Tmpl::App(id, args) if args.is_empty() => self.terms[*id as usize].name.clone(),
      Tmpl::App(id, args) => {
        let parts: Vec<String> = args.iter().map(|a| self.show_tmpl(a, decl)).collect();
        format!("({} {})", self.terms[*id as usize].name, parts.join(" "))
      }
    }
  }

  // -------------------------------------------------------------------------
  // proof streams

  /// The proof stream body of a theorem (hypotheses, proof, end) or of a
  /// definition's value. Every distinct expression is built once and saved
  /// on the heap.
  fn emit(&self, cx: &mut Ctx, root: Emit) -> KResult<Vec<u8>> { Ok(self.emit_n(cx, root)?.0) }

  /// The proof stream, and the number of heap entries it uses.
  fn emit_n(&self, cx: &mut Ctx, root: Emit) -> KResult<(Vec<u8>, u32)> {
    let mut em = Emitter { w: vec![], heap_e: HashMap::new(), heap_p: HashMap::new(), next: 0 };
    for i in 0..cx.vars.len() {
      let v = cx.var(i);
      em.heap_e.insert(v, em.next);
      em.next += 1;
    }
    match root {
      Emit::Def(e) => em.expr(self, cx, e)?,
      Emit::Thm(p) => {
        for i in 0..cx.hyps.len() {
          let h = cx.hyps[i];
          em.expr(self, cx, h)?;
          write_cmd(&mut em.w, cmd::PROOF_HYP, 0).unwrap();
          let hp = cx.hyp_proof(i);
          em.heap_p.insert(hp, em.next);
          em.next += 1;
        }
        em.proof(self, cx, p)?;
      }
    }
    em.w.push(0);
    Ok((em.w, em.next))
  }

  // -------------------------------------------------------------------------
  // new declarations

  fn binders(&self, cx: &Ctx, dummies: &[(u32, u8)]) -> String {
    let mut bs: Vec<String> = cx
      .vars
      .iter()
      .map(|v| if v.bound { format!("{{{}: {}}}", v.name, self.sort_names[v.sort as usize]) } else { format!("({}: {})", v.name, self.sort_names[v.sort as usize]) })
      .collect();
    for (i, (_, s)) in dummies.iter().enumerate() {
      bs.push(format!("{{.d{i}: {}}}", self.sort_names[*s as usize]));
    }
    if bs.is_empty() { String::new() } else { format!(" {}", bs.join(" ")) }
  }

  fn args_of(cx: &Ctx) -> Vec<ArgTy> {
    let mut bi = 0;
    cx.vars
      .iter()
      .map(|v| {
        if v.bound {
          let b = bi;
          bi += 1;
          ArgTy { sort: v.sort, bound: true, deps: 1u64 << b }
        } else {
          ArgTy { sort: v.sort, bound: false, deps: 0 }
        }
      })
      .collect()
  }

  /// `def name (vars): sort = value`, with `value` built in `cx`.
  pub fn add_def(&mut self, name: &str, cx: &mut Ctx, value: E, local: bool) -> KResult<u32> {
    if self.has_term(name) {
      return kerr(format!("{name} is already defined"));
    }
    let (tmpl, dummies) = cx.to_tmpl(value);
    let mut u = vec![];
    encode_tmpl(&mut u, &tmpl, cx.vars.len() as u32, &mut HashMap::new());
    u.push(0);
    let args = Env::args_of(cx);
    let ret = ArgTy { sort: cx.sort(value), bound: false, deps: 0 };
    let body = self.emit(cx, Emit::Def(value))?;
    let mm0 = (!local).then(|| format!("def {name}{}: {} =\n  $ {} $;", self.binders(cx, &dummies), self.sort_names[ret.sort as usize], self.show_mm0(cx, value, true, &dummies)));
    let mut table_data = vec![];
    for a in args.iter().chain(std::iter::once(&ret)) {
      table_data.extend_from_slice(&a.encode().to_le_bytes());
    }
    table_data.extend_from_slice(&u);
    let dsorts = dummies.iter().map(|d| d.1).collect();
    let id = self.terms.len() as u32;
    self.terms.push(Term { name: name.into(), args, ret, def: Some((tmpl, dsorts)), var_names: cx.vars.iter().map(|v| v.name.clone()).collect() });
    self.term_ids.insert(name.into(), id);
    self.new.push(Stmt { cmd: if local { cmd::STMT_LOCAL_DEF } else { cmd::STMT_DEF }, entry: (false, id), table_data, body, mm0 });
    Ok(id)
  }

  /// `term name (a1 .. an: sort): sort`, with no definition.
  pub fn add_term(&mut self, name: &str, n: usize, sort: u8) -> KResult<u32> {
    if self.has_term(name) {
      return kerr(format!("{name} is already defined"));
    }
    let a = ArgTy { sort, bound: false, deps: 0 };
    let args = vec![a; n];
    let s = &self.sort_names[sort as usize];
    let binders = if n > 0 { format!(" ({}: {s})", (1..=n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" ")) } else { String::new() };
    let mut table_data = vec![];
    for x in args.iter().chain(std::iter::once(&a)) {
      table_data.extend_from_slice(&x.encode().to_le_bytes());
    }
    let id = self.terms.len() as u32;
    self.terms.push(Term { name: name.into(), args, ret: a, def: None, var_names: (1..=n).map(|i| format!("a{i}")).collect() });
    self.term_ids.insert(name.into(), id);
    self.new.push(Stmt { cmd: cmd::STMT_TERM, entry: (false, id), table_data, body: vec![], mm0: Some(format!("term {name}{binders}: {s};")) });
    Ok(id)
  }

  /// `theorem name (vars) (hyps): concl` without a proof: a statement the
  /// suggestion checker assumes for one trial (`suggest.rs`), on a session
  /// that is rolled back after it. It adds no statement to the proof
  /// (`new`), so nothing that uses it can reach mm0-c; a theorem proved from
  /// it in the trial is rolled back with it.
  pub fn add_assumed(&mut self, name: &str, cx: &Ctx, concl: E) -> KResult<u32> {
    if self.has_thm(name) {
      return kerr(format!("{name} already exists"));
    }
    let tmpl = |e: E| -> KResult<Tmpl> {
      let (t, d) = cx.to_tmpl(e);
      if !d.is_empty() {
        return kerr(format!("{name}: the statement has dummy variables"));
      }
      Ok(t)
    };
    let concl_t = tmpl(concl)?;
    let hyps_t = cx.hyps.iter().map(|&h| tmpl(h)).collect::<KResult<Vec<_>>>()?;
    let id = self.thms.len() as u32;
    self.thms.push(Thm { name: name.into(), args: Env::args_of(cx), hyps: hyps_t, concl: concl_t, var_names: cx.vars.iter().map(|v| v.name.clone()).collect() });
    self.thm_ids.insert(name.into(), id);
    Ok(id)
  }

  /// `theorem name (vars) (hyps): concl`, with proof `pf` built in `cx`.
  pub fn add_thm(&mut self, name: &str, cx: &mut Ctx, pf: P, local: bool) -> KResult<u32> {
    if self.has_thm(name) {
      return kerr(format!("{name} already exists"));
    }
    let concl = cx.concl(pf);
    let mut u = vec![];
    let enc = |u: &mut Vec<u8>, cx: &Ctx, e: E| -> KResult<Tmpl> {
      let (t, d) = cx.to_tmpl(e);
      if !d.is_empty() {
        return kerr(format!("{name}: the statement has dummy variables"));
      }
      encode_tmpl(u, &t, cx.vars.len() as u32, &mut HashMap::new());
      Ok(t)
    };
    let concl_t = enc(&mut u, cx, concl)?;
    let mut hyps_t = vec![];
    for i in (0..cx.hyps.len()).rev() {
      write_cmd(&mut u, cmd::UNIFY_HYP, 0).unwrap();
      hyps_t.push(enc(&mut u, cx, cx.hyps[i])?);
    }
    hyps_t.reverse();
    u.push(0);
    let args = Env::args_of(cx);
    let (mut body, mut n) = self.emit_n(cx, Emit::Thm(pf))?;
    // (mm0-c checks a theorem in a heap of HEAP_LIMIT entries: a larger proof
    // has its large parts proved first, as local lemmas over the same variables)
    let mut chunk = HEAP_LIMIT / 3;
    let mut parts = 0;
    while n as usize > HEAP_LIMIT && chunk > 500 {
      let pf2 = self.split_proof(name, cx, pf, chunk, &mut parts)?;
      (body, n) = self.emit_n(cx, Emit::Thm(pf2))?;
      chunk /= 2;
    }
    let mm0 = (!local).then(|| {
      let hyps: String = cx.hyps.iter().enumerate().map(|(i, &h)| format!(" (h{}: $ {} $)", i + 1, self.show_mm0(cx, h, true, &[]))).collect();
      format!("theorem {name}{}{hyps}:\n  $ {} $;", self.binders(cx, &[]), self.show_mm0(cx, concl, true, &[]))
    });
    let mut table_data = vec![];
    for a in &args {
      table_data.extend_from_slice(&a.encode().to_le_bytes());
    }
    table_data.extend_from_slice(&u);
    let id = self.thms.len() as u32;
    self.thms.push(Thm { name: name.into(), args, hyps: hyps_t, concl: concl_t, var_names: cx.vars.iter().map(|v| v.name.clone()).collect() });
    self.thm_ids.insert(name.into(), id);
    self.new.push(Stmt { cmd: if local { cmd::STMT_LOCAL_THM } else { cmd::STMT_THM }, entry: (true, id), table_data, body, mm0 });
    Ok(id)
  }

  /// `pf` with each subproof larger than `chunk` (by an estimate that counts
  /// shared parts again) whose statement mentions no dummy variable replaced
  /// by a local lemma proving it, over the theorem's variables and hypotheses.
  fn split_proof(&mut self, name: &str, cx: &mut Ctx, pf: P, chunk: usize, parts: &mut usize) -> KResult<P> {
    fn esize(cx: &Ctx, e: E, memo: &mut HashMap<E, usize>) -> usize {
      if let Some(&n) = memo.get(&e) {
        return n;
      }
      let n = match cx.node(e) {
        Node::App(_, xs) => xs.iter().fold(1usize, |a, &x| a.saturating_add(esize(cx, x, memo))).min(SIZE_CAP),
        _ => 1,
      };
      memo.insert(e, n);
      n
    }
    fn psize(cx: &Ctx, p: P, memo: &mut HashMap<P, usize>, em: &mut HashMap<E, usize>) -> usize {
      if let Some(&n) = memo.get(&p) {
        return n;
      }
      let n = match cx.pnode(p).clone() {
        PNode::Thm { hyps, subst, concl, .. } => {
          let mut n = 1usize.saturating_add(esize(cx, concl, em));
          for &s in subst.iter() {
            n = n.saturating_add(esize(cx, s, em));
          }
          for &q in hyps.iter() {
            n = n.saturating_add(psize(cx, q, memo, em));
          }
          n.min(SIZE_CAP)
        }
        PNode::Conv { concl, p: q } => 1usize.saturating_add(esize(cx, concl, em)).saturating_add(psize(cx, q, memo, em)).min(SIZE_CAP),
        PNode::Hyp(_) => 1,
      };
      memo.insert(p, n);
      n
    }
    let mut memo = HashMap::new();
    let mut em = HashMap::new();
    let mut done: HashMap<P, P> = HashMap::new();
    #[allow(clippy::too_many_arguments)]
    fn shrink(env: &mut Env, name: &str, cx: &mut Ctx, p: P, chunk: usize, parts: &mut usize, memo: &mut HashMap<P, usize>, em: &mut HashMap<E, usize>, done: &mut HashMap<P, P>, top: bool) -> KResult<P> {
      if let Some(&q) = done.get(&p) {
        return Ok(q);
      }
      if psize(cx, p, memo, em) <= chunk {
        return Ok(p);
      }
      let concl = cx.concl(p);
      let extractable = !top && !matches!(cx.pnode(p), PNode::Hyp(_)) && cx.to_tmpl(concl).1.is_empty();
      let r = if extractable {
        *parts += 1;
        let lname = format!("{name}_part{parts}");
        let id = env.add_thm(&lname, cx, p, true)?;
        let subst: Vec<E> = (0..cx.vars.len()).map(|i| cx.var(i)).collect();
        let hyps: Vec<P> = (0..cx.hyps.len()).map(|i| cx.hyp_proof(i)).collect();
        cx.add_proof(PNode::Thm { thm: id, subst: subst.into(), hyps: hyps.into(), concl })
      } else {
        match cx.pnode(p).clone() {
          PNode::Thm { thm, subst, hyps, concl } => {
            let mut hs = vec![];
            for &q in hyps.iter() {
              hs.push(shrink(env, name, cx, q, chunk, parts, memo, em, done, false)?);
            }
            if hs.iter().zip(hyps.iter()).all(|(a, b)| a == b) {
              p
            } else {
              cx.add_proof(PNode::Thm { thm, subst, hyps: hs.into(), concl })
            }
          }
          PNode::Conv { concl, p: q } => {
            let q2 = shrink(env, name, cx, q, chunk, parts, memo, em, done, false)?;
            if q2 == q { p } else { cx.add_proof(PNode::Conv { concl, p: q2 }) }
          }
          PNode::Hyp(_) => p,
        }
      };
      done.insert(p, r);
      Ok(r)
    }
    shrink(self, name, cx, pf, chunk, parts, &mut memo, &mut em, &mut done, true)
  }

  fn show_mm0(&self, cx: &Ctx, e: E, top: bool, dummies: &[(u32, u8)]) -> String {
    match cx.node(e) {
      Node::Var(i) => cx.vars[*i as usize].name.clone(),
      Node::Dummy(i, _) => format!(".d{}", dummies.iter().position(|d| d.0 == *i).unwrap_or(0)).trim_start_matches('.').to_string(),
      Node::App(t, args) => {
        let name = &self.terms[*t as usize].name;
        if args.is_empty() {
          return name.clone();
        }
        let parts: Vec<String> = args.iter().map(|&a| self.show_mm0(cx, a, false, dummies)).collect();
        let s = format!("{name} {}", parts.join(" "));
        if top { s } else { format!("({s})") }
      }
    }
  }

  /// The new statements `from..to` (by the third length of a [`Env::snapshot`]).
  pub fn stmts(&self, from: usize, to: usize) -> Vec<StmtInfo<'_>> {
    self.new[from.min(self.new.len())..to.min(self.new.len())].iter().map(|st| {
      let (thm, id) = st.entry;
      let name = if thm { self.thms[id as usize].name.as_str() } else { self.terms[id as usize].name.as_str() };
      StmtInfo { name, thm, id, local: st.cmd & cmd::STMT_LOCAL != 0, mm0: st.mm0.as_deref(), body: &st.body }
    }).collect()
  }

  /// The number of new statements.
  pub fn stmt_count(&self) -> usize { self.new.len() }

  /// The `.mm0` text: the base theory and the new public statements.
  pub fn mm0_text(&self) -> String {
    let mut s = String::from(BASE_MM0);
    s.push('\n');
    let parts: Vec<&str> = self.new.iter().filter_map(|st| st.mm0.as_deref()).collect();
    s.push_str(&parts.join("\n\n"));
    s.push('\n');
    s
  }

  /// The MMB file: the base theory's tables and proofs, then the new statements.
  pub fn mmb_bytes(&self) -> Vec<u8> {
    let f = BasicMmbFile::parse(self.base.bytes()).expect("base mmb");
    let buf = self.base.bytes();
    // term and theorem tables: base entries keep their data, re-based
    let mut term_thm = vec![];
    let mut term_ptrs = vec![];
    for i in 0..self.base_terms {
      let t = f.term(TermId(i as u32)).unwrap();
      let start = f.terms[i].p_args.get() as usize;
      let end = t.unify().after_end().unwrap();
      while term_thm.len() % 8 != 0 {
        term_thm.push(0);
      }
      term_ptrs.push((term_thm.len(), f.terms[i].sort, t.args().len()));
      term_thm.extend_from_slice(&buf[start..end]);
    }
    let mut thm_ptrs = vec![];
    for i in 0..self.base_thms {
      let t = f.thm(ThmId(i as u32)).unwrap();
      let start = f.thms[i].p_args.get() as usize;
      let end = t.unify().after_end().unwrap();
      while term_thm.len() % 8 != 0 {
        term_thm.push(0);
      }
      thm_ptrs.push((term_thm.len(), t.args().len()));
      term_thm.extend_from_slice(&buf[start..end]);
    }
    // the proof stream: the base's (without its end), then the new statements
    let p_start = f.header.p_proof.get() as usize;
    let p_end = f.proof().after_end().unwrap();
    let mut proof = buf[p_start..p_end].to_vec();
    if proof.last() == Some(&0) {
      proof.pop();
    }
    let mut new_names: Vec<(bool, u32, usize)> = vec![]; // (is_thm, id, offset of its statement in the proof stream)
    for st in &self.new {
      let at = proof.len();
      // pad term/theorem data to 8 bytes (args arrays are u64s)
      while term_thm.len() % 8 != 0 {
        term_thm.push(0);
      }
      if st.entry.0 {
        thm_ptrs.push((term_thm.len(), self.thms[st.entry.1 as usize].args.len()));
      } else {
        let t = &self.terms[st.entry.1 as usize];
        term_ptrs.push((term_thm.len(), t.ret.sort | if t.def.is_some() { 0x80 } else { 0 }, t.args.len()));
      }
      term_thm.extend_from_slice(&st.table_data);
      write_cmd_bytes(&mut proof, st.cmd, &st.body).unwrap();
      new_names.push((st.entry.0, st.entry.1, at));
    }
    proof.push(0);

    // names: the base's, then the new ones
    let mut names_buf: Vec<u8> = vec![];
    let push_name = |buf: &mut Vec<u8>, s: &str| -> usize {
      let n = buf.len();
      buf.extend_from_slice(s.as_bytes());
      buf.push(0);
      n
    };
    let base_off = |e: Option<mm0b_parser::NameEntryRef<'_>>| e.and_then(|e| (e.p_proof.get() as usize).checked_sub(p_start).filter(|_| e.p_proof.get() != 0));
    let mut sort_names = vec![];
    for i in 0..self.sort_names.len() {
      let e = f.sort_index(SortId(i as u8));
      sort_names.push((base_off(e), push_name(&mut names_buf, &self.sort_names[i])));
    }
    let mut term_names = vec![];
    for i in 0..self.base_terms {
      term_names.push((base_off(f.term_index(TermId(i as u32))), push_name(&mut names_buf, &self.terms[i].name)));
    }
    let mut thm_names = vec![];
    for i in 0..self.base_thms {
      thm_names.push((base_off(f.thm_index(ThmId(i as u32))), push_name(&mut names_buf, &self.thms[i].name)));
    }
    for (is_thm, id, at) in &new_names {
      if *is_thm {
        thm_names.push((Some(*at), push_name(&mut names_buf, &self.thms[*id as usize].name)));
      } else {
        term_names.push((Some(*at), push_name(&mut names_buf, &self.terms[*id as usize].name)));
      }
    }

    // layout
    let num_sorts = self.sort_names.len();
    let num_terms = term_ptrs.len();
    let num_thms = thm_ptrs.len();
    let header = 40;
    let p_terms = (header + num_sorts).next_multiple_of(8);
    let p_thms = p_terms + num_terms * 8;
    let p_term_thm = p_thms + num_thms * 8;
    let p_proof = p_term_thm + term_thm.len();
    let p_index = (p_proof + proof.len()).next_multiple_of(8);

    let mut w: Vec<u8> = Vec::with_capacity(p_index + names_buf.len() + 64);
    w.extend_from_slice(&cmd::MM0B_MAGIC);
    w.extend_from_slice(&[cmd::MM0B_VERSION, num_sorts as u8, 0, 0]);
    w.extend_from_slice(&(num_terms as u32).to_le_bytes());
    w.extend_from_slice(&(num_thms as u32).to_le_bytes());
    w.extend_from_slice(&(p_terms as u32).to_le_bytes());
    w.extend_from_slice(&(p_thms as u32).to_le_bytes());
    w.extend_from_slice(&(p_proof as u32).to_le_bytes());
    w.extend_from_slice(&0u32.to_le_bytes());
    w.extend_from_slice(&(p_index as u64).to_le_bytes());
    w.extend_from_slice(&self.sort_data);
    w.resize(p_terms, 0);
    for (off, sort, nargs) in &term_ptrs {
      w.extend_from_slice(&(*nargs as u16).to_le_bytes());
      w.push(*sort);
      w.push(0);
      w.extend_from_slice(&((p_term_thm + off) as u32).to_le_bytes());
    }
    for (off, nargs) in &thm_ptrs {
      w.extend_from_slice(&(*nargs as u16).to_le_bytes());
      w.extend_from_slice(&[0, 0]);
      w.extend_from_slice(&((p_term_thm + off) as u32).to_le_bytes());
    }
    w.extend_from_slice(&term_thm);
    w.extend_from_slice(&proof);
    w.resize(p_index, 0);
    // index: one table, of names
    let p_names_buf = p_index + 8 + 16;
    let p_names = p_names_buf + names_buf.len();
    w.extend_from_slice(&1u64.to_le_bytes());
    w.extend_from_slice(b"Name");
    w.extend_from_slice(&0u32.to_le_bytes());
    w.extend_from_slice(&(p_names as u64).to_le_bytes());
    w.extend_from_slice(&names_buf);
    for list in [&sort_names, &term_names, &thm_names] {
      for (decl, name) in list.iter() {
        w.extend_from_slice(&decl.map_or(0, |d| (p_proof + d) as u64).to_le_bytes());
        w.extend_from_slice(&((p_names_buf + name) as u64).to_le_bytes());
      }
    }
    w
  }
}

fn names_of(v: Option<mm0b_parser::VarListRef<'_>>, n: usize) -> Vec<String> {
  match v {
    Some(v) => (0..n).map(|i| v.get_opt(i).unwrap_or("?").to_string()).collect(),
    None => (0..n).map(|i| format!("v{i}")).collect(),
  }
}

enum Emit {
  Def(E),
  Thm(P),
}

struct Emitter {
  w: Vec<u8>,
  heap_e: HashMap<E, u32>,
  heap_p: HashMap<P, u32>,
  next: u32,
}

impl Emitter {
  fn expr(&mut self, env: &Env, cx: &mut Ctx, e: E) -> KResult<()> {
    if let Some(&h) = self.heap_e.get(&e) {
      write_cmd(&mut self.w, cmd::PROOF_REF, h).unwrap();
      return Ok(());
    }
    match cx.node(e).clone() {
      Node::Dummy(_, s) => {
        write_cmd(&mut self.w, cmd::PROOF_DUMMY, u32::from(s)).unwrap();
        self.heap_e.insert(e, self.next);
        self.next += 1;
      }
      Node::Var(_) => return kerr("variable not on the heap"),
      Node::App(t, args) => {
        for &a in args.iter() {
          self.expr(env, cx, a)?;
        }
        write_cmd(&mut self.w, cmd::PROOF_TERM_SAVE, t).unwrap();
        self.heap_e.insert(e, self.next);
        self.next += 1;
      }
    }
    Ok(())
  }

  /// The conversion obligation `a =?= b` is on the stack.
  fn conv(&mut self, env: &Env, cx: &mut Ctx, a: E, b: E, fuel: &mut u32) -> KResult<()> {
    if *fuel == 0 {
      return kerr("conversion too deep");
    }
    *fuel -= 1;
    if a == b {
      write_cmd(&mut self.w, cmd::PROOF_REFL, 0).unwrap();
      return Ok(());
    }
    let (na, nb) = (cx.node(a).clone(), cx.node(b).clone());
    let is_def = |n: &Node| matches!(n, Node::App(t, _) if env.terms[*t as usize].def.is_some());
    if let (Node::App(ta, aa), Node::App(tb, ba)) = (&na, &nb) {
      if ta == tb && aa.iter().zip(ba.iter()).all(|(&x, &y)| convertible(env, cx, x, y)) {
        write_cmd(&mut self.w, cmd::PROOF_CONG, 0).unwrap();
        for (&x, &y) in aa.iter().zip(ba.iter()) {
          self.conv(env, cx, x, y, fuel)?;
        }
        return Ok(());
      }
    }
    if is_def(&na) {
      let u = env.unfold(cx, a, Some(b))?;
      self.expr(env, cx, u)?;
      write_cmd(&mut self.w, cmd::PROOF_UNFOLD, 0).unwrap();
      return self.conv(env, cx, u, b, fuel);
    }
    if is_def(&nb) {
      write_cmd(&mut self.w, cmd::PROOF_SYMM, 0).unwrap();
      return self.conv(env, cx, b, a, fuel);
    }
    kerr(format!("not convertible:\n  {}\n  {}", env.show(cx, a), env.show(cx, b)))
  }

  fn proof(&mut self, env: &Env, cx: &mut Ctx, p: P) -> KResult<()> {
    if let Some(&h) = self.heap_p.get(&p) {
      write_cmd(&mut self.w, cmd::PROOF_REF, h).unwrap();
      return Ok(());
    }
    match cx.pnode(p).clone() {
      PNode::Thm { thm, subst, hyps, concl } => {
        for &q in hyps.iter() {
          self.proof(env, cx, q)?;
        }
        for &s in subst.iter() {
          self.expr(env, cx, s)?;
        }
        self.expr(env, cx, concl)?;
        write_cmd(&mut self.w, cmd::PROOF_THM_SAVE, thm).unwrap();
        self.heap_p.insert(p, self.next);
        self.next += 1;
      }
      PNode::Conv { concl, p: q } => {
        self.expr(env, cx, concl)?;
        self.proof(env, cx, q)?;
        write_cmd(&mut self.w, cmd::PROOF_CONV, 0).unwrap();
        let c = cx.concl(q);
        self.conv(env, cx, concl, c, &mut 100_000)?;
      }
      PNode::Hyp(_) => return kerr("hypothesis not on the heap"),
    }
    Ok(())
  }
}

/// Could `a` and `b` be convertible by unfolding definitions? (to choose `Cong`)
fn convertible(env: &Env, cx: &Ctx, a: E, b: E) -> bool {
  if a == b {
    return true;
  }
  let is_def = |t: u32| env.terms[t as usize].def.is_some();
  match (cx.node(a), cx.node(b)) {
    (Node::App(ta, aa), Node::App(tb, ba)) => {
      if ta == tb {
        aa.iter().zip(ba.iter()).all(|(&x, &y)| convertible(env, cx, x, y))
      } else {
        is_def(*ta) || is_def(*tb)
      }
    }
    (Node::App(t, _), _) | (_, Node::App(t, _)) => is_def(*t),
    _ => false,
  }
}

// ---------------------------------------------------------------------------
// declaration contexts

/// An expression of a [`Ctx`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct E(u32);

/// A proof of a [`Ctx`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct P(u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
  Var(u32),
  Dummy(u32, u8),
  App(u32, Rc<[E]>),
}

#[derive(Clone, Debug)]
pub enum PNode {
  Thm { thm: u32, subst: Rc<[E]>, hyps: Rc<[P]>, concl: E },
  Conv { concl: E, p: P },
  Hyp(u32),
}

#[derive(Clone, Debug)]
pub struct VarInfo {
  pub name: String,
  pub sort: u8,
  pub bound: bool,
}

/// A declaration context: its variables and hypotheses, and the
/// expressions and proofs built in it.
pub struct Ctx {
  pub vars: Vec<VarInfo>,
  nodes: Vec<(Node, u8, bool)>,
  cons: HashMap<Node, E>,
  ndummies: u32,
  pub hyps: Vec<E>,
  proofs: Vec<(PNode, E)>,
  /// A number unique to this context (expressions are numbered per context).
  pub id: u64,
  /// The dummies [`Ctx::filler`] gives, by argument position and sort.
  fillers: HashMap<(usize, u8), E>,
  /// The dummies [`Env::unfold`] gives a definition's dummies, by term and index.
  def_dummies: HashMap<(u32, usize), E>,
}

static CTX_IDS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// The next context id. Caches are keyed by context ids, so the incremental
/// checker (`gate::Stepper`) saves it in a mark and sets it back on rollback.
pub fn next_ctx_id() -> u64 { CTX_IDS.load(std::sync::atomic::Ordering::Relaxed) }
pub fn set_next_ctx_id(n: u64) { CTX_IDS.store(n, std::sync::atomic::Ordering::Relaxed) }

impl Ctx {
  pub fn new(env: &Env, vars: Vec<VarInfo>) -> Ctx {
    let id = CTX_IDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut cx = Ctx { vars: vec![], nodes: vec![], cons: HashMap::new(), ndummies: 0, hyps: vec![], proofs: vec![], id, fillers: HashMap::new(), def_dummies: HashMap::new() };
    let _ = env;
    for (i, v) in vars.iter().enumerate() {
      let n = Node::Var(i as u32);
      cx.nodes.push((n.clone(), v.sort, v.bound));
      cx.cons.insert(n, E(i as u32));
    }
    cx.vars = vars;
    cx
  }

  pub fn var(&self, i: usize) -> E { E(i as u32) }
  pub fn var_named(&self, name: &str) -> Option<E> { self.vars.iter().position(|v| v.name == name).map(|i| E(i as u32)) }
  pub fn node(&self, e: E) -> &Node { &self.nodes[e.0 as usize].0 }
  pub fn sort(&self, e: E) -> u8 { self.nodes[e.0 as usize].1 }
  pub fn is_bound(&self, e: E) -> bool { self.nodes[e.0 as usize].2 }
  pub fn pnode(&self, p: P) -> &PNode { &self.proofs[p.0 as usize].0 }
  pub fn concl(&self, p: P) -> E { self.proofs[p.0 as usize].1 }

  /// A hypothesis of the declaration, with its proof.
  pub fn add_hyp(&mut self, h: E) -> P {
    let i = self.hyps.len() as u32;
    self.hyps.push(h);
    self.add_proof(PNode::Hyp(i))
  }
  fn hyp_proof(&self, i: usize) -> P {
    P(self.proofs.iter().position(|(n, _)| matches!(n, PNode::Hyp(j) if *j as usize == i)).expect("hypothesis proof") as u32)
  }

  fn add_proof(&mut self, n: PNode) -> P {
    let concl = match &n {
      PNode::Thm { concl, .. } | PNode::Conv { concl, .. } => *concl,
      PNode::Hyp(i) => self.hyps[*i as usize],
    };
    self.proofs.push((n, concl));
    P(self.proofs.len() as u32 - 1)
  }

  pub fn dummy(&mut self, sort: u8) -> E {
    let n = Node::Dummy(self.ndummies, sort);
    self.ndummies += 1;
    self.nodes.push((n.clone(), sort, true));
    let e = E(self.nodes.len() as u32 - 1);
    self.cons.insert(n, e);
    e
  }

  /// The dummy for dummy `i` of definition `t` when it is unfolded: one per
  /// definition and index in this context.
  pub fn def_dummy(&mut self, t: u32, i: usize, sort: u8) -> E {
    if let Some(&e) = self.def_dummies.get(&(t, i)) {
      return e;
    }
    let e = self.dummy(sort);
    self.def_dummies.insert((t, i), e);
    e
  }

  /// Whether `x` occurs in `e`.
  pub fn mentions(&self, e: E, x: E) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
      if e == x {
        return true;
      }
      if let Node::App(_, args) = self.node(e) {
        todo.extend(args.iter().copied().filter(|&a| seen.insert(a)));
      }
    }
    false
  }

  /// The dummy that fills a theorem's bound argument at position `k` where
  /// matching leaves it open (as the binder `w` of a theorem's function
  /// terms): one per position and sort in this context, shared by every such
  /// use. (A fresh one per use costs a bound variable of the proof each time,
  /// and mm0-c allows 55 in a theorem's proof.)
  pub fn filler(&mut self, k: usize, sort: u8) -> E {
    if let Some(&e) = self.fillers.get(&(k, sort)) {
      return e;
    }
    let e = self.dummy(sort);
    self.fillers.insert((k, sort), e);
    e
  }

  /// The dummy that fills a theorem's binder of function terms at nesting
  /// depth `d` (its `w`, `w1` ..) where a use leaves it open: one per depth
  /// in this context, for every theorem, so that a def's equation, its
  /// measure's obligations and the rules about it build the same function
  /// terms.
  pub fn lam_filler(&mut self, d: usize, sort: u8) -> E { self.filler(usize::MAX - d, sort) }

  /// `(t args...)`, checking sorts and bound-variable arguments.
  pub fn app(&mut self, env: &Env, t: u32, args: &[E]) -> KResult<E> {
    let term = &env.terms[t as usize];
    if args.len() != term.args.len() {
      return kerr(format!("{}: expected {} args, got {}", term.name, term.args.len(), args.len()));
    }
    for (i, (&a, ta)) in args.iter().zip(&term.args).enumerate() {
      if self.sort(a) != ta.sort {
        return kerr(format!("{}: argument {} has the wrong sort", term.name, i + 1));
      }
      if ta.bound && !self.is_bound(a) {
        return kerr(format!("{}: argument {} must be a bound variable", term.name, i + 1));
      }
    }
    let n = Node::App(t, args.into());
    if let Some(&e) = self.cons.get(&n) {
      return Ok(e);
    }
    self.nodes.push((n.clone(), term.ret.sort, false));
    let e = E(self.nodes.len() as u32 - 1);
    self.cons.insert(n, e);
    Ok(e)
  }

  /// The same, by term name.
  pub fn app_n(&mut self, env: &Env, name: &str, args: &[E]) -> KResult<E> { self.app(env, env.term_id(name), args) }

  /// Instantiate a template.
  pub fn inst(&mut self, env: &Env, t: &Tmpl, subst: &[E], dsubst: &[E]) -> KResult<E> {
    match t {
      Tmpl::Var(v) => subst.get(*v as usize).copied().ok_or_else(|| KernelError("unbound template variable".into())),
      Tmpl::Dummy(d, _) => dsubst.get(*d as usize).copied().ok_or_else(|| KernelError("unbound dummy".into())),
      Tmpl::App(id, args) => {
        let mut out = Vec::with_capacity(args.len());
        for a in args.iter() {
          out.push(self.inst(env, a, subst, dsubst)?);
        }
        self.app(env, *id, &out)
      }
    }
  }

  /// First-order matching of a template against an expression.
  pub fn match_tmpl(&self, t: &Tmpl, e: E, subst: &mut [Option<E>]) -> bool { self.match_tmpl_d(t, e, subst, &mut []) }

  pub fn match_tmpl_d(&self, t: &Tmpl, e: E, subst: &mut [Option<E>], dsubst: &mut [Option<E>]) -> bool {
    match t {
      Tmpl::Var(v) => match subst[*v as usize] {
        Some(x) => x == e,
        None => {
          subst[*v as usize] = Some(e);
          true
        }
      },
      Tmpl::Dummy(d, s) => {
        let Some(slot) = dsubst.get_mut(*d as usize) else { return false };
        match slot {
          Some(x) => *x == e,
          None => {
            if !self.is_bound(e) || self.sort(e) != *s {
              return false;
            }
            *slot = Some(e);
            true
          }
        }
      }
      Tmpl::App(id, args) => match self.node(e) {
        Node::App(t2, eargs) if t2 == id => {
          let eargs = eargs.clone();
          args.iter().zip(eargs.iter()).all(|(a, &x)| self.match_tmpl_d(a, x, subst, dsubst))
        }
        _ => false,
      },
    }
  }

  /// An expression as a template over the variables, with its dummies (index, sort) in order.
  fn to_tmpl(&self, e: E) -> (Tmpl, Vec<(u32, u8)>) {
    let mut dummies: Vec<(u32, u8)> = vec![];
    fn go(cx: &Ctx, e: E, dummies: &mut Vec<(u32, u8)>) -> Tmpl {
      match cx.node(e) {
        Node::Var(i) => Tmpl::Var(*i),
        Node::Dummy(i, s) => {
          let k = match dummies.iter().position(|d| d.0 == *i) {
            Some(k) => k,
            None => {
              dummies.push((*i, *s));
              dummies.len() - 1
            }
          };
          Tmpl::Dummy(k as u32, *s)
        }
        Node::App(t, args) => Tmpl::App(*t, args.iter().map(|&a| go(cx, a, dummies)).collect()),
      }
    }
    let t = go(self, e, &mut dummies);
    (t, dummies)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn base_loads() {
    let env = Env::base().unwrap();
    assert!(env.has_thm("ax_mp"));
    assert!(env.has_term("holds"));
    assert!(env.terms[env.term_id("holds") as usize].def.is_some());
    let mp = &env.thms[env.thm_id("ax_mp") as usize];
    assert_eq!(mp.hyps.len(), 2);
    assert_eq!(mp.var_names[..2], ["a".to_string(), "b".to_string()]);
  }

  /// Two small theorems, one needing a definition unfolded, checked by mm0-c.
  #[test]
  fn mm0c_accepts_new_theorems() {
    let mut env = Env::base().unwrap();
    let wff = env.sort_id("wff");
    let obj = env.sort_id("obj");
    // theorem t_id (a: wff): $ a -> a $
    let mut cx = Ctx::new(&env, vec![VarInfo { name: "a".into(), sort: wff, bound: false }]);
    let a = cx.var(0);
    let p = env.use_thm(&mut cx, "id", &[], &[("a", a)], None).unwrap();
    env.add_thm("t_id", &mut cx, p, false).unwrap();
    // theorem t_holds (x: obj): $ holds x -> x != NIL $, by id and unfolding holds
    let mut cx = Ctx::new(&env, vec![VarInfo { name: "x".into(), sort: obj, bound: false }]);
    let x = cx.var(0);
    let hx = cx.app_n(&env, "holds", &[x]).unwrap();
    let nil = cx.app_n(&env, "NIL", &[]).unwrap();
    let ne = cx.app_n(&env, "ne", &[x, nil]).unwrap();
    let target = cx.app_n(&env, "im", &[hx, ne]).unwrap();
    let p = env.use_thm(&mut cx, "id", &[], &[("a", hx)], None).unwrap();
    let p = env.conv(&mut cx, target, p);
    env.add_thm("t_holds", &mut cx, p, false).unwrap();
    let dir = std::env::temp_dir().join(format!("provable-kernel-test-{}", std::process::id()));
    let v = crate::verify::check(&env.mmb_bytes(), &env.mm0_text(), &dir).unwrap();
    assert!(v.ok, "mm0-c rejected: {}", v.output);
    // the check is not vacuous: the same proofs against a different statement fail
    let lie = env.mm0_text().replace("theorem t_id (a: wff):\n  $ im a a $;", "theorem t_id (a: wff):\n  $ im a (im a a) $;");
    assert_ne!(lie, env.mm0_text());
    let v = crate::verify::check(&env.mmb_bytes(), &lie, &dir).unwrap();
    assert!(!v.ok, "mm0-c accepted a wrong statement");
    // and a false statement is rejected
    let mut env2 = Env::base().unwrap();
    let mut cx = Ctx::new(&env2, vec![VarInfo { name: "a".into(), sort: wff, bound: false }, VarInfo { name: "b".into(), sort: wff, bound: false }]);
    let (a, b) = (cx.var(0), cx.var(1));
    let p = env2.use_thm(&mut cx, "id", &[], &[("a", a)], None).unwrap();
    let wrong = cx.app_n(&env2, "im", &[a, b]).unwrap();
    let p = cx.add_proof(PNode::Conv { concl: wrong, p });
    assert!(env2.add_thm("t_bad", &mut cx, p, false).is_err(), "the emitter checks conversions");
  }
}
