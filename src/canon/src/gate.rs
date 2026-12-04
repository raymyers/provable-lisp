//! `canon check`: test every item, check every proof, print the gate.

use crate::elab::{ItemKind, Param, Program};
use crate::eval::Closure;
use crate::kernel::Env;
use crate::logic::{Logic, LogicState};
use crate::proof::{Session, SessionState, Status};
use crate::prover::ProverState;
use crate::syntax::{show, CanonError, Sexp, Sym};
use crate::testing::{Options, Tester, TesterState};
use crate::types::subst;
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub struct GateResult {
  pub proven: bool,
  /// With `GateOptions::session`: the proof (`.mmb`) and its statements
  /// (`.mm0`), for a verifier the caller runs (the browser's mm0-c).
  pub session: Option<(Vec<u8>, String)>,
  /// With `GateOptions::steps`: each proved theorem's proof record (`steps.rs`).
  pub steps: Vec<(Sym, Sexp)>,
  /// With `GateOptions::mm0`: the item's MM0 view (`mm0view.rs`).
  pub mm0: Option<String>,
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
  /// Record each proved theorem's steps, for `GateResult::steps` (`--steps`).
  pub steps: bool,
  /// The MM0 view of this item, for `GateResult::mm0` (`--mm0 NAME`).
  pub mm0: Option<String>,
  /// `--suggest full`: after a theorem fails, check its suggestions
  /// (`suggest.rs`) within this budget, before its checkpoints are printed.
  pub suggest: Option<crate::suggest::Budget>,
}

/// How much of a proof the MM0 view renders.
pub const MM0_PROOF_CAP: usize = 24 * 1024;

pub fn gate(prog: &Program, file: usize, print: &mut dyn FnMut(&Sexp)) -> GateResult { gate_with(prog, file, &GateOptions::default(), print) }

pub fn gate_with(prog: &Program, file: usize, opts: &GateOptions, print: &mut dyn FnMut(&Sexp)) -> GateResult {
  if let Some(o) = &opts.only {
    let files = prog.closure(file);
    for n in o {
      if !prog.items.iter().any(|it| files.contains(&it.file) && &*it.name == n.as_str()) {
        let e = CanonError::new(n.as_str(), "E002", format!("--only {n}: no property, measure obligation or impl obligation of that name"));
        print(&e.to_sexp());
      }
    }
  }
  let mut st = Stepper::new(prog, file, opts.only.as_deref(), false, opts.steps);
  if let Some(b) = &opts.suggest {
    st.suggest_full(b.clone());
  }
  let mut steps = vec![];
  while let Some(o) = st.step(prog, print) {
    steps.extend(o.steps);
  }
  let (g, proven) = st.gate_line(prog);
  print(&g);
  let mm0 = opts.mm0.as_ref().map(|n| st.mm0_view(prog, n, MM0_PROOF_CAP).unwrap_or_else(|| format!("-- {n}: no checked form of that name")));
  let r = gate_end(prog, file, opts, print, &st, proven);
  GateResult { steps, mm0, ..r }
}

fn gate_end(prog: &Program, file: usize, opts: &GateOptions, print: &mut dyn FnMut(&Sexp), st: &Stepper, proven: bool) -> GateResult {
  if opts.only.is_some() {
    return GateResult { proven: false, ..Default::default() };
  }
  let env = st.env();
  if opts.session {
    return GateResult { proven, session: Some((env.mmb_bytes(), env.mm0_text())), ..Default::default() };
  }
  if !opts.verdict && opts.cert.is_none() {
    return GateResult { proven, ..Default::default() };
  }
  let mmb = env.mmb_bytes();
  let text = env.mm0_text();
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

// ---------------------------------------------------------------------------
// The stepping checker: one top-level form at a time, with a mark after each
// (docs/adr/0005-incremental-checking.md).

/// One step: the gate items of one top-level form (or, with `--only`, the
/// properties proved silently first, then each item asked for).
struct Unit {
  /// Indices into `Program::items`, and whether the item is proved silently.
  items: Vec<(usize, bool)>,
  /// The names its form defines.
  names: Vec<Sym>,
  /// The chained hash of the forms up to this one ([`units_of`]).
  hash: u64,
  /// Its form: the file and the form's index in it (a form in error is left out of the program, `Program::tolerant`).
  form: Option<(usize, usize)>,
}

/// Everything the checker grows besides the `Env`. Each part is an owned
/// struct, so a clone is a complete snapshot.
#[derive(Clone)]
struct Snap {
  logic: LogicState,
  prover: ProverState,
  session: SessionState,
  tester: TesterState,
  /// The gate's lines so far (the statuses of the items checked).
  lines: Vec<Sexp>,
}

/// The state before a unit: the hash of the forms before it, the `Env`'s
/// lengths (the proofs are not copied), the next context id, the rest cloned.
struct Mark {
  hash: u64,
  env: (usize, usize, usize),
  ctx: u64,
  snap: Snap,
}

struct Live {
  env: Env,
  /// The session's copy of the program (for terms written in hints).
  sprog: Program,
  snap: Snap,
}

/// What one step printed: the reports and errors, then the gate's status lines.
#[derive(Clone, Default)]
pub struct StepOutput {
  pub printed: Vec<Sexp>,
  pub status: Vec<Sexp>,
  /// The proof records of the theorems it proved (with recording on).
  pub steps: Vec<(Sym, Sexp)>,
}

/// The gate's per-item loop, one unit per call ([`Stepper::step`]). With
/// marks on (`incremental`), [`Stepper::update`] takes an edited program and
/// rolls back to the first form whose hash changed.
pub struct Stepper {
  units: Vec<Unit>,
  next: usize,
  live: Option<Live>,
  /// `marks[k]`: the state before unit `k` (`marks[0]`: the initial one).
  marks: Vec<Mark>,
  /// What each unit checked so far printed.
  outs: Vec<StepOutput>,
  incremental: bool,
  only: bool,
  file: usize,
  /// Record proof steps (`steps.rs`).
  record: bool,
  /// The `Env`'s lengths before and after each unit checked.
  ranges: Vec<((usize, usize, usize), (usize, usize, usize))>,
  /// `--suggest full`: verify a failed theorem's suggestions after its unit.
  full: Option<crate::suggest::Budget>,
}

/// An increment to the hash format, so that an old mark never matches.
const HASH_VERSION: u64 = 1;

fn hash_of(x: impl std::hash::Hash) -> u64 {
  use std::hash::Hasher;
  let mut h = std::collections::hash_map::DefaultHasher::new();
  x.hash(&mut h);
  h.finish()
}

/// The names a top-level form defines, or extends (a `defimpl` its interface).
fn defined_by(f: &Sexp, out: &mut Vec<Sym>) {
  let Some(l) = f.as_list() else { return };
  let name = |x: Option<&Sexp>| -> Option<Sym> {
    match x? {
      Sexp::Sym(s) => Some(s.clone()),
      Sexp::List(l) => l.first().and_then(Sexp::as_sym).map(Sym::from),
      _ => None,
    }
  };
  match f.head() {
    Some("mutual") => l[1..].iter().for_each(|m| defined_by(m, out)),
    Some("defun") | Some("defconstant") | Some("defthm") | Some("defalias") => out.extend(name(l.get(1))),
    Some("deftype") => {
      out.extend(name(l.get(1)));
      out.extend(l.iter().skip(2).filter_map(|c| name(Some(c))));
    }
    Some("definterface") => {
      let Some(i) = name(l.get(1)) else { return };
      for m in &l[2..] {
        let n = if m.head() == Some("defprop") { m.as_list().and_then(|ml| name(ml.get(1))) } else { name(Some(m)) };
        if let Some(n) = n {
          out.push(format!("{i}.{n}").into());
          out.push(n);
        }
      }
      out.push(i);
    }
    Some("defimpl") => {
      out.extend(name(l.get(1)));
      out.extend(name(l.get(2)));
    }
    _ => {}
  }
}

/// Every symbol of a form, and the parts of the dotted ones (`O.le`: `O`, `le`).
fn mentioned(f: &Sexp, out: &mut HashSet<Sym>) {
  match f {
    Sexp::Sym(s) => {
      if s.contains('.') {
        out.extend(s.split('.').map(Sym::from));
      }
      out.insert(s.clone());
    }
    Sexp::List(l) => l.iter().for_each(|x| mentioned(x, out)),
    _ => {}
  }
}

/// The units of a full check, each a top-level form of the files checked (in
/// load order), with its chained hash: of the hash before it and the form as
/// read and printed, so that comments and layout do not count. A form may
/// depend on later forms (docs/adr/0005-incremental-checking.md): a `:use` of
/// a later theorem (proved on demand), a hint's term naming a later def, an
/// impl defined later of an interface it is about (testing and `vacuous-risk`
/// look at every impl). Its hash then also covers the forms up to the last
/// one it may depend on (`reach`). The first hash (`marks[0]`) is of what the
/// whole program sets up front: whether it divides (`Prover::new` admits
/// division and remainder before the first item).
fn units_of(prog: &Program, file: usize) -> (u64, Vec<Unit>) {
  let closure = prog.closure(file);
  let mut fids: Vec<usize> = closure.iter().copied().filter(|&f| !prog.file(f).base).collect();
  fids.sort();
  let forms: Vec<(usize, usize, &Sexp)> = fids.iter().flat_map(|&f| prog.file(f).forms.iter().enumerate().map(move |(i, x)| (f, i, x))).collect();
  let n = forms.len();
  // the interface-generic names: a form mentioning one may depend on every impl
  let mut generic: HashSet<Sym> = prog.ifaces.keys().chain(prog.impls.keys()).cloned().collect();
  generic.extend(prog.props.values().filter(|p| p.params.iter().any(|q| matches!(q.ty, crate::types::Ty::Iface(..)))).map(|p| p.name.clone()));
  generic.extend(prog.defs.values().filter(|d| d.params.iter().any(|q| matches!(q.ty, crate::types::Ty::Iface(..)))).map(|d| d.name.clone()));
  let mut def_at: HashMap<Sym, Vec<usize>> = HashMap::new();
  let mut last_impl = None;
  for (k, (_, _, f)) in forms.iter().enumerate() {
    let mut d = vec![];
    defined_by(f, &mut d);
    for s in d {
      def_at.entry(s).or_default().push(k);
    }
    if f.head() == Some("defimpl") {
      last_impl = Some(k);
    }
  }
  let mut reach: Vec<usize> = (0..n).collect();
  for k in (0..n).rev() {
    let mut m = HashSet::new();
    mentioned(forms[k].2, &mut m);
    let mut r = k;
    for s in &m {
      for &j in def_at.get(s).into_iter().flatten() {
        if j > k {
          r = r.max(reach[j]);
        }
      }
    }
    if let Some(j) = last_impl.filter(|&j| j > k && m.iter().any(|s| generic.contains(s))) {
      r = r.max(reach[j]);
    }
    // (what the forms in between depend on, too)
    let mut j = k + 1;
    while j <= r {
      r = r.max(reach[j]);
      j += 1;
    }
    reach[k] = r;
  }
  // division and remainder anywhere (Prover::new)
  let mut ops = (false, false);
  let exprs = prog.defs.values().filter_map(|d| d.body.as_ref()).chain(prog.props.values().map(|q| &q.body)).chain(prog.ifaces.values().flat_map(|i| i.props.iter().map(|q| &q.body)));
  for e in exprs {
    crate::elab::walk(e, &mut |y| {
      if let crate::elab::ExprK::Prim { op, .. } = &y.k {
        match op {
          crate::elab::Prim::Div => ops.0 = true,
          crate::elab::Prim::Mod => ops.1 = true,
          _ => {}
        }
      }
    });
  }
  let seed = hash_of((HASH_VERSION, ops));
  let mut by_form: HashMap<(usize, usize), Vec<(usize, bool)>> = HashMap::new();
  for (i, it) in prog.items.iter().enumerate() {
    if closure.contains(&it.file) {
      by_form.entry((it.file, it.form)).or_default().push((i, false));
    }
  }
  let mut h = seed;
  let mut units = vec![];
  for (k, &(f, i, x)) in forms.iter().enumerate() {
    let ahead: Vec<String> = forms[k + 1..=reach[k]].iter().map(|(_, _, y)| show(y)).collect();
    h = hash_of((h, &prog.file(f).name, show(x), &ahead));
    let mut names = vec![];
    defined_by(x, &mut names);
    units.push(Unit { items: by_form.remove(&(f, i)).unwrap_or_default(), names, hash: h, form: Some((f, i)) });
  }
  (seed, units)
}

/// The units of `--only`: the properties before the last item asked for,
/// proved silently in one unit (as in the full check, so that the rules of
/// the theorems before it are there; their results are not printed), then
/// each item asked for.
fn only_units(prog: &Program, file: usize, only: &[String]) -> Vec<Unit> {
  let files = prog.closure(file);
  let wanted = |n: &Sym| only.iter().any(|x| x.as_str() == &**n);
  let mine: Vec<usize> = (0..prog.items.len()).filter(|&i| files.contains(&prog.items[i].file)).collect();
  let before = mine.iter().rposition(|&i| wanted(&prog.items[i].name) && prog.thms.contains_key(&prog.items[i].name)).unwrap_or(0);
  let mut units = vec![Unit { items: mine[..before].iter().filter(|&&i| !wanted(&prog.items[i].name)).map(|&i| (i, true)).collect(), names: vec![], hash: 0, form: None }];
  units.extend(mine.iter().filter(|&&i| wanted(&prog.items[i].name)).map(|&i| Unit { items: vec![(i, false)], names: vec![], hash: 0, form: None }));
  units
}

impl Stepper {
  /// A checker of `file` before its first item. `incremental`: keep a mark
  /// after each unit, for [`Stepper::update`].
  pub fn new(prog: &Program, file: usize, only: Option<&[String]>, incremental: bool, record: bool) -> Stepper {
    let mut lg = match Logic::new(prog) {
      Ok(l) => l,
      Err(e) => panic!("the base theory: {}", e.0),
    };
    let sess = Session::new(&mut lg);
    let (prover, sprog, mut session) = sess.into_parts();
    session.record_steps = record;
    let Logic { env, st: logic, .. } = lg;
    let (seed, units) = match only {
      Some(o) => (0, only_units(prog, file, o)),
      None => units_of(prog, file),
    };
    let snap = Snap { logic, prover, session, tester: TesterState::default(), lines: vec![] };
    let marks = if incremental { vec![Mark { hash: seed, env: env.snapshot(), ctx: crate::kernel::next_ctx_id(), snap: snap.clone() }] } else { vec![] };
    Stepper { units, next: 0, live: Some(Live { env, sprog, snap }), marks, outs: vec![], incremental, only: only.is_some(), file, record, ranges: vec![], full: None }
  }

  /// The full suggestion mode in the state and every mark, without the
  /// trials after each unit (the editor's checker of suggestions runs them on demand).
  pub fn set_full_marks(&mut self) {
    self.live.as_mut().unwrap().snap.session.suggest = crate::suggest::Mode::Full;
    for m in &mut self.marks {
      m.snap.session.suggest = crate::suggest::Mode::Full;
    }
  }

  /// Check suggestions fully (`--suggest full`, `canon advise`): a failed
  /// theorem's checkpoints give the lemmas and hints to verify too, and
  /// [`Stepper::step`] verifies them after its unit, within `b`.
  pub fn suggest_full(&mut self, b: crate::suggest::Budget) {
    self.live.as_mut().unwrap().snap.session.suggest = crate::suggest::Mode::Full;
    for m in &mut self.marks {
      m.snap.session.suggest = crate::suggest::Mode::Full;
    }
    self.full = Some(b);
  }

  /// The suggestion mode of the checks to come (`suggest.rs`): `canon
  /// advise` wants the full mode's candidates without the trials of every
  /// failed theorem before its own.
  pub fn set_suggest_mode(&mut self, m: crate::suggest::Mode) { self.live.as_mut().unwrap().snap.session.suggest = m; }

  /// Run `f` on a session as the checker is now, on the program `prog` (a
  /// copy of the checked one with a candidate lemma or hint, `suggest.rs`),
  /// then put everything back: the `Env` cut back to its length before, the
  /// context counter and every other state as they were. Nothing `f` does is
  /// seen by the units checked after, nor by mm0-c.
  pub fn trial<R>(&mut self, prog: &Program, f: impl FnOnce(&mut Session<'_, '_>) -> R) -> R {
    let Live { env, sprog, snap } = self.live.take().unwrap();
    let mark = env.snapshot();
    let ctx = crate::kernel::next_ctx_id();
    let Snap { logic, prover, session, .. } = snap.clone();
    let mut lg = Logic { prog, env, st: logic };
    let mut sess = Session::from_parts(&mut lg, prover, prog.clone(), session);
    let r = f(&mut sess);
    drop(sess);
    let Logic { mut env, .. } = lg;
    env.restore(mark);
    crate::kernel::set_next_ctx_id(ctx);
    self.live = Some(Live { env, sprog, snap });
    r
  }

  /// The index of the unit whose items include `name`'s.
  pub fn unit_named(&self, prog: &Program, name: &str) -> Option<usize> { self.units.iter().position(|u| u.items.iter().any(|&(i, _)| &*prog.items[i].name == name)) }

  /// With marks on: go back to just after unit `k` (it must have been
  /// checked), as [`Stepper::update`] goes back to a changed unit.
  pub fn rewind(&mut self, k: usize) {
    assert!(self.incremental && k < self.next, "Stepper::rewind needs a mark after the unit");
    let m = &self.marks[k + 1];
    let Live { mut env, sprog, .. } = self.live.take().unwrap();
    env.restore(m.env);
    crate::kernel::set_next_ctx_id(m.ctx);
    self.live = Some(Live { env, sprog, snap: m.snap.clone() });
    self.marks.truncate(k + 2);
    self.outs.truncate(k + 1);
    self.ranges.truncate(k + 1);
    self.next = k + 1;
  }

  /// The unit checked so far whose form defines `name`, or has an item of that name.
  fn unit_of(&self, prog: &Program, name: &str) -> Option<usize> {
    self.units[..self.next].iter().position(|u| u.names.iter().any(|n| &**n == name) || u.items.iter().any(|&(i, _)| &*prog.items[i].name == name))
  }

  /// The MM0 an item added (`mm0view.rs`): the statements its form's unit
  /// added (its own first, then the helpers proved while checking it: type
  /// lemmas, pushed clauses, measures), its own statements added by a later
  /// form (a def admitted on first use), and the proofs of its theorems, at
  /// most `cap` bytes of proof. None when no checked form has that name.
  pub fn mm0_view(&self, prog: &Program, name: &str, cap: usize) -> Option<String> {
    let k = self.unit_of(prog, name)?;
    let (a, b) = self.ranges[k];
    let env = self.env();
    let names: Vec<Sym> = self.units[k].names.clone();
    // (a statement is a name's own when that name is the longest of the program's it starts with)
    let all: Vec<String> = prog.defs.keys().chain(prog.props.keys()).chain(prog.types.keys()).map(|n| crate::logic::mangle(n)).collect();
    let owner = |s: &str| -> Option<String> {
      // (a def's term and lemmas, its measure's, a theorem's, a type's predicates)
      let body = ["c_", "m_", "t_", "pg_", "p_"].iter().find_map(|p| s.strip_prefix(p))?;
      all.iter().filter(|m| body == m.as_str() || body == format!("{m}eqd") || body.starts_with(&format!("{m}_"))).max_by_key(|m| m.len()).cloned()
    };
    let mine: Vec<String> = if names.is_empty() { vec![crate::logic::mangle(name)] } else { names.iter().map(|n| crate::logic::mangle(n)).collect() };
    let own = |s: &str| owner(s).is_some_and(|o| mine.contains(&o));
    let here = env.stmts(a.2, b.2);
    let (own_here, helpers): (Vec<_>, Vec<_>) = here.into_iter().partition(|s| own(s.name));
    let mut elsewhere = env.stmts(0, a.2);
    elsewhere.extend(env.stmts(b.2, env.stmt_count()));
    elsewhere.retain(|s| own(s.name));
    let main: Vec<&str> = own_here.iter().chain(&elsewhere).filter(|s| s.thm && !s.local).map(|s| s.name).collect();
    let title = if names.len() > 1 { format!("{} ({})", name, names.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" ")) } else { name.to_string() };
    Some(crate::mm0view::view(env, &title, &own_here, &helpers, &elsewhere, &main, cap))
  }

  /// The proof record of a theorem proved by a unit checked so far (with marks and recording on).
  pub fn steps_of(&self, name: &str) -> Option<&Sexp> { self.outs.iter().flat_map(|o| o.steps.iter()).find(|(n, _)| &**n == name).map(|(_, x)| x) }

  /// The number of units, and of those checked.
  pub fn len(&self) -> usize { self.units.len() }
  pub fn done(&self) -> usize { self.next }
  pub fn is_empty(&self) -> bool { self.units.is_empty() }

  /// What the units checked so far printed (with marks on).
  pub fn outputs(&self) -> &[StepOutput] { &self.outs }

  /// The proof so far.
  pub fn env(&self) -> &Env { &self.live.as_ref().unwrap().env }

  /// Check the next unit; None when all are checked.
  pub fn step(&mut self, prog: &Program, print: &mut dyn FnMut(&Sexp)) -> Option<StepOutput> {
    let unit = self.units.get(self.next)?;
    let Live { env, sprog, snap } = self.live.take().unwrap();
    let before = env.snapshot();
    let Snap { logic, prover, session, tester, mut lines } = snap;
    let mut lg = Logic { prog, env, st: logic };
    let mut sess = Session::from_parts(&mut lg, prover, sprog, session);
    let tester = Tester::with_state(prog, tester);
    let mut out = StepOutput::default();
    // (with --suggest full, the unit's output waits for its theorems' suggestions to be checked)
    let hold = self.full.is_some();
    let mut pr = |x: &Sexp| {
      out.printed.push(x.clone());
      if !hold {
        print(x);
      }
    };
    for &(i, silent) in &unit.items {
      let it = &prog.items[i];
      if silent {
        quiet_item(prog, &tester, &mut sess, it);
      } else if let Some(l) = item_line(prog, self.file, &tester, &mut sess, it, &mut pr) {
        out.status.push(l.clone());
        lines.push(l);
      }
      let st = sess.take_steps();
      if !silent {
        out.steps.extend(st);
      }
    }
    // (a form left out for its error: the error, and an open line for the gate)
    for (_, _, e) in prog.form_errors.iter().filter(|(f, i, _)| unit.form == Some((*f, *i))) {
      pr(&e.to_sexp());
      lines.push(line("open", &Sym::from(e.name.as_str()), code(e.code)));
    }
    let tester = tester.state();
    let (mut prover, sprog, session) = sess.into_parts();
    prover.forget_contexts();
    let Logic { env, st: logic, .. } = lg;
    self.ranges.push((before, env.snapshot()));
    let snap = Snap { logic, prover, session, tester, lines };
    let mark = self.incremental.then(|| Mark { hash: unit.hash, env: env.snapshot(), ctx: crate::kernel::next_ctx_id(), snap: snap.clone() });
    self.live = Some(Live { env, sprog, snap });
    self.next += 1;
    if let Some(b) = self.full.clone() {
      // each theorem of the unit that failed: its suggestions checked, by
      // trials on the checker as it is now, which put everything back
      let failed: Vec<Sym> = out.status.iter().filter(|l| !l.as_list().is_some_and(|v| v[0].is_sym("proven") || v[0].is_sym("passed") || v[0].is_sym("false"))).filter_map(|l| l.as_list().and_then(|v| v.get(1)).and_then(Sexp::as_sym).map(Sym::from)).collect();
      for n in failed {
        crate::suggest::verify(self, prog, &n, &mut out.printed, &b);
      }
      for x in &out.printed {
        print(x);
      }
    }
    if let Some(m) = mark {
      self.marks.push(m);
      self.outs.push(out.clone());
    }
    Some(out)
  }

  /// Take an edited program (of the same file): roll back to the first unit
  /// whose hash changed and return its index (the units before it are kept).
  pub fn update(&mut self, prog: &Program, file: usize) -> usize {
    assert!(self.incremental && !self.only, "Stepper::update needs marks");
    let (seed, units) = units_of(prog, file);
    if self.marks[0].hash != seed {
      *self = Stepper::new(prog, file, None, true, self.record);
      return 0;
    }
    let mut k = 0;
    while k < units.len() && k + 1 < self.marks.len() && self.marks[k + 1].hash == units[k].hash {
      k += 1;
    }
    let m = &self.marks[k];
    let mut env = self.live.take().unwrap().env;
    env.restore(m.env);
    debug_assert_eq!(env.snapshot(), m.env, "the Env after a rollback is at its mark");
    crate::kernel::set_next_ctx_id(m.ctx);
    self.live = Some(Live { env, sprog: prog.clone(), snap: m.snap.clone() });
    self.marks.truncate(k + 1);
    self.outs.truncate(k);
    self.ranges.truncate(k);
    self.units = units;
    self.next = k;
    self.file = file;
    k
  }

  /// With marks on: the number of units of `prog`, when each is a unit
  /// checked here already, in order from the first (nothing is changed).
  pub fn kept_prefix(&self, prog: &Program, file: usize) -> Option<usize> {
    let (seed, units) = units_of(prog, file);
    if !self.incremental || self.marks[0].hash != seed {
      return None;
    }
    let all = units.len() < self.marks.len() && units.iter().enumerate().all(|(k, u)| self.marks[k + 1].hash == u.hash);
    all.then_some(units.len())
  }

  /// The gate's line, and whether every item is proven. Before the last
  /// unit, the lines of the items checked so far.
  pub fn gate_line(&self, prog: &Program) -> (Sexp, bool) {
    let lines = &self.live.as_ref().unwrap().snap.lines;
    // (a test that passed leaves the gate as it is)
    let proven = lines.iter().all(|l| l.as_list().unwrap()[0].is_sym("proven") || l.as_list().unwrap()[0].is_sym("passed"));
    let mut g = vec![Sexp::sym("gate"), Sexp::sym(&prog.file(self.file).name)];
    g.extend(lines.iter().cloned());
    if self.only {
      g.push(Sexp::sym(if proven && g.len() > 2 { "ITEMS-PROVEN" } else { "ITEMS-OPEN" }));
      return (Sexp::list(g), false);
    }
    g.push(Sexp::sym(if proven { "PROVEN" } else { "OPEN" }));
    (Sexp::list(g), proven)
  }
}

/// A property before the last `--only` item: tested, and proved if it passes,
/// with nothing printed.
fn quiet_item(prog: &Program, tester: &Tester<'_>, sess: &mut Session<'_, '_>, it: &crate::elab::Item) {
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

/// Check one item: what it prints goes to `print`, its gate line (if it has
/// one) is returned.
fn item_line(prog: &Program, main: usize, tester: &Tester<'_>, sess: &mut Session<'_, '_>, it: &crate::elab::Item, print: &mut dyn FnMut(&Sexp)) -> Option<Sexp> {
  Some(match &it.kind {
    ItemKind::Prop => {
      let p = &prog.props[&it.name];
      match tester.test(&p.params, &p.body, Options::default()) {
        Err(e) => error_line(prog, main, it, e, print),
        Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
        Ok(_) => {
          let r = sess.prove_prop(&it.name);
          for x in sess.take_reports() {
            print(&x);
          }
          match r {
            Err(e) => error_line(prog, main, it, e, print),
            Ok(st @ Status::Proven { .. }) => match p.params.iter().find_map(|q| match &q.ty {
              crate::types::Ty::Iface(i, _) if !has_witness(prog, sess, i) => Some(i.clone()),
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
        Err(e) => error_line(prog, main, it, e, print),
        Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
        Ok(_) => {
          let r = sess.prove_impl(impl_, prop);
          for x in sess.take_reports() {
            print(&x);
          }
          match r {
            Err(e) => error_line(prog, main, it, e, print),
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
        Err(e) => error_line(prog, main, it, e, print),
        Ok(None) => return None,
        Ok(Some(st)) => status_line(&it.name, &st),
      }
    }
    // (a deftest is run, never proved: once without parameters, else on random values as a defthm is before its proof)
    ItemKind::Test => {
      let p = &prog.tests[&it.name];
      if p.params.is_empty() {
        match tester.once(&p.body) {
          Err(mut e) => {
            e.name = it.name.to_string();
            error_line(prog, main, it, e, print)
          }
          // (an equation that is false: what each side is)
          Ok((false, Some((l, r)))) => line("false", &it.name, vec![Sexp::sym(":left"), l, Sexp::sym(":right"), r]),
          Ok((false, None)) => line("false", &it.name, vec![]),
          Ok((true, _)) => line("passed", &it.name, vec![]),
        }
      } else {
        match tester.test(&p.params, &p.body, Options::default()) {
          Err(e) => error_line(prog, main, it, e, print),
          Ok(t) if !t.ok => line("false", &it.name, counterexample(&t.counterexample)),
          Ok(t) => match t.untestable {
            Some(why) => error_line(prog, main, it, CanonError::new(&*it.name, "E019", format!("deftest {}: cannot test: {why}", it.name)), print),
            None => line("passed", &it.name, vec![Sexp::sym(":tested"), Sexp::Num(num_bigint::BigInt::from(t.tested))]),
          },
        }
      }
    }
    ItemKind::Type | ItemKind::Iface => return None,
  })
}

/// The incremental checker of one file (the editor, `web.rs`): the program
/// and a [`Stepper`] with marks. [`Checker::update`] takes the files after an
/// edit and returns the first unit (top-level form) to check again;
/// [`Checker::step`] checks one unit; [`Checker::finish`] gives the gate's
/// line and the proof for mm0-c.
#[derive(Default)]
pub struct Checker {
  prog: Option<(Program, usize)>,
  st: Option<Stepper>,
  /// The last update's load error, and the file's name.
  error: Option<(CanonError, String)>,
  /// Record proof steps (the editor's "Steps").
  record: bool,
  /// The editor's checker of suggestions: checks in the full suggestion
  /// mode, and the trials of one theorem in progress.
  full: bool,
  verifier: Option<(crate::suggest::Verifier, Vec<Sexp>)>,
  /// The text has a reading error (an unclosed parenthesis, while typing)
  /// and every form before it was checked already: those forms' results
  /// stand (so many units), nothing is checked, and what was checked of
  /// the forms after it is kept for when the text reads again.
  frozen: Option<(usize, CanonError, String)>,
}

/// The end of a check: the lines to print (a load error, the gate's line),
/// whether every item is proven, and the proof (`.mmb`, `.mm0`).
pub struct Finish {
  pub lines: Vec<Sexp>,
  pub proven: bool,
  pub proof: Option<(Vec<u8>, String)>,
}

impl Checker {
  /// A checker that records each proved theorem's steps, for [`Checker::steps_of`].
  pub fn new() -> Checker { Checker { record: true, ..Checker::default() } }

  /// The proof record of a theorem of a form checked so far, if it was proved.
  pub fn steps_of(&self, name: &str) -> Option<&Sexp> { self.st.as_ref().filter(|_| self.prog.is_some() && self.shown(name))?.steps_of(name) }

  /// Whether `name`'s form is one whose results stand (with a reading error: a form before it).
  fn shown(&self, name: &str) -> bool {
    match (&self.frozen, &self.prog, &self.st) {
      (Some((k, ..)), Some((prog, _)), Some(st)) => st.unit_named(prog, name).is_some_and(|u| u < *k),
      _ => true,
    }
  }

  /// The MM0 view of an item of a form checked so far (`Stepper::mm0_view`).
  pub fn mm0_of(&self, name: &str, cap: usize) -> Option<String> {
    let (prog, _) = self.prog.as_ref().filter(|_| self.shown(name))?;
    self.st.as_ref()?.mm0_view(prog, name, cap)
  }

  /// Load `main` (and what it imports) from `src`, and [`Checker::update_program`].
  pub fn update(&mut self, main: &str, src: &impl crate::elab::Source) -> usize {
    let mut prog = Program::new();
    // (a form in error is left out, and the rest of the file is checked)
    let r = prog.load_base().and_then(|_| {
      prog.tolerant = true;
      prog.load_file(std::path::Path::new(main), src)
    });
    match r {
      Ok(id) => {
        // (a reading error after forms all checked before: nothing to do, and nothing is lost)
        if let (Some(e), Some(st), true) = (&prog.read_error, &self.st, self.prog.is_some()) {
          if let Some(k) = st.kept_prefix(&prog, id) {
            self.frozen = Some((k, e.clone(), prog.file(id).name.clone()));
            self.error = None;
            self.verifier = None;
            return k;
          }
        }
        self.update_program(prog, id)
      }
      Err(e) => {
        self.frozen = None;
        self.prog = None;
        self.error = Some((e, main.to_string()));
        0
      }
    }
  }

  /// Take the edited program: the units before the first changed one are
  /// kept, their output in [`Checker::kept`]; returns how many.
  pub fn update_program(&mut self, prog: Program, file: usize) -> usize {
    self.frozen = None;
    self.error = None;
    self.verifier = None;
    let k = match &mut self.st {
      Some(st) => st.update(&prog, file),
      None => {
        self.st = Some(Stepper::new(&prog, file, None, true, self.record));
        0
      }
    };
    if self.full {
      self.st.as_mut().unwrap().set_full_marks();
    }
    self.prog = Some((prog, file));
    k
  }

  /// Check in the full suggestion mode (the editor's second worker, which
  /// checks suggestions on demand): failed theorems keep the candidates
  /// the trials need.
  pub fn set_full(&mut self, on: bool) {
    self.full = on;
    if let (true, Some(st)) = (on, self.st.as_mut()) {
      st.set_full_marks();
    }
  }

  /// Move to just after the form of theorem `name`: Some(true) when there,
  /// Some(false) after checking one more form (call again), None when the
  /// file has no such theorem. A form after it checked before is rolled back.
  pub fn seek(&mut self, name: &str) -> Option<bool> {
    let (prog, _) = self.prog.as_ref().filter(|_| self.frozen.is_none())?;
    let st = self.st.as_mut()?;
    let k = st.unit_named(prog, name)?;
    if st.done() > k + 1 {
      st.rewind(k);
    }
    if st.done() == k + 1 {
      return Some(true);
    }
    st.step(prog, &mut |_| {});
    Some(false)
  }

  /// Start the trials of theorem `name`'s suggestions (after [`Checker::seek`]):
  /// how many there are; None when it did not fail with suggestions.
  pub fn verify_begin(&mut self, name: &str, budget: crate::suggest::Budget) -> Option<usize> {
    let (prog, _) = self.prog.as_ref()?;
    let st = self.st.as_ref()?;
    let k = st.unit_named(prog, name)?;
    let printed = st.outputs().get(k)?.printed.clone();
    let v = crate::suggest::Verifier::new(prog, name, &printed, budget);
    let n = v.len();
    self.verifier = Some((v, printed));
    Some(n)
  }

  /// The next trial: the suggestion with what it found, or None when done.
  pub fn verify_next(&mut self) -> Option<Sexp> {
    let (prog, _) = self.prog.as_ref()?;
    let st = self.st.as_mut()?;
    let (v, _) = self.verifier.as_mut()?;
    v.step(st, prog).map(|i| i.checked())
  }

  /// The theorem's checkpoints with what the trials found (`Verifier::finish`).
  pub fn verify_end(&mut self) -> Vec<Sexp> {
    let Some((v, mut printed)) = self.verifier.take() else { return vec![] };
    v.finish(&mut printed);
    printed.retain(|x| x.head() == Some("checkpoint"));
    printed
  }

  /// The first unit of the file itself: the forms of the files it imports
  /// come before its own ([`units_of`]), so its form `k` is unit `main_start() + k`.
  pub fn main_start(&self) -> usize {
    let Some((prog, file)) = &self.prog else { return 0 };
    prog.closure(*file).iter().filter(|&&f| f < *file && !prog.file(f).base).map(|&f| prog.file(f).forms.len()).sum()
  }

  /// The number of units of the file (0 when it did not load).
  pub fn len(&self) -> usize {
    match &self.frozen {
      Some((k, ..)) => *k,
      None if self.prog.is_some() => self.st.as_ref().map_or(0, Stepper::len),
      None => 0,
    }
  }
  pub fn is_empty(&self) -> bool { self.len() == 0 }

  /// What the units checked so far printed, in order.
  pub fn kept(&self) -> &[StepOutput] {
    let outs = self.st.as_ref().filter(|_| self.prog.is_some()).map_or(&[][..], |s| s.outputs());
    match &self.frozen {
      Some((k, ..)) => &outs[..*k.min(&outs.len())],
      None => outs,
    }
  }

  /// Check the next unit: what it printed. None when every unit is checked.
  pub fn step(&mut self) -> Option<StepOutput> {
    if self.frozen.is_some() {
      return None;
    }
    let (prog, _) = self.prog.as_ref()?;
    self.st.as_mut()?.step(prog, &mut |_| {})
  }

  /// The gate's line (after a load error: the error and an open gate), and
  /// the proof. Every unit must have been checked.
  pub fn finish(&self) -> Finish {
    if let (Some((_, e, main)), Some(st)) = (&self.frozen, &self.st) {
      let env = st.env();
      return Finish { lines: vec![e.to_sexp(), Sexp::list(vec![Sexp::sym("gate"), Sexp::sym(main), Sexp::sym("OPEN")])], proven: false, proof: Some((env.mmb_bytes(), env.mm0_text())) };
    }
    match (&self.prog, &self.st) {
      (Some((prog, _)), Some(st)) => {
        debug_assert_eq!(st.done(), st.len(), "Checker::finish before the last step");
        let (mut g, mut proven) = st.gate_line(prog);
        let env = st.env();
        let mut lines = vec![];
        // (a reading error: the forms before it were checked, and the gate is open)
        if let Some(e) = &prog.read_error {
          lines.push(e.to_sexp());
          proven = false;
          if let Sexp::List(v) = &mut g {
            if let Some(last) = std::rc::Rc::make_mut(v).last_mut() {
              *last = Sexp::sym("OPEN");
            }
          }
        }
        lines.push(g);
        Finish { lines, proven, proof: Some((env.mmb_bytes(), env.mm0_text())) }
      }
      _ => {
        let (e, main) = self.error.clone().unwrap_or_else(|| (CanonError::new("check", "E002", "nothing to check"), String::new()));
        Finish { lines: vec![e.to_sexp(), Sexp::list(vec![Sexp::sym("gate"), Sexp::sym(&main), Sexp::sym("OPEN")])], proven: false, proof: None }
      }
    }
  }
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

/// An error found while checking an item: printed with its source position.
fn error_line(prog: &Program, main: usize, it: &crate::elab::Item, mut e: CanonError, print: &mut dyn FnMut(&Sexp)) -> Sexp {
  prog.place(&mut e, it, main);
  print(&e.to_sexp());
  line("open", &it.name, code(e.code))
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::syntax::pretty;
  use std::path::Path;

  struct Text(String);
  impl crate::elab::Source for Text {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  fn fresh(text: &str) -> Vec<String> {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    let id = prog.load_file(Path::new("main.provable"), &Text(text.into())).unwrap();
    let mut out = vec![];
    gate(&prog, id, &mut |x| out.push(pretty(x)));
    out
  }

  /// The resumed check's lines (as `canon check` prints them), the forms kept, the forms checked.
  fn resumed(c: &mut Checker, text: &str) -> (Vec<String>, usize, usize) {
    let kept = c.update("main.provable", &Text(text.into()));
    let mut steps = 0;
    while c.step().is_some() {
      steps += 1;
    }
    let mut out: Vec<String> = c.kept().iter().flat_map(|s| s.printed.iter().map(pretty)).collect();
    out.extend(c.finish().lines.iter().map(pretty));
    (out, kept, steps)
  }

  const APP: &str = "(defun app ((xs (List A)) (ys (List A))) (List A)\n  (match xs (nil ys) ((cons h t) (cons h (app t ys)))))\n";

  #[test]
  fn resumes_at_the_first_changed_form() {
    let t1 = format!("{APP}(defthm app-nil ((xs (List A))) (= (app xs nil) xs))\n(defthm app-assoc ((a (List A)) (b (List A)) (c (List A))) (= (app (app a b) c) (app a (app b c))))\n");
    let mut c = Checker::new();
    let (o, kept, steps) = resumed(&mut c, &t1);
    assert_eq!((o, kept, steps), (fresh(&t1), 0, 3));
    // a comment and a line break: nothing is checked again
    let t2 = t1.replace("(defthm app-assoc", ";; associativity\n(defthm\n  app-assoc");
    let (o, kept, steps) = resumed(&mut c, &t2);
    assert_eq!((o, kept, steps), (fresh(&t1), 3, 0));
    // the last theorem changed (now false)
    let t3 = t1.replace("(app a (app b c))))", "(app a (app c b))))");
    let (o, kept, steps) = resumed(&mut c, &t3);
    assert_eq!((o, kept, steps), (fresh(&t3), 2, 1));
    assert!(c.finish().lines[0].to_string().contains("(false app-assoc"));
    // back, and a theorem inserted in the middle
    let t4 = t1.replace("(defthm app-assoc", "(defthm app-nil-2 ((xs (List Nat))) (= (app xs nil) xs))\n(defthm app-assoc");
    let (o, kept, steps) = resumed(&mut c, &t4);
    assert_eq!((o, kept, steps), (fresh(&t4), 2, 2));
    // a load error keeps the marks: the next good text resumes
    let (o, _, steps) = resumed(&mut c, "(defthm oops");
    assert_eq!(steps, 0);
    assert!(o.last().unwrap().contains("OPEN"));
    let (o, kept, _) = resumed(&mut c, &t4);
    assert_eq!((o, kept), (fresh(&t4), 4));
  }

  #[test]
  fn steps_and_mm0_of_a_kept_form_survive_a_rollback() {
    let t1 = format!("{APP}(defthm app-nil ((xs (List A))) (= (app xs nil) xs))\n(defthm app-nil-2 ((xs (List A))) (= (app (app xs nil) nil) xs))\n");
    let mut c = Checker::new();
    resumed(&mut c, &t1);
    let steps = c.steps_of("app-nil").map(pretty).expect("app-nil's record");
    let mm0 = c.mm0_of("app-nil", MM0_PROOF_CAP).expect("app-nil's MM0");
    assert!(steps.starts_with("(proof app-nil") && steps.contains("(induct \"*1\""), "{steps}");
    assert!(mm0.contains("theorem t_app_nil (v_xs: obj) {w: obj}:"), "{mm0}");
    let old2 = c.mm0_of("app-nil-2", MM0_PROOF_CAP).unwrap();
    // an edit of the last theorem: app-nil is kept, with its record and MM0
    let t2 = t1.replace("(app (app xs nil) nil) xs", "(app xs (app nil nil)) xs");
    let (_, kept, steps_run) = resumed(&mut c, &t2);
    assert_eq!((kept, steps_run), (2, 1));
    assert_eq!(c.steps_of("app-nil").map(pretty).as_deref(), Some(steps.as_str()));
    assert_eq!(c.mm0_of("app-nil", MM0_PROOF_CAP).as_deref(), Some(mm0.as_str()));
    let new2 = c.mm0_of("app-nil-2", MM0_PROOF_CAP).unwrap();
    assert!(new2 != old2 && new2.contains("theorem t_app_nil_2"), "{new2}");
    // a load error: nothing to show
    resumed(&mut c, "(defthm oops");
    assert!(c.steps_of("app-nil").is_none() && c.mm0_of("app-nil", MM0_PROOF_CAP).is_none());
  }

  #[test]
  fn an_edit_of_an_alias_checks_the_forms_that_use_it_again() {
    let t1 = "(defthm first ((x Nat)) (= (+ x 0) x))\n(defalias Num Nat)\n(defalias Nums (List Num))\n(defun total ((xs Nums)) Num\n  (match xs (nil 0) ((cons h t) (+ h (total t)))))\n(defthm total-nonneg ((xs Nums)) (>= (total xs) 0))\n";
    let mut c = Checker::new();
    let (o, kept, steps) = resumed(&mut c, t1);
    assert_eq!((o.clone(), kept, steps), (fresh(t1), 0, 5));
    assert!(o.last().unwrap().contains("(proven total-nonneg)") && o.last().unwrap().contains("PROVEN"), "{o:?}");
    // a comment on the alias: nothing is checked again
    let t2 = t1.replace("(defalias Num Nat)", ";; numbers\n(defalias Num\n  Nat)");
    let (o, kept, steps) = resumed(&mut c, &t2);
    assert_eq!((o, kept, steps), (fresh(t1), 5, 0));
    // the alias changed: the forms from it on are checked again, and the theorem is now false
    let t3 = t1.replace("(defalias Num Nat)", "(defalias Num Int)");
    let (o, kept, steps) = resumed(&mut c, &t3);
    assert_eq!((o.clone(), kept, steps), (fresh(&t3), 1, 4));
    assert!(o.last().unwrap().contains("(false total-nonneg"), "{o:?}");
  }

  #[test]
  fn a_theorem_citing_a_later_one_is_checked_again_when_that_one_changes() {
    let t1 = "(defthm p ((x Nat)) (= (+ x 0) x)\n  :hints ((\"Goal\" :use ((:instance q (x x))))))\n(defthm q ((x Nat)) (= (+ 0 x) x))\n(defthm r ((x Nat)) (= (+ x 1) (+ 1 x)))\n";
    let mut c = Checker::new();
    let (o, _, _) = resumed(&mut c, t1);
    assert_eq!(o, fresh(t1));
    // q is proved on demand by p, the first form: an edit of q starts there
    let t2 = t1.replace("(= (+ 0 x) x))", "(= (+ 0 x) (+ x 0)))");
    let (o, kept, _) = resumed(&mut c, &t2);
    assert_eq!((o, kept), (fresh(&t2), 0));
    // an edit of r, which nothing cites, keeps p and q
    let t3 = t2.replace("(+ x 1) (+ 1 x)", "(+ x 2) (+ 2 x)");
    let (o, kept, _) = resumed(&mut c, &t3);
    assert_eq!((o, kept), (fresh(&t3), 2));
  }
}
