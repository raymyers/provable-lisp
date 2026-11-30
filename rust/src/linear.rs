//! Linear arithmetic over the ACL2 objects, with proofs (step 4d).
//!
//! A goal `(LT x y)` (or its negation) is proved by contradiction: assume it
//! fails, collect the context's facts `(LT a b)`, `(NOT (LT a b))` and `a = b`,
//! and search for a Farkas combination of them by Fourier–Motzkin elimination.
//! The search is unverified; its certificate is replayed with the base
//! theory's `lin_*` lemmas, so the result is a checked proof:
//!
//! * every fact becomes `(LT N 0)` or `(NOT (LT N 0))`, N the normal form of
//!   `(+ (+ a (- b)) 0)` (`lin_s`, `lin_w`, `lin_eq`);
//! * the strict facts are added (`lin_ss`), the weak ones subtracted
//!   (`lin_sn`), each as often as its multiplier says;
//! * the sum normalises to 0, giving `(LT 0 0)` (`lin_close`, `lin_contra`).
//!
//! When there is no combination over the rationals, a strict fact `x < y`
//! between integers is tightened to `x + 1 <= y` (`INTEGERP_discrete`).
//!
//! A normal form is `ZERO` or `(+ s N)`, s an atom x or `(- x)`, sorted by
//! atom, never both x and `(- x)`; numerals are sums of `ONE`, an atom like any
//! other. [`Lin::ins`] proves `(+ t N) = N'` (closed) for any t and normal form
//! N, by identities that hold for all objects.
//!
//! This is the JS `src/logic/linear.js`, without products (they are atoms here).

use crate::kernel::{Ctx, Env, KResult, Node, E, P};
use crate::proofs::{self as pf, Context};
use std::collections::BTreeMap;

const LIMIT: usize = 400;

pub type Poly = BTreeMap<E, i64>;

pub struct Lin<'e> {
  pub env: &'e Env,
}

fn name<'a>(env: &'a Env, cx: &Ctx, t: E) -> &'a str {
  match cx.node(t) {
    Node::App(h, _) => env.terms[*h as usize].name.as_str(),
    _ => "",
  }
}

fn args(cx: &Ctx, t: E) -> Vec<E> {
  match cx.node(t) {
    Node::App(_, xs) => xs.to_vec(),
    _ => vec![],
  }
}

impl<'e> Lin<'e> {
  fn n(&self, cx: &Ctx, t: E) -> &'e str { name(self.env, cx, t) }
  fn zero(&self, cx: &mut Ctx) -> KResult<E> { cx.app_n(self.env, "ZERO", &[]) }
  fn one(&self, cx: &mut Ctx) -> KResult<E> { cx.app_n(self.env, "ONE", &[]) }
  fn plus(&self, cx: &mut Ctx, a: E, b: E) -> KResult<E> { cx.app_n(self.env, "BINARY_PLUS", &[a, b]) }
  fn neg(&self, cx: &mut Ctx, a: E) -> KResult<E> { cx.app_n(self.env, "UNARY_MINUS", &[a]) }

  fn sides(&self, cx: &Ctx, p: P) -> (E, E) {
    let c = cx.concl(p);
    let xs = args(cx, c);
    (xs[0], xs[1])
  }
  fn eqid(&self, cx: &mut Ctx, a: E) -> KResult<P> { self.env.use_thm(cx, "eqid", &[], &[("a", a)], None) }
  fn mp(&self, cx: &mut Ctx, t: P, p: P) -> KResult<P> { self.env.use_thm(cx, "ax_mp", &[t, p], &[], None) }
  fn eqtr(&self, cx: &mut Ctx, p: P, q: P) -> KResult<P> {
    let (a, b) = self.sides(cx, p);
    let (_, c) = self.sides(cx, q);
    let t = self.env.use_thm(cx, "eqtr", &[], &[("a", a), ("b", b), ("c", c)], None)?;
    let t = self.mp(cx, t, p)?;
    self.mp(cx, t, q)
  }
  fn plus_eq(&self, cx: &mut Ctx, p: P, q: P) -> KResult<P> {
    let (a, b) = self.sides(cx, p);
    let (c, d) = self.sides(cx, q);
    let t = self.env.use_thm(cx, "BINARY_PLUSeq", &[], &[("a", a), ("b", b), ("c", c), ("d", d)], None)?;
    let t = self.mp(cx, t, p)?;
    self.mp(cx, t, q)
  }
  /// `holds (ACL2_NUMBERP N)` (closed) for a normal form N.
  fn num_p(&self, cx: &mut Ctx, n: E) -> KResult<P> {
    if self.n(cx, n) == "ZERO" {
      return self.env.use_thm(cx, "num_0", &[], &[], None);
    }
    let xs = args(cx, n);
    self.env.use_thm(cx, "ACL2_NUMBERP_PLUS", &[], &[("a", xs[0]), ("b", xs[1])], None)
  }

  /// The polynomial of t (times sign), added to m, mirroring [`Lin::ins`].
  pub fn poly(&self, cx: &Ctx, t: E, sign: i64, m: &mut Poly) {
    match self.n(cx, t) {
      "BINARY_PLUS" => {
        let xs = args(cx, t);
        self.poly(cx, xs[0], sign, m);
        self.poly(cx, xs[1], sign, m);
      }
      "ZERO" => {}
      "FIX" => self.poly(cx, args(cx, t)[0], sign, m),
      "UNARY_MINUS" => {
        let u = args(cx, t)[0];
        match self.n(cx, u) {
          "BINARY_PLUS" | "ZERO" => self.poly(cx, u, -sign, m),
          "UNARY_MINUS" => self.poly(cx, args(cx, u)[0], sign, m),
          _ => *m.entry(u).or_insert(0) -= sign,
        }
      }
      _ => *m.entry(t).or_insert(0) += sign,
    }
  }

  /// `(+ t N) = N'` (closed) for a normal form N.
  pub fn ins(&self, cx: &mut Ctx, t: E, n: E) -> KResult<(E, P)> {
    match self.n(cx, t) {
      "BINARY_PLUS" => {
        let xs = args(cx, t);
        let (u, v) = (xs[0], xs[1]);
        let (n1, p1) = self.ins(cx, v, n)?;
        let (n2, p2) = self.ins(cx, u, n1)?;
        let a = self.env.use_thm(cx, "PLUS_assoce", &[], &[("a", u), ("b", v), ("c", n)], None)?;
        let iu = self.eqid(cx, u)?;
        let b = self.plus_eq(cx, iu, p1)?;
        let b = self.eqtr(cx, b, p2)?;
        Ok((n2, self.eqtr(cx, a, b)?))
      }
      "ZERO" => {
        let np = self.num_p(cx, n)?;
        Ok((n, self.env.use_thm(cx, "lin_zero", &[np], &[], None)?))
      }
      "FIX" => {
        let w = args(cx, t)[0];
        let (n1, p1) = self.ins(cx, w, n)?;
        let a = self.env.use_thm(cx, "PLUS_FIXl", &[], &[("a", w), ("b", n)], None)?;
        Ok((n1, self.eqtr(cx, a, p1)?))
      }
      "UNARY_MINUS" => {
        let u = args(cx, t)[0];
        let step = match self.n(cx, u) {
          "BINARY_PLUS" => {
            let ys = args(cx, u);
            Some(self.env.use_thm(cx, "neg_sum", &[], &[("p", ys[0]), ("d", ys[1])], None)?)
          }
          "UNARY_MINUS" => Some(self.env.use_thm(cx, "neg_neg_fix", &[], &[("a", args(cx, u)[0])], None)?),
          "ZERO" => Some(self.env.use_thm(cx, "neg_0", &[], &[], None)?),
          _ => None,
        };
        match step {
          Some(s) => {
            let (_, t2) = self.sides(cx, s);
            let (n1, p1) = self.ins(cx, t2, n)?;
            let iz = self.eqid(cx, n)?;
            let a = self.plus_eq(cx, s, iz)?;
            Ok((n1, self.eqtr(cx, a, p1)?))
          }
          None => self.ins_atom(cx, t, u, true, n),
        }
      }
      _ => self.ins_atom(cx, t, t, false, n),
    }
  }

  /// Insert the signed atom `sig` (x, or `(- x)` when neg) into N.
  fn ins_atom(&self, cx: &mut Ctx, sig: E, x: E, neg: bool, n: E) -> KResult<(E, P)> {
    let here = self.plus(cx, sig, n)?;
    if self.n(cx, n) == "ZERO" {
      return Ok((here, self.eqid(cx, here)?));
    }
    let ys = args(cx, n);
    let (s1, n1) = (ys[0], ys[1]);
    let neg1 = self.n(cx, s1) == "UNARY_MINUS" && !matches!(self.n(cx, args(cx, s1)[0]), "BINARY_PLUS" | "UNARY_MINUS" | "ZERO");
    let x1 = if neg1 { args(cx, s1)[0] } else { s1 };
    if x < x1 || (x == x1 && neg == neg1) {
      return Ok((here, self.eqid(cx, here)?));
    }
    if x == x1 {
      let np = self.num_p(cx, n1)?;
      let lemma = if neg { "lin_cancel2" } else { "lin_cancel" };
      return Ok((n1, self.env.use_thm(cx, lemma, &[np], &[("a", x)], None)?));
    }
    let (r, rp) = self.ins_atom(cx, sig, x, neg, n1)?;
    let swap = self.env.use_thm(cx, "PLUS_swap", &[], &[("a", sig), ("b", s1), ("c", n1)], None)?;
    let is1 = self.eqid(cx, s1)?;
    let b = self.plus_eq(cx, is1, rp)?;
    let to = self.plus(cx, s1, r)?;
    Ok((to, self.eqtr(cx, swap, b)?))
  }
}

// ---------------------------------------------------------------------------
// the search

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
  /// x < y
  Lt,
  /// not (x < y)
  Le,
  /// x = y
  Eq,
}

/// How a fact's proof is made from a context fact.
#[derive(Clone, Copy)]
pub enum How {
  /// The proof as it is.
  Direct(P),
  /// `~ holds (LT x y)`: by nhd_NOT.
  NhdNot(P),
  /// `~ holds (NOT (LT x y))`: by NOT_nhd.
  NotNhd(P),
  /// `y = x` from `x = y`.
  Com(P),
  /// `x = y` from `holds (EQUAL x y)` (or `y = x`, when flipped).
  Equal(P, bool),
}

#[derive(Clone)]
pub struct Fact {
  pub x: E,
  pub y: E,
  pub kind: Kind,
  pub how: Option<How>,
  pub m: Poly,
}

#[derive(Clone, Debug)]
struct Cons {
  co: BTreeMap<E, i64>,
  c: i64,
  strict: bool,
  comb: BTreeMap<usize, i64>,
}

fn bad(q: &Cons) -> bool { q.co.is_empty() && (q.c > 0 || (q.c == 0 && q.strict)) }

fn gcd(a: i64, b: i64) -> i64 {
  if b == 0 {
    a.abs()
  } else {
    gcd(b, a % b)
  }
}

fn combine(p: &Cons, a: i64, q: &Cons, b: i64) -> Cons {
  let mut co: BTreeMap<E, i64> = p.co.iter().map(|(k, n)| (*k, n * a)).collect();
  for (k, n) in &q.co {
    let m = co.get(k).copied().unwrap_or(0) + n * b;
    if m != 0 {
      co.insert(*k, m);
    } else {
      co.remove(k);
    }
  }
  let mut comb: BTreeMap<usize, i64> = p.comb.iter().map(|(k, n)| (*k, n * a)).collect();
  for (k, n) in &q.comb {
    *comb.entry(*k).or_insert(0) += n * b;
  }
  let g = comb.values().fold(0, |g, n| gcd(g, *n));
  let mut r = Cons { co, c: p.c * a + q.c * b, strict: p.strict || q.strict, comb };
  if g > 1 {
    for n in r.co.values_mut() {
      *n /= g;
    }
    for n in r.comb.values_mut() {
      *n /= g;
    }
    r.c /= g;
  }
  r
}

/// Fourier–Motzkin: constraints `sum co.x + c < 0` (strict) or `<= 0`; a contradictory combination, or None.
fn refute(mut cons: Vec<Cons>) -> Option<Cons> {
  loop {
    if let Some(h) = cons.iter().find(|q| bad(q)) {
      return Some(h.clone());
    }
    let mut vars: BTreeMap<E, (i64, i64)> = BTreeMap::new();
    for q in &cons {
      for (k, n) in &q.co {
        let v = vars.entry(*k).or_insert((0, 0));
        if *n > 0 {
          v.0 += 1
        } else {
          v.1 += 1
        }
      }
    }
    if vars.is_empty() {
      return None;
    }
    let best = *vars.iter().min_by_key(|(_, (p, n))| p * n - p - n).unwrap().0;
    let pos: Vec<&Cons> = cons.iter().filter(|q| q.co.get(&best).is_some_and(|n| *n > 0)).collect();
    let negs: Vec<&Cons> = cons.iter().filter(|q| q.co.get(&best).is_some_and(|n| *n < 0)).collect();
    let mut next: Vec<Cons> = cons.iter().filter(|q| !q.co.contains_key(&best)).cloned().collect();
    for p in &pos {
      for q in &negs {
        let a = p.co[&best];
        let b = -q.co[&best];
        let r = combine(p, b, q, a);
        if !r.co.is_empty() || bad(&r) {
          next.push(r);
        }
      }
    }
    if next.len() > LIMIT {
      return None;
    }
    cons = next;
  }
}

impl<'e> Lin<'e> {
  /// The facts of a context about numbers: (LT a b), (NOT (LT a b)) and a = b.
  pub fn facts_of(&self, cx: &Ctx, c: &Context) -> Vec<Fact> {
    let env = self.env;
    let mut out = vec![];
    for &(f, p) in &c.facts {
      let (h, xs) = match cx.node(f) {
        Node::App(h, xs) => (*h, xs.to_vec()),
        _ => continue,
      };
      let hn = env.terms[h as usize].name.as_str();
      let lt_of = |t: E| -> Option<(E, E)> { (name(env, cx, t) == "LT").then(|| (args(cx, t)[0], args(cx, t)[1])) };
      let not_lt_of = |t: E| -> Option<(E, E)> { (name(env, cx, t) == "NOT").then(|| lt_of(args(cx, t)[0])).flatten() };
      let mut push = |x: E, y: E, kind: Kind, how: How| out.push(Fact { x, y, kind, how: Some(how), m: Poly::new() });
      match hn {
        "holds" => {
          if name(env, cx, xs[0]) == "EQUAL" {
            // (an equation of numbers kept as a fact, not as the context's x = y)
            let ab = args(cx, xs[0]);
            push(ab[0], ab[1], Kind::Eq, How::Equal(p, false));
            push(ab[1], ab[0], Kind::Eq, How::Equal(p, true));
          } else if let Some((x, y)) = lt_of(xs[0]) {
            push(x, y, Kind::Lt, How::Direct(p));
          } else if let Some((x, y)) = not_lt_of(xs[0]) {
            push(x, y, Kind::Le, How::Direct(p));
          }
        }
        "not" if name(env, cx, xs[0]) == "holds" => {
          let t = args(cx, xs[0])[0];
          if let Some((x, y)) = lt_of(t) {
            push(x, y, Kind::Le, How::NhdNot(p));
          } else if let Some((x, y)) = not_lt_of(t) {
            push(x, y, Kind::Lt, How::NotNhd(p));
          }
        }
        "eq" if cx.sort(xs[0]) == env.sort_id("obj") => {
          push(xs[0], xs[1], Kind::Eq, How::Direct(p));
          push(xs[1], xs[0], Kind::Eq, How::Com(p));
        }
        _ => {}
      }
    }
    for q in out.iter_mut() {
      let mut m = Poly::new();
      self.poly(cx, q.x, 1, &mut m);
      self.poly(cx, q.y, -1, &mut m);
      m.retain(|_, n| *n != 0);
      q.m = m;
    }
    out
  }

  fn fact_proof(&self, cx: &mut Ctx, g: E, q: &Fact) -> KResult<P> {
    let env = self.env;
    Ok(match q.how {
      None => env.use_thm(cx, "lin_one", &[], &[("G", g)], None)?,
      Some(How::Direct(p)) => p,
      Some(How::NhdNot(p)) => env.use_thm(cx, "nhd_NOT", &[p], &[], None)?,
      Some(How::NotNhd(p)) => env.use_thm(cx, "NOT_nhd", &[p], &[], None)?,
      Some(How::Com(p)) => env.use_thm(cx, "eqcomd", &[p], &[], None)?,
      Some(How::Equal(p, flip)) => {
        let q = env.use_thm(cx, "holds_EQUAL", &[p], &[], None)?;
        if flip { env.use_thm(cx, "eqcomd", &[q], &[], None)? } else { q }
      }
    })
  }

  /// `G2 -> holds (LT 0 0)` from the facts, G2 = c2.g; or None.
  pub fn search(&self, cx: &mut Ctx, g2: E, facts0: &[Fact]) -> KResult<Option<P>> {
    let one = self.one(cx)?;
    let mut facts = facts0.to_vec();
    facts.push(Fact { x: one, y: one, kind: Kind::Lt, how: None, m: [(one, -1)].into_iter().collect() });
    if facts.len() < 2 {
      return Ok(None);
    }
    let cons: Vec<Cons> = facts
      .iter()
      .enumerate()
      .map(|(i, q)| {
        let sg = if q.kind == Kind::Lt { 1 } else { -1 };
        let mut co = BTreeMap::new();
        let mut cc = 0;
        for (k, n) in &q.m {
          if *n == 0 {
            continue;
          }
          if *k == one {
            cc = sg * n;
          } else {
            co.insert(*k, sg * n);
          }
        }
        Cons { co, c: cc, strict: q.kind == Kind::Lt, comb: [(i, 1)].into_iter().collect() }
      })
      .collect();
    let Some(cert) = refute(cons) else { return Ok(None) };
    let mut comb = cert.comb.clone();
    let one_idx = facts.len() - 1;
    if cert.c > 0 {
      *comb.entry(one_idx).or_insert(0) += cert.c;
    }
    let zero = self.zero(cx)?;
    let mut strict = vec![];
    let mut weak = vec![];
    for (&i, &n) in &comb {
      if n <= 0 {
        continue;
      }
      let q = &facts[i];
      let p = self.fact_proof(cx, g2, q)?;
      let p = if q.how.is_none() {
        p
      } else {
        let my = self.neg(cx, q.y)?;
        let d = self.plus(cx, q.x, my)?;
        let (_, r) = self.ins(cx, d, zero)?;
        let lemma = match q.kind {
          Kind::Lt => "lin_s",
          Kind::Le => "lin_w",
          Kind::Eq => "lin_eq",
        };
        self.env.use_thm(cx, lemma, &[r, p], &[], None)?
      };
      for _ in 0..n {
        if q.kind == Kind::Lt {
          strict.push(p)
        } else {
          weak.push(p)
        }
      }
    }
    if strict.is_empty() {
      return Ok(None);
    }
    let mut acc = *strict.last().unwrap();
    for j in (0..strict.len() - 1).rev() {
      acc = self.env.use_thm(cx, "lin_ss", &[strict[j], acc], &[], None)?;
    }
    for w in weak {
      acc = self.env.use_thm(cx, "lin_sn", &[acc, w], &[], None)?;
    }
    // acc: G2 -> holds (LT A ZERO)
    let c = cx.concl(acc);
    let hold = args(cx, c)[1];
    let lt = args(cx, hold)[0];
    let a = args(cx, lt)[0];
    let (to, r) = self.ins(cx, a, zero)?;
    if to != zero {
      return Ok(None); // (certificate and normaliser disagree: should not happen)
    }
    Ok(Some(self.env.use_thm(cx, "lin_close", &[r, acc], &[], None)?))
  }
}

/// Integer facts and Nat facts the arithmetic may use about atoms, beyond the context's.
pub trait Oracle {
  /// `G -> holds (INTEGERP t)`, or None.
  fn int_proof(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>>;
  /// `G -> holds (NOT (LT t ZERO))` for an atom known to be a Nat, or None.
  fn nonneg(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Option<P>>;
  /// Facts `(x, y, Lt | Le | Eq, G -> holds (LT x y) | holds (NOT (LT x y)) | x = y)`
  /// that cited inequality rules (and `:linear` rules) give about the atom t.
  fn linear_facts(&mut self, cx: &mut Ctx, c: &Context, t: E) -> KResult<Vec<(E, E, Kind, P)>>;
}

fn connected(facts: &[Fact], goal: &[usize], one: E) -> Vec<usize> {
  let keys = |q: &Fact| -> Vec<E> { q.m.keys().copied().filter(|k| *k != one).collect() };
  let mut rel: std::collections::BTreeSet<E> = goal.iter().flat_map(|&i| keys(&facts[i])).collect();
  let mut used: Vec<bool> = (0..facts.len()).map(|i| goal.contains(&i)).collect();
  loop {
    let mut changed = false;
    for (i, q) in facts.iter().enumerate() {
      if !used[i] && keys(q).iter().any(|k| rel.contains(k)) {
        used[i] = true;
        rel.extend(keys(q));
        changed = true;
      }
    }
    if !changed {
      break;
    }
  }
  (0..facts.len()).filter(|&i| used[i]).collect()
}

impl<'e> Lin<'e> {
  /// Nonnegativity facts for the atoms of the facts (ACL2_COUNT, and what the oracle knows).
  fn add_nonneg(&self, cx: &mut Ctx, c2: &Context, facts: &mut Vec<Fact>, o: &mut dyn Oracle) -> KResult<()> {
    let zero = self.zero(cx)?;
    let mut seen = std::collections::BTreeSet::new();
    // (the atoms of the facts, then those the rules' facts bring, which get
    // their nonnegativity but no rules' facts of their own: one round)
    let mut atoms: Vec<(E, bool)> = facts.iter().flat_map(|q| q.m.keys().copied()).map(|x| (x, true)).collect();
    atoms.reverse();
    while let Some((x, rules)) = atoms.pop() {
      if !seen.insert(x) || self.n(cx, x) == "ONE" {
        continue;
      }
      let p = if self.n(cx, x) == "ACL2_COUNT" {
        let a = args(cx, x)[0];
        let p = self.env.use_thm(cx, "ACL2_COUNT_nonneg", &[], &[("a", a)], None)?;
        Some(pf::a1i(self.env, cx, p, c2.g)?)
      } else {
        o.nonneg(cx, c2, x)?
      };
      if let Some(p) = p {
        let mut m = Poly::new();
        self.poly(cx, x, 1, &mut m);
        facts.push(Fact { x, y: zero, kind: Kind::Le, how: Some(How::Direct(p)), m });
      }
      if !rules {
        continue;
      }
      for (a, b, kind, p) in o.linear_facts(cx, c2, x)? {
        // (an equation is a fact both ways round, as in facts_of)
        let both = if kind == Kind::Eq { vec![(a, b, How::Direct(p)), (b, a, How::Com(p))] } else { vec![(a, b, How::Direct(p))] };
        for (a, b, how) in both {
          let mut m = Poly::new();
          self.poly(cx, a, 1, &mut m);
          self.poly(cx, b, -1, &mut m);
          m.retain(|_, n| *n != 0);
          atoms.extend(m.keys().filter(|k| !seen.contains(*k)).map(|&k| (k, false)));
          facts.push(Fact { x: a, y: b, kind, how: Some(how), m });
        }
      }
    }
    Ok(())
  }

  /// Integer tightening: for x < y with x, y integers, the fact not ((y - x) < 1).
  fn tighten(&self, cx: &mut Ctx, c2: &Context, facts: &[Fact], o: &mut dyn Oracle) -> KResult<Vec<Fact>> {
    let mut out = vec![];
    let zero = self.zero(cx)?;
    let one = self.one(cx)?;
    for q in facts {
      if q.kind != Kind::Lt || q.how.is_none() {
        continue;
      }
      if o.int_proof(cx, c2, q.x)?.is_none() || o.int_proof(cx, c2, q.y)?.is_none() {
        continue;
      }
      let mx = self.neg(cx, q.x)?;
      let d = self.plus(cx, q.y, mx)?;
      let Some(id) = o.int_proof(cx, c2, d)? else { continue };
      // 0 < d, by the fact alone
      let fp = self.fact_proof(cx, c2.g, q)?;
      let lt = cx.app_n(self.env, "LT", &[q.x, q.y])?;
      let hl = pf::holds(self.env, cx, lt)?;
      let only = Context { g: c2.g, facts: vec![(hl, fp)], absurd: false };
      let goal = cx.app_n(self.env, "LT", &[zero, d])?;
      let Some(pos) = self.prove_lt(cx, &only, goal, true, o, false)? else { continue };
      let env = self.env;
      let dis = env.use_thm(cx, "INTEGERP_discrete", &[], &[("a", d)], None)?;
      let dis = pf::a1i(env, cx, dis, c2.g)?;
      let hp = env.use_thm(cx, "holds_eqT", &[pos], &[], None)?;
      let both = env.use_thm(cx, "AND_i", &[id, hp], &[], None)?;
      let p = env.use_thm(cx, "IMPLIES_mp", &[dis, both], &[], None)?;
      let mut m = Poly::new();
      self.poly(cx, d, 1, &mut m);
      self.poly(cx, one, -1, &mut m);
      m.retain(|_, n| *n != 0);
      out.push(Fact { x: d, y: one, kind: Kind::Le, how: Some(How::Direct(p)), m });
    }
    Ok(out)
  }

  /// `G2 -> holds (LT 0 0)` from the facts with their atoms' nonnegativity,
  /// tightened over the integers when `int`. The facts read from equations
  /// kept whole (`How::Equal`) are used only when the others do not suffice
  /// (so the proofs that did not need them stay as they were, and as small).
  fn solve(&self, cx: &mut Ctx, c2: &Context, all: Vec<Fact>, o: &mut dyn Oracle, int: bool) -> KResult<Option<P>> {
    let kept = |q: &Fact| matches!(q.how, Some(How::Equal(..)));
    let rest: Vec<Fact> = all.iter().filter(|q| !kept(q)).cloned().collect();
    let tries = if rest.len() == all.len() || rest.is_empty() { vec![all] } else { vec![rest, all] };
    for mut facts in tries {
      self.add_nonneg(cx, c2, &mut facts, o)?;
      let mut r = self.search(cx, c2.g, &facts)?;
      if r.is_none() && int {
        let more = self.tighten(cx, c2, &facts, o)?;
        if !more.is_empty() {
          facts.extend(more);
          r = self.search(cx, c2.g, &facts)?;
        }
      }
      if r.is_some() {
        return Ok(r);
      }
    }
    Ok(None)
  }

  /// `G -> e = T` (want) or `G -> e = NIL` (not want), e = (LT x y), by linear arithmetic; or None.
  pub fn prove_lt(&self, cx: &mut Ctx, c: &Context, e: E, want: bool, o: &mut dyn Oracle, int: bool) -> KResult<Option<P>> {
    let env = self.env;
    let goal = if want { e } else { cx.app_n(env, "NOT", &[e])? };
    let hg = pf::holds(env, cx, goal)?;
    let nhg = pf::not(env, cx, hg)?;
    let c2 = c.extend(env, cx, nhg)?;
    let all = self.facts_of(cx, &c2);
    let ex = args(cx, e);
    let goal_idx: Vec<usize> = all.iter().enumerate().filter(|(_, q)| q.x == ex[0] && q.y == ex[1] && q.kind != Kind::Eq).map(|(i, _)| i).collect();
    if goal_idx.is_empty() {
      return Ok(None);
    }
    let one = self.one(cx)?;
    let facts: Vec<Fact> = connected(&all, &goal_idx, one).into_iter().map(|i| all[i].clone()).collect();
    let r = self.solve(cx, &c2, facts, o, int)?;
    let Some(p00) = r else { return Ok(None) };
    let pg = env.use_thm(cx, "lin_contra", &[p00], &[("p", goal)], None)?;
    Ok(Some(if want {
      let b = env.use_thm(cx, "LT_bool", &[], &[("a", ex[0]), ("b", ex[1])], None)?;
      env.use_thm(cx, "hd_bool", &[b, pg], &[], None)?
    } else {
      env.use_thm(cx, "NOT_e", &[pg], &[], None)?
    }))
  }

  /// `G -> holds p` when the context's arithmetic facts contradict; or None.
  /// A disequality `a != b` of integers is split into `a < b`, `b < a` and
  /// `a = b` (absurd) when the facts alone do not contradict.
  pub fn refute_ctx(&self, cx: &mut Ctx, c: &Context, p: E, o: &mut dyn Oracle) -> KResult<Option<P>> { self.refute_at(cx, c, p, o, 0) }

  fn refute_at(&self, cx: &mut Ctx, c: &Context, p: E, o: &mut dyn Oracle, depth: usize) -> KResult<Option<P>> {
    if let Some(r) = self.refute1(cx, c, p, o)? {
      return Ok(Some(r));
    }
    if depth >= 2 {
      return Ok(None);
    }
    let env = self.env;
    let mut nes = vec![];
    for &(f, fp) in &c.facts {
      if name(env, cx, f) != "not" {
        continue;
      }
      let h = args(cx, f)[0];
      if name(env, cx, h) != "holds" {
        continue;
      }
      let t = args(cx, h)[0];
      if name(env, cx, t) == "EQUAL" {
        let ab = args(cx, t);
        nes.push((ab[0], ab[1], fp));
      }
    }
    // (only disequalities about the atoms of the goal and the arithmetic facts)
    let mut atoms = std::collections::BTreeSet::new();
    {
      let mut m = Poly::new();
      if matches!(name(env, cx, p), "LT") || (name(env, cx, p) == "NOT" && name(env, cx, args(cx, p)[0]) == "LT") {
        let t = if name(env, cx, p) == "NOT" { args(cx, p)[0] } else { p };
        let xy = args(cx, t);
        self.poly(cx, xy[0], 1, &mut m);
        self.poly(cx, xy[1], -1, &mut m);
      }
      if m.is_empty() {
        for q in self.facts_of(cx, c) {
          m.extend(q.m);
        }
      }
      let one = self.one(cx)?;
      atoms.extend(m.keys().copied().filter(|k| *k != one));
    }
    for (a, b, fp) in nes {
      let mut m = Poly::new();
      self.poly(cx, a, 1, &mut m);
      self.poly(cx, b, -1, &mut m);
      if !m.keys().any(|k| atoms.contains(k)) {
        continue;
      }
      let Some(ia) = o.int_proof(cx, c, a)? else { continue };
      let Some(ib) = o.int_proof(cx, c, b)? else { continue };
      let lab = cx.app_n(env, "LT", &[a, b])?;
      let lba = cx.app_n(env, "LT", &[b, a])?;
      let ab = pf::holds(env, cx, lab)?;
      let ba = pf::holds(env, cx, lba)?;
      let c1 = c.extend(env, cx, ab)?;
      let Some(r1) = self.refute_at(cx, &c1, p, o, depth + 1)? else { continue };
      let nab = pf::not(env, cx, ab)?;
      let cn = c.extend(env, cx, nab)?;
      let c2 = cn.extend(env, cx, ba)?;
      let Some(r2) = self.refute_at(cx, &c2, p, o, depth + 1)? else { continue };
      let nba = pf::not(env, cx, ba)?;
      let c3 = cn.extend(env, cx, nba)?;
      let u = |cx: &mut Ctx, n: &str, hs: &[P], sub: &[(&str, E)]| env.use_thm(cx, n, hs, sub, None);
      let lift = |cx: &mut Ctx, q: P| -> KResult<P> {
        let q = u(cx, "anwl", &[q], &[("b", nab)])?;
        u(cx, "anwl", &[q], &[("b", nba)])
      };
      let ra = u(cx, "int_rat", &[ia], &[])?;
      let na = u(cx, "rat_num", &[ra], &[])?;
      let na = lift(cx, na)?;
      let rb = u(cx, "int_rat", &[ib], &[])?;
      let nb = u(cx, "rat_num", &[rb], &[])?;
      let nb = lift(cx, nb)?;
      let h1 = u(cx, "anr", &[], &[("a", c.g), ("b", nab)])?;
      let h1 = u(cx, "anwl", &[h1], &[("b", nba)])?;
      let h2 = u(cx, "anr", &[], &[("a", cn.g), ("b", nba)])?;
      let eqab = trich_eq(env, cx, c3.g, a, b, na, nb, h1, h2)?;
      let ne = u(cx, "nhd_EQUAL", &[fp], &[])?;
      let ne = lift(cx, ne)?;
      let e = pf::eq(env, cx, a, b)?;
      let not_e = pf::not(env, cx, e)?;
      let target = pf::im(env, cx, c3.g, not_e)?;
      let ne = env.conv(cx, target, ne);
      let hp = pf::holds(env, cx, p)?;
      let abs = u(cx, "absurd", &[], &[("a", e), ("b", hp)])?;
      let r3 = u(cx, "sylc", &[abs, ne, eqab], &[])?;
      let inner = u(cx, "casesda", &[r2, r3], &[])?;
      return Ok(Some(u(cx, "casesda", &[r1, inner], &[])?));
    }
    Ok(None)
  }

  fn refute1(&self, cx: &mut Ctx, c: &Context, p: E, o: &mut dyn Oracle) -> KResult<Option<P>> {
    let env = self.env;
    let hp = pf::holds(env, cx, p)?;
    let nhp = pf::not(env, cx, hp)?;
    let c2 = c.extend(env, cx, nhp)?;
    let facts = self.facts_of(cx, &c2);
    if facts.is_empty() {
      return Ok(None);
    }
    let Some(p00) = self.solve(cx, &c2, facts, o, true)? else { return Ok(None) };
    Ok(Some(env.use_thm(cx, "lin_contra", &[p00], &[("p", p)], None)?))
  }

  /// `G -> (EQUAL x y) = T` for numbers x, y with the same normal form; or None.
  pub fn arith_equal(&self, cx: &mut Ctx, g: E, x: E, y: E, nx: P, ny: P) -> KResult<Option<P>> {
    let zero = self.zero(cx)?;
    let (tx, px) = self.ins(cx, x, zero)?;
    let (ty, py) = self.ins(cx, y, zero)?;
    if tx != ty {
      return Ok(None);
    }
    let env = self.env;
    let _ = g; // (the proofs nx, ny carry it)
    let e = env.use_thm(cx, "lin_eqv", &[px, py, nx, ny], &[], None)?;
    let h = env.use_thm(cx, "eq_holds", &[e], &[], None)?;
    let b = env.use_thm(cx, "bool_EQUAL", &[], &[("a", x), ("b", y)], None)?;
    Ok(Some(env.use_thm(cx, "hd_bool", &[b, h], &[], None)?))
  }

  /// Is the polynomial of x - y zero (x and y equal up to the normaliser)?
  pub fn same_poly(&self, cx: &Ctx, x: E, y: E) -> bool {
    let mut m = Poly::new();
    self.poly(cx, x, 1, &mut m);
    self.poly(cx, y, -1, &mut m);
    m.values().all(|n| *n == 0)
  }
}

/// `G -> a = b` for numbers a, b with `~(a < b)` and `~(b < a)`: trichotomy of
/// d = b - a. `na`, `nb`: `G -> holds (ACL2_NUMBERP a|b)`; `h1`: `G -> ~ holds
/// (LT a b)`; `h2`: `G -> ~ holds (LT b a)`. (The JS `trichEq`.)
#[allow(clippy::too_many_arguments)]
pub fn trich_eq(env: &Env, cx: &mut Ctx, g: E, a: E, b: E, na: P, nb: P, h1: P, h2: P) -> KResult<P> {
  let u = |cx: &mut Ctx, n: &str, hs: &[P], sub: &[(&str, E)]| env.use_thm(cx, n, hs, sub, None);
  let a1 = |cx: &mut Ctx, p: P| pf::a1i(env, cx, p, g);
  let zero = cx.app_n(env, "ZERO", &[])?;
  let ma = cx.app_n(env, "UNARY_MINUS", &[a])?;
  let mb = cx.app_n(env, "UNARY_MINUS", &[b])?;
  let d = cx.app_n(env, "BINARY_PLUS", &[b, ma])?;
  let eqtrd = |cx: &mut Ctx, p: P, q: P| -> KResult<P> { Ok(pf::eqtrd(env, cx, Some(p), Some(q))?.unwrap()) };
  // ~ holds x from G -> x = y and G -> ~ holds y
  let not_of = |cx: &mut Ctx, eq: P, h: P| -> KResult<P> {
    let f = u(cx, "nhd_F", &[h], &[])?;
    let e = pf::eqtrd(env, cx, Some(eq), Some(f))?.unwrap();
    let n = u(cx, "NOT_holds", &[e], &[])?;
    u(cx, "NOT_hd", &[n], &[])
  };
  let tri0 = u(cx, "LT_trichotomy", &[], &[("a", d)])?;
  let tri0 = a1(cx, tri0)?;
  let nd = u(cx, "ACL2_NUMBERP_PLUS", &[], &[("a", b), ("b", ma)])?;
  let nd = a1(cx, nd)?;
  let tri = u(cx, "IMPLIES_mp", &[tri0, nd], &[])?;
  // ~(0 < d)
  let ld = u(cx, "LT_diff", &[na], &[("b", b)])?;
  let ld = u(cx, "eqcomd", &[ld], &[])?;
  let n1 = not_of(cx, ld, h1)?;
  // -d = a + (-b), so ~(0 < -d)
  let s1 = u(cx, "neg_sum", &[], &[("p", b), ("d", ma)])?;
  let s1 = a1(cx, s1)?;
  let rmb = pf::refl(env, cx, g, mb)?;
  let nn = u(cx, "neg_negd", &[na], &[])?;
  let s2 = u(cx, "BINARY_PLUSeqd", &[rmb, nn], &[])?;
  let s3 = u(cx, "PLUS_comme", &[], &[("a", mb), ("b", a)])?;
  let s3 = a1(cx, s3)?;
  let negd = eqtrd(cx, s2, s3)?;
  let negd = eqtrd(cx, s1, negd)?;
  let r0 = pf::refl(env, cx, g, zero)?;
  let lt_neg = u(cx, "LTeqd", &[r0, negd], &[])?;
  let lb = u(cx, "LT_diff", &[nb], &[("b", a)])?;
  let lb = u(cx, "eqcomd", &[lb], &[])?;
  let lt_neg = eqtrd(cx, lt_neg, lb)?;
  let n2 = not_of(cx, lt_neg, h2)?;
  let e = cx.app_n(env, "EQUAL", &[d, zero])?;
  let md = cx.app_n(env, "UNARY_MINUS", &[d])?;
  let l = cx.app_n(env, "LT", &[zero, md])?;
  let gt = cx.app_n(env, "LT", &[zero, d])?;
  let or_el = cx.app_n(env, "OR", &[e, l])?;
  let if1 = cx.app_n(env, "IF", &[gt, gt, or_el])?;
  let h_if1 = pf::holds(env, cx, if1)?;
  let t1 = pf::im(env, cx, g, h_if1)?;
  let tri_if = env.conv(cx, t1, tri);
  let q = u(cx, "IF_nmp", &[tri_if, n1], &[])?;
  let if2 = cx.app_n(env, "IF", &[e, e, l])?;
  let h_if2 = pf::holds(env, cx, if2)?;
  let t2 = pf::im(env, cx, g, h_if2)?;
  let q = env.conv(cx, t2, q);
  let he = pf::holds(env, cx, e)?;
  let hl = pf::holds(env, cx, l)?;
  let ne = pf::not(env, cx, he)?;
  let c1 = u(cx, "anr", &[], &[("a", g), ("b", he)])?;
  let abs = u(cx, "absurd", &[], &[("a", hl), ("b", he)])?;
  let w2 = u(cx, "anwl", &[n2], &[("b", ne)])?;
  let wq = u(cx, "anwl", &[q], &[("b", ne)])?;
  let rn = u(cx, "anr", &[], &[("a", g), ("b", ne)])?;
  let hl_p = u(cx, "IF_nmp", &[wq, rn], &[])?;
  let c2 = u(cx, "sylc", &[abs, w2, hl_p], &[])?;
  let q2 = u(cx, "casesda", &[c1, c2], &[])?;
  let pc = u(cx, "PLUS_comme", &[], &[("a", ma), ("b", b)])?;
  let pc = a1(cx, pc)?;
  let he_eq = u(cx, "holds_EQUAL", &[q2], &[])?;
  let d0 = eqtrd(cx, pc, he_eq)?;
  let nn2 = u(cx, "neg_negd", &[na], &[])?;
  let nn2 = u(cx, "eqcomd", &[nn2], &[])?;
  let iu = u(cx, "inv_uniq", &[nb, d0], &[])?;
  eqtrd(cx, nn2, iu)
}

impl<'e> Lin<'e> {
  /// `e = N` (closed) for a sum e whose terms cancel, N its normal form; or None
  /// if nothing cancels. (The JS `sumCancel`.)
  pub fn sum_cancel(&self, cx: &mut Ctx, e: E) -> KResult<Option<(E, P)>> {
    if self.n(cx, e) != "BINARY_PLUS" {
      return Ok(None);
    }
    fn leaves(l: &Lin<'_>, cx: &Ctx, t: E) -> i64 {
      match l.n(cx, t) {
        "BINARY_PLUS" => args(cx, t).iter().map(|&a| leaves(l, cx, a)).sum(),
        "UNARY_MINUS" if matches!(l.n(cx, args(cx, t)[0]), "BINARY_PLUS" | "UNARY_MINUS") => leaves(l, cx, args(cx, t)[0]),
        "FIX" => leaves(l, cx, args(cx, t)[0]),
        "ZERO" => 0,
        _ => 1,
      }
    }
    let mut m = Poly::new();
    self.poly(cx, e, 1, &mut m);
    let total: i64 = m.values().map(|n| n.abs()).sum();
    if total >= leaves(self, cx, e) {
      return Ok(None);
    }
    let zero = self.zero(cx)?;
    let (to, r) = self.ins(cx, e, zero)?;
    // FIX e = e (a sum is a number), and (+ e 0) = FIX e
    let xs = args(cx, e);
    let env = self.env;
    let tru = cx.app_n(env, "tru", &[])?;
    let num = env.use_thm(cx, "ACL2_NUMBERP_PLUS", &[], &[("a", xs[0]), ("b", xs[1])], None)?;
    let num = pf::a1i(env, cx, num, tru)?;
    let fix = env.use_thm(cx, "FIX_num", &[num], &[], None)?;
    let fix = env.use_thm(cx, "trud", &[fix], &[], None)?;
    let fix = env.use_thm(cx, "eqcomi", &[fix], &[], None)?;
    let p0 = env.use_thm(cx, "PLUS_0re", &[], &[("a", e)], None)?;
    let p0 = env.use_thm(cx, "eqcomi", &[p0], &[], None)?;
    let q = self.eqtr(cx, p0, r)?;
    Ok(Some((to, self.eqtr(cx, fix, q)?)))
  }
}

// ---------------------------------------------------------------------------
// ordered sums and products (ACL2's commutativity rules under the loop-stopper)

impl<'e> Lin<'e> {
  /// A numeral, `ONE` or `(+ 1 numeral)`: one summand (its ones are not sorted apart).
  fn numeral(&self, cx: &Ctx, e: E) -> bool {
    match self.n(cx, e) {
      "ONE" => true,
      "BINARY_PLUS" => {
        let xs = args(cx, e);
        self.n(cx, xs[0]) == "ONE" && self.numeral(cx, xs[1])
      }
      _ => false,
    }
  }

  /// The order of the summands of a sorted sum (or the factors of a sorted
  /// product): numerals first; in a sum, positive summands before negated
  /// ones; otherwise the loop-stopper's term order (`rules::term_cmp`), of
  /// the negated term for a negation.
  fn before(&self, cx: &Ctx, sum: bool, a: E, b: E) -> bool {
    let (na, nb) = (self.numeral(cx, a), self.numeral(cx, b));
    if na != nb {
      return na;
    }
    if na {
      return false;
    }
    if sum {
      let neg = |t: E| self.n(cx, t) == "UNARY_MINUS";
      let (ma, mb) = (neg(a), neg(b));
      if ma != mb {
        return !ma;
      }
      if ma {
        return crate::rules::term_lt(cx, args(cx, a)[0], args(cx, b)[0]);
      }
    }
    crate::rules::term_lt(cx, a, b)
  }

  /// `(h a b) = (h a b')` from `pb: b = b'` (closed), h the sum or the product.
  fn cong_r(&self, cx: &mut Ctx, sum: bool, a: E, pb: P) -> KResult<P> {
    let pa = self.eqid(cx, a)?;
    if sum {
      return self.plus_eq(cx, pa, pb);
    }
    let (b, d) = self.sides(cx, pb);
    let t = self.env.use_thm(cx, "BINARY_STAReq", &[], &[("a", a), ("b", a), ("c", b), ("d", d)], None)?;
    let t = self.mp(cx, t, pa)?;
    self.mp(cx, t, pb)
  }

  fn opt_tr(&self, cx: &mut Ctx, p: Option<P>, q: Option<P>) -> KResult<Option<P>> {
    Ok(match (p, q) {
      (Some(p), Some(q)) => Some(self.eqtr(cx, p, q)?),
      (p, None) => p,
      (None, q) => q,
    })
  }

  /// `(h a r) = e'` (closed) for a sorted `r`: `a` moved to its place.
  fn insert(&self, cx: &mut Ctx, sum: bool, a: E, r: E) -> KResult<(E, Option<P>)> {
    let h = if sum { "BINARY_PLUS" } else { "BINARY_STAR" };
    let here = cx.app_n(self.env, h, &[a, r])?;
    if self.n(cx, r) == h && !(sum && self.numeral(cx, r)) {
      let ys = args(cx, r);
      let (b, rest) = (ys[0], ys[1]);
      if !self.before(cx, sum, b, a) {
        return Ok((here, None));
      }
      // (h a (h b rest)) = (h b (h a rest)) = (h b rest')
      let swap = self.env.use_thm(cx, if sum { "PLUS_swap" } else { "STAR_swap" }, &[], &[("a", a), ("b", b), ("c", rest)], None)?;
      let (r2, pr) = self.insert(cx, sum, a, rest)?;
      let q = match pr {
        Some(pr) => Some(self.cong_r(cx, sum, b, pr)?),
        None => None,
      };
      let to = cx.app_n(self.env, h, &[b, r2])?;
      return Ok((to, self.opt_tr(cx, Some(swap), q)?));
    }
    if !self.before(cx, sum, r, a) {
      return Ok((here, None));
    }
    let comm = if sum { "PLUS_comme" } else { "STAR_comme" };
    let p = self.env.use_thm(cx, comm, &[], &[("a", a), ("b", r)], None)?;
    Ok((cx.app_n(self.env, h, &[r, a])?, Some(p)))
  }

  /// `e = e'` (closed) for a sum (or product) `e` whose right-nested
  /// summands (factors) are out of order: `e'` has them sorted, by
  /// commutativity, so that terms differing only in the order of a sum's
  /// summands have one form wherever they occur. None when `e` is sorted, or
  /// is not a right-nested chain (the built-in rules reassociate it first).
  /// A permutation only, so it cannot loop: its result is sorted.
  pub fn sort_chain(&self, cx: &mut Ctx, sum: bool, e: E) -> KResult<Option<(E, P)>> {
    let h = if sum { "BINARY_PLUS" } else { "BINARY_STAR" };
    if self.n(cx, e) != h || (sum && self.numeral(cx, e)) {
      return Ok(None);
    }
    let xs = args(cx, e);
    let (a, r) = (xs[0], xs[1]);
    if self.n(cx, a) == h && !(sum && self.numeral(cx, a)) {
      return Ok(None);
    }
    let (r2, p1) = match self.sort_chain(cx, sum, r)? {
      Some((r2, p)) => (r2, Some(self.cong_r(cx, sum, a, p)?)),
      None => (r, None),
    };
    let (to, p2) = self.insert(cx, sum, a, r2)?;
    Ok(self.opt_tr(cx, p1, p2)?.map(|p| (to, p)))
  }

  /// `e` with every sum and product in it reassociated to the right and
  /// sorted, as the simplifier leaves them (`sort_chain`): the form a term
  /// written in a hint has in the goal (an `:expand` term).
  pub fn arith_form(&self, cx: &mut Ctx, e: E) -> KResult<E> {
    let Node::App(h, xs) = cx.node(e).clone() else { return Ok(e) };
    let mut ys = Vec::with_capacity(xs.len());
    for &x in xs.iter() {
      ys.push(self.arith_form(cx, x)?);
    }
    let e = cx.app(self.env, h, &ys)?;
    let hn = self.n(cx, e);
    let sum = match hn {
      "BINARY_PLUS" => true,
      "BINARY_STAR" => false,
      _ => return Ok(e),
    };
    // ((a + b) + c) is (a + (b + c))
    if self.n(cx, ys[0]) == hn && !(sum && self.numeral(cx, ys[0])) {
      let zs = args(cx, ys[0]);
      let inner = cx.app_n(self.env, hn, &[zs[1], ys[1]])?;
      let inner = self.arith_form(cx, inner)?;
      let e2 = cx.app_n(self.env, hn, &[zs[0], inner])?;
      return self.arith_form(cx, e2);
    }
    Ok(match self.sort_chain(cx, sum, e)? {
      Some((to, _)) => to,
      None => e,
    })
  }
}
