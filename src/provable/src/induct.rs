//! Induction candidates (plan `docs/plans/0003-waterfall-plan.md`, M1.4):
//! the calls of recursive defs in a goal that suggest an induction, ACL2's
//! merging of candidates that change the same variables, its flaw test, and
//! the score that picks one.
//!
//! A candidate is a call `(f a1 .. an)` whose measured argument is a variable
//! (by a lexicographic order: all its value arguments are distinct
//! variables). Its *changed* variables are the variable arguments at the
//! positions some recursive call of `f` changes; its *fixed* variables are the
//! variables of the arguments at the positions no recursive call changes. When
//! `f` recurses once (one recursive call in its body), the candidate also has
//! a *substitution*: each changed variable to the argument the recursive call
//! gives it.
//!
//! - **Merging** (ACL2 "merge-suggestions"): two candidates with
//!   substitutions that change a common variable, and agree on every variable
//!   both change, become one scheme: the case structure of the first (its
//!   primary call) and the union of the substitutions. The induction
//!   hypothesis is then the goal at the merged substitution, the variables the
//!   primary call does not measure generalized ([`Prover::induct_cand`]).
//! - **Flaws** (ACL2's vetoes): a candidate that changes a variable another
//!   candidate holds fixed is flawed, and loses to every unflawed candidate.
//! - **Score**: the fraction of the call's value arguments that the recursion
//!   changes and that are variables (summed over a merged scheme's calls);
//!   then how many; then position in the goal.

use crate::kernel::{Ctx, KResult, Node, VarInfo, E, P};
use crate::logic::Logic;
use crate::prover::Prover;

/// One induction candidate, possibly merged from several calls.
#[derive(Clone, Debug)]
pub struct Cand {
  /// The primary call: its def gives the case structure and the measure.
  pub f: u32,
  pub args: Vec<E>,
  /// The other calls merged into this scheme.
  pub merged: Vec<(u32, Vec<E>)>,
  /// Each changed variable to its value in the recursive call; `None` when a
  /// def of the scheme recurses more than once (such a candidate does not merge).
  pub subst: Option<Vec<(E, E)>>,
  pub changed: Vec<E>,
  pub fixed: Vec<E>,
  pub flawed: bool,
  /// The score, in thousandths: changed variable arguments over value arguments.
  pub score: usize,
  /// How many changed variable arguments.
  pub k: usize,
  /// Position of the (first) call in the goal.
  pub pos: usize,
  /// How many changed variable arguments the primary def's constructor
  /// tests look at: the cases of the scheme decide their shapes.
  pub shapes: usize,
}

impl Cand {
  /// One line for `PROVABLE_WF_DEBUG` and tests: `(f a ..)+(g b ..) score k [flawed]`.
  pub fn show(&self, lg: &Logic, cx: &Ctx) -> String {
    let call = |f: u32, args: &[E]| {
      let mut s = format!("({}", lg.env.terms[f as usize].name);
      for &a in args {
        s.push(' ');
        s.push_str(&lg.env.show(cx, a));
      }
      s.push(')');
      s
    };
    let mut s = call(self.f, &self.args);
    for (g, a) in &self.merged {
      s.push('+');
      s.push_str(&call(*g, a));
    }
    format!("{s} {} {}{}", self.score, self.k, if self.flawed { " flawed" } else { "" })
  }
}

fn is_var(cx: &Ctx, e: E) -> bool { matches!(cx.node(e), Node::Var(_)) }

fn vars_of(cx: &Ctx, e: E, out: &mut Vec<E>) {
  match cx.node(e) {
    Node::Var(_) => {
      if !out.contains(&e) {
        out.push(e)
      }
    }
    Node::App(_, xs) => xs.iter().for_each(|&a| vars_of(cx, a, out)),
    _ => {}
  }
}

fn calls_of(cx: &Ctx, e: E, f: u32, out: &mut Vec<Vec<E>>) {
  if let Node::App(t, xs) = cx.node(e) {
    if *t == f && !out.iter().any(|c| c[..] == xs[..]) {
      out.push(xs.to_vec());
    }
    for &a in xs.iter() {
      calls_of(cx, a, f, out);
    }
  }
}

/// Two candidates merge when both have substitutions, they change a common
/// variable, and agree on every variable both change.
fn mergeable(a: &Cand, b: &Cand) -> bool {
  let (Some(sa), Some(sb)) = (&a.subst, &b.subst) else { return false };
  let mut common = false;
  for (v, t) in sa {
    if let Some((_, u)) = sb.iter().find(|(w, _)| w == v) {
      if t != u {
        return false;
      }
      common = true;
    }
  }
  common
}

impl<'a, 'p> Prover<'a, 'p> {
  /// The induction candidates of a goal `(IMPLIES h .. c)`: the calls of
  /// recursive defs whose measured argument is a variable (by a lexicographic
  /// order: all distinct variables), the conclusion's first, then the
  /// hypotheses' from `nty` on, then the first `nty` (the type hypotheses);
  /// merged, flaws marked, best first (see the module doc).
  pub fn induction_candidates(&mut self, cx: &mut Ctx, goal: E, nty: usize) -> KResult<Vec<Cand>> {
    let imp = self.lg.env.term_id("IMPLIES");
    let mut hyps = vec![];
    let mut g = goal;
    while let Node::App(t, xs) = cx.node(g).clone() {
      if t != imp {
        break;
      }
      hyps.push(xs[0]);
      g = xs[1];
    }
    let mut out: Vec<(u32, Vec<E>)> = vec![];
    fn go(lg: &Logic, cx: &Ctx, e: E, out: &mut Vec<(u32, Vec<E>)>) {
      if let Node::App(f, xs) = cx.node(e) {
        let ok = if let Some(&k) = lg.st.measured.get(f) {
          matches!(cx.node(xs[k]), Node::Var(_))
        } else if lg.st.lex.contains_key(f) || lg.st.explicit.contains_key(f) {
          let nf = lg.st.nfun.get(f).copied().unwrap_or(0);
          xs[nf..].iter().enumerate().all(|(i, a)| matches!(cx.node(*a), Node::Var(_)) && !xs[nf..nf + i].contains(a))
        } else {
          false
        };
        if ok && !out.iter().any(|(g, a)| g == f && a[..] == xs[..]) {
          out.push((*f, xs.to_vec()));
        }
        for &a in xs.iter() {
          go(lg, cx, a, out);
        }
      }
    }
    let nty = nty.min(hyps.len());
    go(self.lg, cx, g, &mut out);
    for &h in hyps[nty..].iter() {
      go(self.lg, cx, h, &mut out);
    }
    for &h in hyps[..nty].iter() {
      go(self.lg, cx, h, &mut out);
    }
    let mut cands = vec![];
    for (i, (f, args)) in out.into_iter().enumerate() {
      cands.push(self.cand(cx, f, args, i)?);
    }
    // (equal scores: the def whose constructor tests look at more of the
    // changed variables is the primary, as its cases decide their shapes;
    // a def's calls on a variable whose shape no case decides stay closed.
    // Position comes last, so that the order of the statement's sides
    // rarely decides the scheme: zip before drop in p58, either way round)
    let by_score = |a: &Cand, b: &Cand| b.score.cmp(&a.score).then(b.k.cmp(&a.k)).then(b.shapes.cmp(&a.shapes)).then(a.pos.cmp(&b.pos));
    cands.sort_by(by_score);
    // merge, best first: the better candidate is the primary
    'merge: loop {
      for i in 0..cands.len() {
        for j in i + 1..cands.len() {
          if mergeable(&cands[i], &cands[j]) {
            let b = cands.remove(j);
            let a = &mut cands[i];
            // (a scheme's case structure is a measured def's: swap in the other if needed)
            if !self.lg.st.measured.contains_key(&a.f) && self.lg.st.measured.contains_key(&b.f) {
              a.merged.push((std::mem::replace(&mut a.f, b.f), std::mem::replace(&mut a.args, b.args)));
              a.shapes = b.shapes;
            } else {
              a.merged.push((b.f, b.args));
            }
            a.merged.extend(b.merged);
            let s = a.subst.as_mut().unwrap();
            for (v, t) in b.subst.unwrap() {
              if !s.iter().any(|(w, _)| *w == v) {
                s.push((v, t));
              }
            }
            for v in b.changed {
              if !a.changed.contains(&v) {
                a.changed.push(v);
              }
            }
            for v in b.fixed {
              if !a.fixed.contains(&v) {
                a.fixed.push(v);
              }
            }
            let ch = a.changed.clone();
            a.fixed.retain(|v| !ch.contains(v));
            a.score += b.score;
            a.k += b.k;
            a.pos = a.pos.min(b.pos);
            continue 'merge;
          }
        }
      }
      break;
    }
    // flaws: a candidate that changes what another holds fixed
    for i in 0..cands.len() {
      cands[i].flawed = (0..cands.len()).any(|j| j != i && cands[i].changed.iter().any(|v| cands[j].fixed.contains(v)));
    }
    cands.sort_by(|a, b| a.flawed.cmp(&b.flawed).then(by_score(a, b)));
    Ok(cands)
  }

  /// The candidate of one call `(f args)`, at position `pos` in the goal.
  pub(crate) fn cand(&mut self, cx: &mut Ctx, f: u32, args: Vec<E>, pos: usize) -> KResult<Cand> {
    let ch = self.changing(f)?;
    let nf = self.lg.st.nfun.get(&f).copied().unwrap_or(0);
    let nv = args.len().saturating_sub(nf).max(1);
    let changes = |j: usize| j >= nf && ch.get(j).copied().unwrap_or(false);
    let mut changed = vec![];
    let mut fixed = vec![];
    for (j, &a) in args.iter().enumerate() {
      if changes(j) && is_var(cx, a) {
        if !changed.contains(&a) {
          changed.push(a);
        }
      } else if !changes(j) {
        vars_of(cx, a, &mut fixed);
      }
    }
    fixed.retain(|v| !changed.contains(v));
    let k = (nf..args.len()).filter(|&j| changes(j) && is_var(cx, args[j])).count();
    let subst = self.recursion_subst(cx, f, &args, &ch)?;
    let tested = self.shape_tested(f)?;
    let shapes = (nf..args.len()).filter(|&j| changes(j) && is_var(cx, args[j]) && tested.get(j).copied().unwrap_or(false)).count();
    Ok(Cand { f, args, merged: vec![], subst, changed, fixed, flawed: false, score: k * 1000 / nv, k, pos, shapes })
  }

  /// For recursive def `f`: per argument position, whether a constructor
  /// test of its body (`(CONSP x)`, a tag comparison) looks at that argument.
  pub fn shape_tested(&mut self, f: u32) -> KResult<Vec<bool>> {
    self.refresh_defs();
    let Some(&def_thm) = self.st.rec_defs.get(&f) else { return Ok(vec![]) };
    let env = &self.lg.env;
    let thm = &env.thms[def_thm as usize];
    let n = thm.nfree();
    let vars: Vec<VarInfo> = thm.var_names[..n].iter().enumerate().map(|(i, nm)| VarInfo { name: nm.clone(), sort: thm.args[i].sort, bound: false }).collect();
    let mut cx2 = Ctx::new(env, vars);
    let formals: Vec<E> = (0..n).map(|i| cx2.var(i)).collect();
    let sub: Vec<(&str, E)> = thm.var_names.iter().map(|s| s.as_str()).zip(formals.iter().copied()).collect();
    let eqn = env.use_thm(&mut cx2, &thm.name.clone(), &[], &sub, None)?;
    let body = cx2.concl_rhs(eqn, env);
    let if_t = env.term_id("IF");
    let mut tests = vec![];
    fn ifs(cx: &Ctx, e: E, if_t: u32, out: &mut Vec<E>) {
      if let Node::App(t, xs) = cx.node(e) {
        if *t == if_t {
          out.push(xs[0]);
        }
        xs.iter().for_each(|&a| ifs(cx, a, if_t, out));
      }
    }
    ifs(&cx2, body, if_t, &mut tests);
    let mut seen = vec![];
    for t in tests {
      if self.is_shape_test(&cx2, t) {
        vars_of(&cx2, t, &mut seen);
      }
    }
    Ok(formals.iter().map(|v| seen.contains(v)).collect())
  }

  /// When `f` recurses once: each changed variable argument of `(f args)` to
  /// its value in the recursive call (the defining equation at `args`).
  fn recursion_subst(&mut self, cx: &mut Ctx, f: u32, args: &[E], ch: &[bool]) -> KResult<Option<Vec<(E, E)>>> {
    let Some(&def_thm) = self.st.rec_defs.get(&f) else { return Ok(None) };
    let env = &self.lg.env;
    let thm = &env.thms[def_thm as usize];
    if thm.nfree() != args.len() {
      return Ok(None);
    }
    let sub: Vec<(String, E)> = thm.var_names.iter().cloned().zip(args.iter().copied()).collect();
    let sub: Vec<(&str, E)> = sub.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let eqn = env.use_thm(cx, &thm.name.clone(), &[], &sub, None)?;
    let body = cx.concl_rhs(eqn, env);
    // (the calls of f in the body, not those inside the arguments: `(app xs (app ys zs))`)
    fn rec_calls(cx: &Ctx, e: E, f: u32, args: &[E], out: &mut Vec<Vec<E>>) {
      if args.contains(&e) {
        return;
      }
      if let Node::App(t, xs) = cx.node(e) {
        if *t == f && !out.iter().any(|c| c[..] == xs[..]) {
          out.push(xs.to_vec());
        }
        for &a in xs.iter() {
          rec_calls(cx, a, f, args, out);
        }
      }
    }
    let mut calls = vec![];
    rec_calls(cx, body, f, args, &mut calls);
    let [call] = &calls[..] else { return Ok(None) };
    let lam = self.lg.env.term_id("lam");
    fn binder(cx: &Ctx, e: E, lam: u32) -> bool { matches!(cx.node(e), Node::App(t, xs) if *t == lam || xs.iter().any(|&a| binder(cx, a, lam))) }
    let mut s = vec![];
    for (j, &a) in args.iter().enumerate() {
      if ch.get(j).copied().unwrap_or(false) && is_var(cx, a) && !s.iter().any(|&(v, _)| v == a) {
        if binder(cx, call[j], lam) {
          return Ok(None);
        }
        s.push((a, call[j]));
      }
    }
    Ok(Some(s))
  }

  /// For recursive def `f`: per argument position, whether some recursive
  /// call changes it (its controllers and accumulators).
  pub fn changing(&mut self, f: u32) -> KResult<Vec<bool>> {
    self.refresh_defs();
    let Some(&def_thm) = self.st.rec_defs.get(&f) else { return Ok(vec![]) };
    let env = &self.lg.env;
    let thm = &env.thms[def_thm as usize];
    let n = thm.nfree();
    let vars: Vec<VarInfo> = thm.var_names[..n].iter().enumerate().map(|(i, nm)| VarInfo { name: nm.clone(), sort: thm.args[i].sort, bound: false }).collect();
    let mut cx2 = Ctx::new(env, vars);
    let formals: Vec<E> = (0..n).map(|i| cx2.var(i)).collect();
    let sub: Vec<(&str, E)> = thm.var_names.iter().map(|s| s.as_str()).zip(formals.iter().copied()).collect();
    let eqn = env.use_thm(&mut cx2, &thm.name.clone(), &[], &sub, None)?;
    let body = cx2.concl_rhs(eqn, env);
    let mut calls = vec![];
    calls_of(&cx2, body, f, &mut calls);
    Ok((0..n).map(|i| calls.iter().any(|c| c.get(i) != Some(&formals[i]))).collect())
  }

  /// Induction on `goal` by the scheme `c`. A merged scheme is the primary
  /// call's induction with the induction hypothesis at the merged
  /// substitution (as an `(ih ..)` citation over the goal's variables).
  pub fn induct_cand(&mut self, cx: &mut Ctx, goal: E, c: &Cand) -> KResult<Result<P, E>> {
    let Some(s) = c.subst.as_ref().filter(|_| !c.merged.is_empty()) else { return self.induct_def(cx, goal, c.f, &c.args) };
    let mut vars = vec![];
    vars_of(cx, goal, &mut vars);
    let cite: Vec<E> = vars.iter().map(|v| s.iter().find(|(w, _)| w == v).map_or(*v, |&(_, t)| t)).collect();
    let saved = (std::mem::replace(&mut self.st.ih_vars, vars), std::mem::replace(&mut self.st.ih_cites, vec![(cite, vec![])]));
    let r = self.induct_def(cx, goal, c.f, &c.args);
    (self.st.ih_vars, self.st.ih_cites) = saved;
    r
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::elab::{Program, Source};
  use crate::logic::mangle;
  use std::path::{Path, PathBuf};

  struct Mem(String);
  impl Source for Mem {
    fn read(&self, _: &Path) -> Option<String> { Some(self.0.clone()) }
  }

  /// The candidates of each property's statement `(IMPLIES (type hypotheses) body)`, shown.
  fn candidates(src: &str, names: &[&str]) -> Vec<Vec<String>> {
    let mut prog = Program::new();
    prog.load_base().unwrap();
    prog.load_file(&PathBuf::from("/t/main.provable"), &Mem(src.into())).unwrap();
    let mut lg = Logic::new(&prog).unwrap();
    let mut out = vec![];
    for name in names {
      let p = prog.props[*name].clone();
      let obj = lg.obj();
      let vars: Vec<VarInfo> = p.params.iter().map(|q| VarInfo { name: mangle(&q.name), sort: obj, bound: false }).collect();
      let mut cx = Ctx::new(&lg.env, vars);
      let sc: Vec<_> = p.params.iter().enumerate().map(|(i, q)| (q.name.clone(), cx.var(i))).collect();
      let mut calls = vec![];
      crate::elab::walk(&p.body, &mut |x| {
        if let crate::elab::ExprK::Call { name, .. } = &x.k {
          calls.push(name.clone());
        }
      });
      for c in calls {
        lg.admit(&c).unwrap();
      }
      let mut hyps = vec![];
      for (i, q) in p.params.iter().enumerate() {
        let v = cx.var(i);
        if let Some(h) = lg.type_hyp(&mut cx, &q.ty, v).unwrap() {
          hyps.push(h);
        }
      }
      let mut goal = lg.term(&mut cx, &p.body, &sc, &[]).unwrap();
      for &h in hyps.iter().rev() {
        goal = cx.app_n(&lg.env, "IMPLIES", &[h, goal]).unwrap();
      }
      let mut pr = Prover::new(&mut lg);
      let cands = pr.induction_candidates(&mut cx, goal, hyps.len()).unwrap();
      out.push(cands.iter().map(|c| c.show(pr.lg, &cx)).collect());
    }
    out
  }

  const DEFS: &str = "
    (defun app ((xs (List Nat)) (ys (List Nat))) (List Nat) (match xs (nil ys) ((cons h t) (cons h (app t ys)))))
    (defun ln ((xs (List Nat))) Nat (match xs (nil 0) ((cons _ t) (+ 1 (ln t)))))
    (defun take ((n Nat) (xs (List Nat))) (List Nat)
      (if (= n 0) nil (match xs (nil nil) ((cons h t) (cons h (take (- n 1) t))))))
    (defun drop ((n Nat) (xs (List Nat))) (List Nat)
      (if (= n 0) xs (match xs (nil nil) ((cons h t) (drop (- n 1) t)))))
    (defun zip ((xs (List Nat)) (ys (List Nat))) (List Nat)
      (match xs (nil nil) ((cons x xt) (match ys (nil nil) ((cons y yt) (cons (+ x y) (zip xt yt)))))))
    (defun count ((n Nat) (xs (List Nat))) Nat
      (match xs (nil 0) ((cons h t) (if (= n h) (+ 1 (count n t)) (count n t)))))
    (deftype Tree leaf (node (l Tree) (r Tree)))
    (defun nodes ((t Tree)) Nat (match t (leaf 0) ((node l r) (+ 1 (+ (nodes l) (nodes r))))))
    (defun mirror ((t Tree)) Tree (match t (leaf leaf) ((node l r) (node (mirror r) (mirror l)))))
    (defthm app-assoc ((xs (List Nat)) (ys (List Nat)) (zs (List Nat)))
      (= (app (app xs ys) zs) (app xs (app ys zs))))
    (defthm drop-take ((n Nat) (m Nat) (xs (List Nat)))
      (= (drop n (take m xs)) (take (- m n) (drop n xs))))
    (defthm take-zip ((n Nat) (xs (List Nat)) (ys (List Nat)))
      (= (take n (zip xs ys)) (zip (take n xs) (take n ys))))
    (defthm count-take ((n Nat) (xs (List Nat)) (ys (List Nat)))
      (= (+ (ln (take n ys)) (count n xs)) (+ (count n xs) (ln (take n ys)))))
    (defthm nodes-mirror ((t Tree)) (= (nodes (mirror t)) (nodes t)))";

  #[test]
  fn candidates_merged_flawed_scored() {
    let got = candidates(DEFS, &["app-assoc", "drop-take", "take-zip", "count-take", "nodes-mirror"]);
    // (the type predicates of the variables, `p_List_Nat`, are recursive defs and candidates too)
    let want: &[&[&str]] = &[
      // the calls on xs merge; (app ys zs) changes ys, which they hold fixed; so does
      // (p_List_Nat zs), as (app ys zs) holds zs fixed
      &["(p_List_Nat xs)+(c_app xs ys)+(c_app xs c_app ys zs) 2000 3", "(p_List_Nat ys)+(c_app ys zs) 1500 2 flawed", "(p_List_Nat zs) 1000 1 flawed"],
      // take and drop both step xs to its tail: one scheme (p57)
      &["(c_take m xs)+(c_drop n xs)+(p_List_Nat xs) 3000 5"],
      // zip and the takes: n, xs and ys step together (p82)
      &["(c_zip xs ys)+(c_take n xs)+(c_take n ys)+(p_List_Nat xs)+(p_List_Nat ys) 5000 8"],
      // (take n ys) scores higher but changes n, which (count n xs) holds fixed
      &["(p_List_Nat xs)+(c_count n xs) 1500 2", "(c_take n ys)+(p_List_Nat ys) 2000 3 flawed"],
      // two recursive calls: no substitution, nothing merges; by position
      &["(c_mirror t) 1000 1", "(c_nodes t) 1000 1", "(p_Tree t) 1000 1"],
    ];
    assert_eq!(got.len(), want.len());
    for (g, w) in got.iter().zip(want) {
      assert_eq!(g, w);
    }
  }
}
