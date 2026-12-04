//! The MM0 an item added (`provable check FILE --mm0 NAME`, the editor's "MM0"
//! tab): its statements as in the session's `.mm0` text, and a readable
//! rendering of a theorem's proof, decoded from its MMB proof stream. Each
//! line of the rendering is one step: the theorem applied and what it proves.
//! A subproof used more than once is numbered (`#3`) where it first appears
//! and referred to (`see #3`) after.

use crate::kernel::{Env, StmtInfo};
use mm0b_parser::cmd;
use std::collections::HashMap;
use std::fmt::Write as _;
use std::rc::Rc;

/// An expression of a proof stream.
enum Ex {
  Var(u32),
  Dummy(u32),
  App(u32, Vec<Rc<Ex>>),
}

/// A proof: a theorem applied to its hypotheses' proofs, or a hypothesis.
struct Pf {
  thm: Option<u32>,
  concl: Rc<Ex>,
  kids: Vec<Rc<Pf>>,
}

enum Item {
  E(Rc<Ex>),
  P(Rc<Pf>),
  Co(Rc<Ex>, Rc<Ex>),
}

/// The proof of statement `st` (a theorem), decoded; None when the stream is not the kernel's.
fn decode(env: &Env, st: &StmtInfo<'_>) -> Option<(Rc<Pf>, usize)> {
  let thm = &env.thms[st.id as usize];
  let mut heap: Vec<Item> = (0..thm.args.len() as u32).map(|i| Item::E(Rc::new(Ex::Var(i)))).collect();
  let mut stack: Vec<Item> = vec![];
  let mut pos = 0;
  let mut dummies = 0;
  let mut steps = 0;
  let pe = |x: Option<Item>| match x {
    Some(Item::E(e)) => Some(e),
    _ => None,
  };
  let clone = |x: &Item| match x {
    Item::E(e) => Item::E(e.clone()),
    Item::P(p) => Item::P(p.clone()),
    Item::Co(a, b) => Item::Co(a.clone(), b.clone()),
  };
  while pos < st.body.len() {
    let (c, data, next) = mm0b_parser::parse_cmd(st.body, pos).ok()?;
    pos = next;
    match c {
      0 => break,
      cmd::PROOF_REF => stack.push(clone(heap.get(data as usize)?)),
      cmd::PROOF_DUMMY => {
        let e = Rc::new(Ex::Dummy(dummies));
        dummies += 1;
        heap.push(Item::E(e.clone()));
        stack.push(Item::E(e));
      }
      cmd::PROOF_TERM | cmd::PROOF_TERM_SAVE => {
        let n = env.terms.get(data as usize)?.args.len();
        let mut args = vec![];
        for _ in 0..n {
          args.push(pe(stack.pop())?);
        }
        args.reverse();
        let e = Rc::new(Ex::App(data, args));
        if c == cmd::PROOF_TERM_SAVE {
          heap.push(Item::E(e.clone()));
        }
        stack.push(Item::E(e));
      }
      cmd::PROOF_THM | cmd::PROOF_THM_SAVE => {
        let t = env.thms.get(data as usize)?;
        let concl = pe(stack.pop())?;
        for _ in 0..t.args.len() {
          pe(stack.pop())?;
        }
        let mut kids = vec![];
        for _ in 0..t.hyps.len() {
          match stack.pop()? {
            Item::P(p) => kids.push(p),
            _ => return None,
          }
        }
        kids.reverse();
        steps += 1;
        let p = Rc::new(Pf { thm: Some(data), concl, kids });
        if c == cmd::PROOF_THM_SAVE {
          heap.push(Item::P(p.clone()));
        }
        stack.push(Item::P(p));
      }
      cmd::PROOF_HYP => {
        let e = pe(stack.pop())?;
        heap.push(Item::P(Rc::new(Pf { thm: None, concl: e, kids: vec![] })));
      }
      cmd::PROOF_CONV => {
        let q = match stack.pop()? {
          Item::P(p) => p,
          _ => return None,
        };
        let e1 = pe(stack.pop())?;
        let e2 = q.concl.clone();
        stack.push(Item::P(q));
        stack.push(Item::Co(e1, e2));
      }
      cmd::PROOF_REFL => {
        stack.pop()?;
      }
      cmd::PROOF_SYMM => match stack.pop()? {
        Item::Co(a, b) => stack.push(Item::Co(b, a)),
        _ => return None,
      },
      cmd::PROOF_CONG => match stack.pop()? {
        Item::Co(a, b) => match (&*a, &*b) {
          (Ex::App(_, xs), Ex::App(_, ys)) if xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys).rev() {
              stack.push(Item::Co(x.clone(), y.clone()));
            }
          }
          _ => return None,
        },
        _ => return None,
      },
      cmd::PROOF_UNFOLD => {
        let e = pe(stack.pop())?;
        match stack.pop()? {
          Item::Co(_, b) => stack.push(Item::Co(e, b)),
          _ => return None,
        }
      }
      cmd::PROOF_SAVE => {
        let top = clone(stack.last()?);
        heap.push(top);
      }
      _ => return None,
    }
  }
  match stack.into_iter().rev().find(|x| matches!(x, Item::P(_))) {
    Some(Item::P(p)) => Some((p, steps)),
    _ => None,
  }
}

fn show(env: &Env, var_names: &[String], e: &Ex, top: bool, out: &mut String, cap: usize) {
  if out.len() > cap {
    return;
  }
  match e {
    Ex::Var(i) => out.push_str(var_names.get(*i as usize).map_or("?", |s| s.as_str())),
    Ex::Dummy(i) => {
      let _ = write!(out, ".d{i}");
    }
    Ex::App(t, xs) => {
      let name = &env.terms[*t as usize].name;
      if xs.is_empty() {
        out.push_str(name);
        return;
      }
      if !top {
        out.push('(');
      }
      out.push_str(name);
      for x in xs {
        out.push(' ');
        show(env, var_names, x, false, out, cap);
      }
      if !top {
        out.push(')');
      }
    }
  }
}

/// The proof of theorem statement `st` as indented lines, at most `cap` bytes.
pub fn proof_text(env: &Env, st: &StmtInfo<'_>, cap: usize) -> String {
  let Some((root, steps)) = decode(env, st) else { return format!("  (the proof of {} could not be decoded)\n", st.name) };
  let vn = &env.thms[st.id as usize].var_names;
  // (how often each subproof is used: a shared one gets a number)
  let mut uses: HashMap<*const Pf, usize> = HashMap::new();
  let mut todo = vec![root.clone()];
  while let Some(p) = todo.pop() {
    let n = uses.entry(Rc::as_ptr(&p)).or_insert(0);
    *n += 1;
    if *n == 1 {
      todo.extend(p.kids.iter().cloned());
    }
  }
  let mut out = String::new();
  let _ = writeln!(out, "-- proof of {} ({} steps, {} KB of proof stream):", st.name, steps, st.body.len().div_ceil(1024));
  let mut label: HashMap<*const Pf, usize> = HashMap::new();
  let mut stack: Vec<(Rc<Pf>, usize)> = vec![(root, 0)];
  let mut lines = 0;
  while let Some((p, depth)) = stack.pop() {
    if out.len() > cap {
      let _ = writeln!(out, "... (cut at {} KB, {lines} lines; Download proof gives the whole proof, as `provable check FILE -o CERT` does)", cap / 1024);
      return out;
    }
    lines += 1;
    let pad = "  ".repeat(depth.min(40) + 1);
    let key = Rc::as_ptr(&p);
    if let Some(k) = label.get(&key) {
      let _ = writeln!(out, "{pad}see #{k}");
      continue;
    }
    let mut line = pad.clone();
    match p.thm {
      Some(t) => line.push_str(&env.thms[t as usize].name),
      None => line.push_str("hypothesis"),
    }
    if uses.get(&key).copied().unwrap_or(0) > 1 && !p.kids.is_empty() {
      let k = label.len() + 1;
      label.insert(key, k);
      let _ = write!(line, " #{k}");
    }
    line.push_str(": $ ");
    let mut c = String::new();
    // (`im G x` under a long context `G`, the hypotheses of the case, is `G -> x`)
    match &*p.concl {
      Ex::App(t, xs) if xs.len() == 2 && env.terms[*t as usize].name == "im" => {
        let mut g = String::new();
        show(env, vn, &xs[0], false, &mut g, 64);
        if g.len() > 48 {
          c.push_str("G -> ");
          show(env, vn, &xs[1], false, &mut c, 200);
        } else {
          show(env, vn, &p.concl, true, &mut c, 200);
        }
      }
      _ => show(env, vn, &p.concl, true, &mut c, 200),
    }
    if c.len() > 160 {
      let cut = (0..=160).rev().find(|&i| c.is_char_boundary(i)).unwrap_or(0);
      c.truncate(cut);
      c.push_str(" ..");
    }
    line.push_str(&c);
    line.push_str(" $");
    out.push_str(&line);
    out.push('\n');
    for k in p.kids.iter().rev() {
      stack.push((k.clone(), depth + 1));
    }
  }
  out
}

/// The MM0 view of an item: the statements of `slice` (the unit that checked
/// it), those of `own` (its own statements added elsewhere, as a def admitted
/// on first use), and the proofs of `main` (its theorems), together at most
/// `cap` bytes of proof.
pub fn view(env: &Env, title: &str, slice: &[StmtInfo<'_>], helpers: &[StmtInfo<'_>], own_elsewhere: &[StmtInfo<'_>], main: &[&str], cap: usize) -> String {
  let mut out = String::new();
  let stmt = |out: &mut String, s: &StmtInfo<'_>| {
    match s.mm0 {
      Some(t) => out.push_str(t),
      None => {
        let _ = write!(out, "-- local {} (not in the .mm0 text): {}", if s.thm { "theorem" } else { "def" }, if s.thm { env.describe_thm(s.name) } else { s.name.to_string() });
      }
    }
    out.push('\n');
  };
  let _ = writeln!(out, "-- {title}: the statements its form added, as in the session's .mm0");
  if slice.is_empty() {
    out.push_str("-- (none)\n");
  }
  for s in slice {
    stmt(&mut out, s);
  }
  if !helpers.is_empty() {
    out.push_str("\n-- also added while checking it (type lemmas, pushed clauses, measures, defs on first use):\n");
    for s in helpers {
      stmt(&mut out, s);
    }
  }
  if !own_elsewhere.is_empty() {
    out.push_str("\n-- its statements added while checking a later form (on first use):\n");
    for s in own_elsewhere {
      stmt(&mut out, s);
    }
  }
  let mut left = cap;
  for (i, s) in slice.iter().chain(own_elsewhere).filter(|s| s.thm && main.contains(&s.name)).enumerate() {
    out.push('\n');
    if i == 0 {
      out.push_str("-- Its proofs, from the .mmb: each line is a theorem applied and what it proves, the proofs of its hypotheses under it; `G -> x` is x under the hypotheses G of a case.\n");
    }
    let t = proof_text(env, s, left);
    left = left.saturating_sub(t.len()).max(4096);
    out.push_str(&t);
  }
  out
}
