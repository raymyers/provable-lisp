//! The `canon` command:
//!   canon run FILE | check FILE [--verdict] [-o CERT] [--only NAME,...] | ask FILE 'QUERY' | advise FILE NAME [--candidates] [--budget N]
//!   | audit SPEC | explain CODE | guide TOPIC

use canon::ask::{ask, Answer};
use canon::elab::{FileId, FsSource, Program};
use canon::eval::Interp;
use canon::syntax::{pretty, read, CanonError, Sexp};
use std::path::Path;
use std::process::ExitCode;
use std::rc::Rc;

fn print(x: &Sexp) { println!("{}", pretty(x)); }

fn load(file: &str) -> canon::syntax::Result<(Program, FileId)> {
  let mut prog = Program::new();
  prog.load_base()?;
  let id = prog.load_file(Path::new(file), &FsSource)?;
  Ok((prog, id))
}

fn check(args: &[String]) -> u8 {
  let file = args.iter().enumerate().find(|(i, a)| !a.starts_with('-') && (*i == 0 || (args[i - 1] != "-o" && args[i - 1] != "--only"))).map(|(_, a)| a.clone());
  let Some(file) = file else {
    eprintln!("usage: canon check FILE [--verdict] [-o CERT] [--only NAME,...]");
    return 2;
  };
  let (prog, id) = match load(&file) {
    Ok(x) => x,
    Err(e) => {
      print(&e.to_sexp());
      print(&Sexp::list(vec![Sexp::sym("gate"), Sexp::sym(&file), Sexp::sym("SPEC-OPEN")]));
      return 1;
    }
  };
  let opts = canon::gate::GateOptions {
    verdict: args.iter().any(|a| a == "--verdict"),
    cert: args.iter().position(|a| a == "-o").and_then(|i| args.get(i + 1)).cloned(),
    only: args.iter().position(|a| a == "--only").and_then(|i| args.get(i + 1)).map(|s| s.split(',').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()).collect()),
  };
  let r = canon::gate::gate_with(&prog, id, &opts, &mut |x| print(x));
  if r.proven { 0 } else { 1 }
}

fn run(args: &[String]) -> Result<u8, CanonError> {
  let (prog, _) = load(args.first().map(String::as_str).unwrap_or(""))?;
  if !prog.defs.contains_key("main") {
    return Err(CanonError::new("main", "E002", format!("{} has no main", args[0])));
  }
  Interp::new(&prog).call("main", vec![], vec![])?;
  Ok(0)
}

fn ask_cmd(args: &[String]) -> Result<u8, CanonError> {
  let (mut prog, id) = load(args.first().map(String::as_str).unwrap_or(""))?;
  let q = read(args.get(1).map(String::as_str).unwrap_or(""), "query")?;
  if q.len() != 1 {
    return Err(CanonError::new("query", "E001", "ask takes one query, such as (eval term)"));
  }
  for a in ask(&mut prog, id, &q[0])? {
    match a {
      Answer::Sexp(x) => print(&x),
      Answer::Text(s) => println!("{s}"),
    }
  }
  Ok(0)
}

fn advise_cmd(args: &[String]) -> Result<u8, CanonError> {
  let pos: Vec<&String> = args.iter().enumerate().filter(|(i, a)| !a.starts_with("--") && (*i == 0 || args[i - 1] != "--budget")).map(|(_, a)| a).collect();
  let budget = args.iter().position(|a| a == "--budget").and_then(|i| args.get(i + 1)).and_then(|n| n.parse().ok());
  let [file, name] = pos[..] else {
    eprintln!("usage: canon advise FILE NAME [--candidates] [--budget N]");
    return Ok(2);
  };
  let opts = canon::advise::AdviseOptions { candidates: args.iter().any(|a| a == "--candidates"), budget: budget.unwrap_or(canon::advise::BUDGET) };
  let found = canon::advise::advise(file, name, &opts, &mut |x| print(x))?;
  Ok(if found { 0 } else { 1 })
}

fn main_inner(args: Vec<String>) -> u8 {
  let res = match args.first().map(String::as_str) {
    Some("check") => Ok(check(&args[1..])),
    Some("run") => run(&args[1..]),
    Some("ask") => ask_cmd(&args[1..]),
    Some("advise") => advise_cmd(&args[1..]),
    // (the advisor's child process: a check of a scratch copy, read from stdin)
    Some("advise-check") => Ok(canon::advise::check_child(&args[1..])),
    Some("audit") => load(args.get(1).map(String::as_str).unwrap_or("")).and_then(|(mut prog, id)| {
      print(&canon::audit::audit(&mut prog, id)?);
      Ok(0)
    }),
    // (developer aid: the statements of base theorems)
    Some("dev-thm") => {
      let env = canon::kernel::Env::base().expect("base theory");
      for n in &args[1..] {
        println!("{}", env.describe_thm(n));
      }
      Ok(0)
    }
    Some("dev-term") => {
      let env = canon::kernel::Env::base().expect("base theory");
      for n in &args[1..] {
        println!("{n}: {}", if env.has_term(n) { "yes" } else { "no" });
      }
      Ok(0)
    }
    Some("explain") => Ok(match canon::docs::explain(args.get(1).map(String::as_str).unwrap_or("")) {
      Some(page) => {
        print!("{page}");
        0
      }
      None => {
        eprintln!("no code {}", args.get(1).map(String::as_str).unwrap_or(""));
        2
      }
    }),
    Some("guide") => Ok(match canon::docs::guide(args.get(1).map(String::as_str).unwrap_or("")) {
      Some(g) => {
        print!("{g}");
        0
      }
      None => {
        let topics: Vec<&str> = canon::docs::GUIDES.iter().map(|g| g.0).collect();
        eprintln!("topics: {}", topics.join(", "));
        2
      }
    }),
    _ => {
      eprintln!("usage: canon (run|check|ask|advise|audit|explain|guide) ...");
      Ok(2)
    }
  };
  match res {
    Ok(c) => c,
    Err(e) => {
      print(&e.to_sexp());
      1
    }
  }
}

fn main() -> ExitCode {
  let args: Vec<String> = std::env::args().skip(1).collect();
  // a large stack: evaluation and proofs recurse deeply
  let h = std::thread::Builder::new().stack_size(1 << 30).spawn(move || main_inner(args)).unwrap();
  let _ = Rc::new(());
  ExitCode::from(h.join().unwrap_or(101))
}
