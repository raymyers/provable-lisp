//! The `canon` command:
//!   canon run FILE | check FILE [--verdict] [-o CERT] [--only NAME,...] [--require REQUIRED] [--steps [NAME,...]] [--mm0 NAME] [--suggest fast|full] [--suggest-budget STEPS] | ask FILE 'QUERY' | advise FILE NAME [--candidates] [--budget N]
//!   | audit FILE | explain CODE | guide TOPIC | lsp | convert FILE --to sexpr|pythonic   (ADR 0010)
//!   | extract FILE [--target LANG] [-o DIR]   (LANG: common-lisp, the default; ADR 0008)

use provable::ask::Answer;
use provable::elab::{FileId, FsSource, Program};
use provable::eval::Interp;
use provable::syntax::{pretty, CanonError, Sexp};
use std::path::Path;
use std::process::ExitCode;
use std::rc::Rc;

fn print(x: &Sexp) { println!("{}", pretty(x)); }

/// A name of the command line as canon has it (`doc::name_arg`: a pythonic file's names are read as pythonic).
fn name_arg(file: &str, name: &str) -> String {
  std::fs::read_to_string(file).map_or_else(|_| name.to_string(), |text| provable::doc::name_arg(&text, name))
}

fn load(file: &str) -> provable::syntax::Result<(Program, FileId)> {
  let mut prog = Program::new();
  prog.load_base()?;
  let id = prog.load_file(Path::new(file), &FsSource)?;
  Ok((prog, id))
}

fn check(args: &[String]) -> u8 {
  // (`--steps` takes an optional list of names: the next argument, unless it is a flag or a source file)
  let steps_at = args.iter().position(|a| a == "--steps");
  let steps_names = steps_at.and_then(|i| args.get(i + 1)).filter(|a| !a.starts_with('-') && !a.ends_with(".provable")).cloned();
  let takes_value = |i: usize| ["-o", "--only", "--require", "--mm0", "--suggest", "--suggest-budget"].contains(&args[i - 1].as_str()) || (args[i - 1] == "--steps" && steps_names.is_some());
  let file = args.iter().enumerate().find(|(i, a)| !a.starts_with('-') && (*i == 0 || !takes_value(*i))).map(|(_, a)| a.clone());
  let Some(file) = file else {
    eprintln!("usage: canon check FILE [--verdict] [-o CERT] [--only NAME,...] [--require REQUIRED.provable] [--steps [NAME,...]] [--mm0 NAME] [--suggest fast|full] [--suggest-budget STEPS]");
    return 2;
  };
  // (--suggest full: check a failed theorem's suggestions by trials, within --suggest-budget steps)
  let value = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
  let suggest = match value("--suggest").as_deref() {
    None | Some("fast") => None,
    Some("full") => {
      let mut b = provable::suggest::Budget::check();
      if let Some(n) = value("--suggest-budget") {
        match n.parse() {
          Ok(n) => b.total = n,
          Err(_) => {
            eprintln!("canon check: --suggest-budget takes a number of steps, got {n}");
            return 2;
          }
        }
      }
      Some(b)
    }
    Some(m) => {
      eprintln!("canon check: --suggest takes fast or full, got {m}");
      return 2;
    }
  };
  // (--require: the trial checker, which needs the kernel's verdict)
  let require = args.iter().position(|a| a == "--require").and_then(|i| args.get(i + 1)).cloned();
  let (prog, id) = match load(&file) {
    Ok(x) => x,
    Err(e) => {
      print(&e.to_sexp());
      print(&Sexp::list(vec![Sexp::sym("gate"), Sexp::sym(&file), Sexp::sym("OPEN")]));
      if let Some(req) = &require {
        let base = |p: &str| Path::new(p).file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        print(&Sexp::list(vec![Sexp::sym("require"), Sexp::sym(&base(req)), Sexp::sym(&base(&file)), Sexp::sym("OPEN")]));
      }
      return 1;
    }
  };
  let opts = provable::gate::GateOptions {
    verdict: require.is_some() || args.iter().any(|a| a == "--verdict"),
    cert: args.iter().position(|a| a == "-o").and_then(|i| args.get(i + 1)).cloned(),
    only: args.iter().position(|a| a == "--only").and_then(|i| args.get(i + 1)).map(|s| s.split(',').map(|x| name_arg(&file, x.trim())).filter(|x| !x.is_empty()).collect()),
    session: false,
    steps: steps_at.is_some(),
    mm0: args.iter().position(|a| a == "--mm0").and_then(|i| args.get(i + 1)).cloned(),
    suggest,
  };
  if require.is_some() && opts.only.is_some() {
    eprintln!("canon check: --require checks the whole file, not --only items");
    return 2;
  }
  let r = provable::gate::gate_with(&prog, id, &opts, &mut |x| print(x));
  // (after the normal output: the proof records asked for, then the MM0 view)
  let wanted: Option<Vec<&str>> = steps_names.as_deref().map(|s| s.split(',').map(str::trim).filter(|x| !x.is_empty()).collect());
  for (n, rec) in &r.steps {
    if wanted.as_ref().is_none_or(|w| w.contains(&&**n)) {
      print(rec);
    }
  }
  if let Some(w) = &wanted {
    for n in w.iter().filter(|n| !r.steps.iter().any(|(m, _)| &**m == **n)) {
      print(&Sexp::list(vec![Sexp::sym("proof"), Sexp::sym(n), Sexp::sym(":none"), Sexp::str("no theorem of that name was proved")]));
    }
  }
  // (the MM0 view is text: its lines as strings)
  if let (Some(v), Some(n)) = (&r.mm0, &opts.mm0) {
    let mut l = vec![Sexp::sym("mm0"), Sexp::sym(n)];
    l.extend(v.lines().map(Sexp::str));
    print(&Sexp::list(l));
  }
  if let Some(req) = require {
    return if provable::require::check(&file, &req, r.proven, &mut |x| print(x)) { 0 } else { 1 };
  }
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
  for a in provable::ask::ask_text(&mut prog, id, args.get(1).map(String::as_str).unwrap_or(""))? {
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
  let opts = provable::advise::AdviseOptions { candidates: args.iter().any(|a| a == "--candidates"), budget: budget.unwrap_or(provable::advise::BUDGET) };
  let found = provable::advise::advise(file, &name_arg(file, name), &opts, &mut |x| print(x))?;
  Ok(if found { 0 } else { 1 })
}

fn extract_cmd(args: &[String]) -> Result<u8, CanonError> {
  let value = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
  let takes_value = |i: usize| i > 0 && ["-o", "--target"].contains(&args[i - 1].as_str());
  let pos: Vec<&String> = args.iter().enumerate().filter(|(i, a)| !a.starts_with('-') && !takes_value(*i)).map(|(_, a)| a).collect();
  let [file] = pos[..] else {
    eprintln!("usage: canon extract FILE [--target LANG] [-o DIR]   (LANG: {}; default common-lisp)", provable::extract::language_names().join(", "));
    return Ok(2);
  };
  let lang = value("--target").unwrap_or_else(|| "common-lisp".to_string());
  let out_dir = value("-o");
  let (prog, id) = load(file)?;
  let files = provable::extract::extract(&prog, id, &lang, out_dir.is_some())?;
  match &out_dir {
    Some(dir) => {
      std::fs::create_dir_all(dir).map_err(|e| CanonError::new(file, "E002", format!("cannot create {dir}: {e}")))?;
      for f in &files {
        let p = Path::new(dir).join(&f.name);
        std::fs::write(&p, &f.text).map_err(|e| CanonError::new(file, "E002", format!("cannot write {}: {e}", p.display())))?;
        println!("wrote {}", p.display());
      }
    }
    None => {
      for (k, f) in files.iter().enumerate() {
        if k > 0 {
          println!();
        }
        println!("{}", f.text.trim_end());
      }
    }
  }
  Ok(0)
}

fn main_inner(args: Vec<String>) -> u8 {
  let res = match args.first().map(String::as_str) {
    Some("check") => Ok(check(&args[1..])),
    Some("run") => run(&args[1..]),
    Some("extract") => extract_cmd(&args[1..]),
    Some("ask") => ask_cmd(&args[1..]),
    Some("advise") => advise_cmd(&args[1..]),
    // (a language server on stdin and stdout, for editors)
    Some("lsp") => Ok(provable::lsp::serve()),
    // (the advisor's child process: a check of a scratch copy, read from stdin)
    Some("advise-check") => Ok(provable::advise::check_child(&args[1..])),
    Some("audit") => load(args.get(1).map(String::as_str).unwrap_or("")).and_then(|(mut prog, id)| {
      print(&provable::audit::audit(&mut prog, id)?);
      Ok(0)
    }),
    // (developer aid: the statements of base theorems)
    Some("dev-thm") => {
      let env = provable::kernel::Env::base().expect("base theory");
      for n in &args[1..] {
        println!("{}", env.describe_thm(n));
      }
      Ok(0)
    }
    Some("dev-term") => {
      let env = provable::kernel::Env::base().expect("base theory");
      for n in &args[1..] {
        println!("{n}: {}", if env.has_term(n) { "yes" } else { "no" });
      }
      Ok(0)
    }
    Some("explain") => Ok(match provable::docs::explain(args.get(1).map(String::as_str).unwrap_or("")) {
      Some(page) => {
        print!("{page}");
        0
      }
      None => {
        eprintln!("no code {}", args.get(1).map(String::as_str).unwrap_or(""));
        2
      }
    }),
    // canon convert FILE --to sexpr|pythonic: FILE in that syntax (ADR 0010); to its own, formatted
    Some("convert") => {
      let to = args.iter().position(|a| a == "--to").and_then(|i| args.get(i + 1)).and_then(|s| provable::doc::Syntax::parse(s));
      let file = args.iter().enumerate().skip(1).find(|(i, a)| !a.starts_with('-') && args[i - 1] != "--to").map(|(_, a)| a.clone());
      let (Some(to), Some(file)) = (to, file) else {
        eprintln!("usage: canon convert FILE --to sexpr|pythonic");
        return 2;
      };
      let text = match std::fs::read_to_string(&file) {
        Ok(t) => t,
        Err(e) => {
          eprintln!("canon convert: {file}: {e}");
          return 2;
        }
      };
      let name = Path::new(&file).file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
      provable::doc::convert(&text, &name, to).map(|out| {
        print!("{out}");
        0
      })
    }
    Some("guide") => Ok(match provable::docs::guide(args.get(1).map(String::as_str).unwrap_or("")) {
      Some(g) => {
        print!("{g}");
        0
      }
      None => {
        let topics: Vec<&str> = provable::docs::GUIDES.iter().map(|g| g.0).collect();
        eprintln!("topics: {}", topics.join(", "));
        2
      }
    }),
    _ => {
      eprintln!("usage: canon (run|check|ask|advise|audit|explain|guide|extract|convert|lsp) ...");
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
