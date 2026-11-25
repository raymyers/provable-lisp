// Builds mm0-c (the MM0 verifier, from ../../mm0-c, unmodified) as a
// separate executable for the CLI's verdicts.
use std::path::PathBuf;
use std::process::Command;

fn main() {
  let src = PathBuf::from("../../mm0-c/main.c");
  println!("cargo:rerun-if-changed=../../mm0-c");
  let target = std::env::var("TARGET").unwrap_or_default();
  if target.starts_with("wasm32") {
    return; // the browser build uses mm0-c's own wasm build
  }
  let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("mm0-c");
  let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
  let st = Command::new(&cc).args(["-O2", "-o"]).arg(&out).arg(&src).status().expect("running the C compiler");
  assert!(st.success(), "compiling mm0-c failed");
  println!("cargo:rustc-env=MM0C={}", out.display());
}
