// Builds mm0-c (the MM0 verifier, unmodified) as a separate executable for
// the CLI's verdicts. Its source is mm0's, at the revision the repository
// pins: MM0_SRC (the Nix dev shell sets it), else .deps/mm0 at the repository
// root, which ./build.sh fetches.
use std::path::PathBuf;
use std::process::Command;

fn main() {
  println!("cargo:rerun-if-env-changed=MM0_SRC");
  let target = std::env::var("TARGET").unwrap_or_default();
  if target.starts_with("wasm32") {
    return; // the browser build uses mm0-c's own wasm build
  }
  let mm0 = match std::env::var_os("MM0_SRC") {
    Some(p) => PathBuf::from(p),
    None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../.deps/mm0"),
  };
  let src = mm0.join("mm0-c/main.c");
  assert!(src.exists(), "{} is missing: run ./build.sh at the repository root (it fetches mm0 at the pinned revision), or set MM0_SRC to an mm0 checkout", src.display());
  println!("cargo:rerun-if-changed={}", mm0.join("mm0-c").display());
  let out = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("mm0-c");
  let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
  let st = Command::new(&cc).args(["-O2", "-o"]).arg(&out).arg(&src).status().expect("running the C compiler");
  assert!(st.success(), "compiling mm0-c failed");
  println!("cargo:rustc-env=MM0C={}", out.display());
}
