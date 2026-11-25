//! Running mm0-c, the MM0 verifier, on an MMB file and its `.mm0` statements.

use std::io::Write;
use std::process::{Command, Stdio};

pub struct Verdict {
  pub ok: bool,
  pub output: String,
}

/// The path of the mm0-c executable built with this crate.
#[cfg(not(target_arch = "wasm32"))]
pub const MM0C: &str = env!("MM0C");

/// Check `mmb` against `mm0` with mm0-c. `dir` is where the files are written.
#[cfg(not(target_arch = "wasm32"))]
pub fn check(mmb: &[u8], mm0: &str, dir: &std::path::Path) -> std::io::Result<Verdict> {
  std::fs::create_dir_all(dir)?;
  let mmb_path = dir.join("session.mmb");
  std::fs::write(&mmb_path, mmb)?;
  std::fs::write(dir.join("session.mm0"), mm0)?;
  let mut child = Command::new(MM0C).arg(&mmb_path).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
  child.stdin.take().unwrap().write_all(mm0.as_bytes())?;
  let out = child.wait_with_output()?;
  let output = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
  let ok = out.status.success() && !output.to_lowercase().contains("error") && !output.to_lowercase().contains("failure");
  Ok(Verdict { ok, output })
}
