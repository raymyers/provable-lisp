//! Starts Provable Lisp's language server, `canon lsp` (cannon-lisp/rust/src/lsp.rs).
//!
//! `canon` is found, in order: at `lsp.canon.binary.path` in Zed's settings;
//! on the worktree's PATH; built in the worktree (this repository's
//! `cannon-lisp/rust/target/release/canon`, or `rust/target/release/canon`
//! when cannon-lisp itself is the worktree).

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result, Worktree};

struct ProvableLisp;

/// Where `canon` is built in a worktree: the crate's manifest, and the binary.
const BUILT: [(&str, &str); 2] = [("cannon-lisp/rust/Cargo.toml", "cannon-lisp/rust/target/release/canon"), ("rust/Cargo.toml", "rust/target/release/canon")];

impl zed::Extension for ProvableLisp {
    fn new() -> Self {
        ProvableLisp
    }

    fn language_server_command(&mut self, id: &LanguageServerId, worktree: &Worktree) -> Result<zed::Command> {
        let env = worktree.shell_env();
        let binary = LspSettings::for_worktree(id.as_ref(), worktree).ok().and_then(|s| s.binary);
        let args = binary.as_ref().and_then(|b| b.arguments.clone()).unwrap_or_else(|| vec!["lsp".to_string()]);
        if let Some(command) = binary.and_then(|b| b.path) {
            return Ok(zed::Command { command, args, env });
        }
        if let Some(command) = worktree.which("canon") {
            return Ok(zed::Command { command, args, env });
        }
        let root = worktree.root_path();
        for (manifest, bin) in BUILT {
            if worktree.read_text_file(manifest).is_ok_and(|t| t.contains("name = \"canon\"")) {
                return Ok(zed::Command { command: format!("{root}/{bin}"), args, env });
            }
        }
        Err("canon not found: build it (cd cannon-lisp/rust && cargo build --release), put it on the PATH, or set lsp.canon.binary.path in Zed's settings".to_string())
    }
}

zed::register_extension!(ProvableLisp);
