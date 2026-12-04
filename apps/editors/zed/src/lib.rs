//! Starts Provable Lisp's language server, `provable lsp` (src/provable/src/lsp.rs).
//!
//! `provable` is found, in order: at `lsp.provable.binary.path` in Zed's settings;
//! on the worktree's PATH; built in the worktree (this repository's
//! `src/provable/target/release/provable`).

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result, Worktree};

struct ProvableLisp;

/// Where `provable` is built in a worktree: the crate's manifest, and the binary.
const BUILT: [(&str, &str); 1] = [("src/provable/Cargo.toml", "src/provable/target/release/provable")];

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
        if let Some(command) = worktree.which("provable") {
            return Ok(zed::Command { command, args, env });
        }
        let root = worktree.root_path();
        for (manifest, bin) in BUILT {
            if worktree.read_text_file(manifest).is_ok_and(|t| t.contains("name = \"provable\"")) {
                return Ok(zed::Command { command: format!("{root}/{bin}"), args, env });
            }
        }
        Err("provable not found: build it (cd src/provable && cargo build --release), put it on the PATH, or set lsp.provable.binary.path in Zed's settings".to_string())
    }
}

zed::register_extension!(ProvableLisp);
