//! Provable Lisp: a typed Lisp whose programs are proved by their theorems. Every proof
//! is checked by Metamath Zero (mm0-c). See
//! `docs/adr/0002-rust-rewrite-and-proof-steps.md`.

pub mod advise;
pub mod ask;
pub mod audit;
pub mod clock;
pub mod doc;
pub mod docs;
pub mod elab;
pub mod eval;
pub mod extract;
pub mod gate;
pub mod hints;
pub mod induct;
pub mod kernel;
pub mod library;
pub mod linear;
pub mod logic;
#[cfg(not(target_arch = "wasm32"))]
pub mod lsp;
pub mod mm0view;
pub mod lossy;
pub mod proofs;
pub mod proof;
pub mod report;
pub mod require;
pub mod rules;
pub mod steps;
pub mod suggest;
pub mod prover;
pub mod syntax;
pub mod testing;
pub mod types;
pub mod typing;
pub mod verify;
pub mod waterfall;
#[cfg(target_arch = "wasm32")]
pub mod web;
