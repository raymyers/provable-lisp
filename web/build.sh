#!/bin/sh
# Builds the editor's generated files: web/canon.wasm (canon for
# wasm32-unknown-unknown) and web/vendor/codemirror.js (the CodeMirror bundle
# of ../../nqthm-repl, built there by its build.sh). mm0-c's wasm build is
# ../wasm/, from ../build.sh.
set -e
cd "$(dirname "$0")"
export PATH="$(../rust/toolchain.sh):$PATH"
(cd ../rust && cargo build --profile web --lib --target wasm32-unknown-unknown)
cp ../rust/target/wasm32-unknown-unknown/web/canon.wasm canon.wasm
mkdir -p vendor
# (a checkout without ../../nqthm-repl's build, as a worktree: the copy there is kept)
if [ -f ../../nqthm-repl/vendor/codemirror.js ]; then cp ../../nqthm-repl/vendor/codemirror.js vendor/codemirror.js
elif [ ! -f vendor/codemirror.js ]; then echo "web/build.sh: ../../nqthm-repl/vendor/codemirror.js is missing: run its build.sh" >&2; exit 1; fi
[ -f ../wasm/mm0c-web.mjs ] || { echo "web/build.sh: ../wasm/mm0c-web.mjs is missing: run ../build.sh" >&2; exit 1; }
ls -l canon.wasm
