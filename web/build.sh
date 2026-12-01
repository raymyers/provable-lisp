#!/bin/sh
# Builds the editor's generated files, so that web/ is the whole site (serve
# it as it is, from any static host; node web/serve.js does locally):
#   canon.wasm             canon for wasm32-unknown-unknown
#   vendor/codemirror.js   the CodeMirror bundle of ../../nqthm-repl (its build.sh)
#   wasm/                  mm0-c's wasm build, from ../wasm/ (../build.sh)
#   lessons/               the lessons, from ../lessons/typed/ (with the ACL2 license they are adapted under)
#   examples/store-types.lisp, examples/compiler-01.lisp
#                          two examples from ../bench/, with their #lang line
set -e
cd "$(dirname "$0")"
# (CI brings its own Rust with the wasm32 target; locally, Nix does: ../rust/toolchain.sh)
[ -n "${CI:-}" ] || export PATH="$(../rust/toolchain.sh):$PATH"
(cd ../rust && cargo build --profile web --lib --target wasm32-unknown-unknown)
cp ../rust/target/wasm32-unknown-unknown/web/canon.wasm canon.wasm
mkdir -p vendor
# (a checkout without ../../nqthm-repl's build, as a worktree: the copy there is kept)
if [ -f ../../nqthm-repl/vendor/codemirror.js ]; then cp ../../nqthm-repl/vendor/codemirror.js vendor/codemirror.js
elif [ ! -f vendor/codemirror.js ]; then echo "web/build.sh: ../../nqthm-repl/vendor/codemirror.js is missing: run its build.sh" >&2; exit 1; fi
[ -f ../wasm/mm0c-web.mjs ] || { echo "web/build.sh: ../wasm/mm0c-web.mjs is missing: run ../build.sh" >&2; exit 1; }
rm -rf wasm lessons && mkdir -p wasm lessons
cp ../wasm/mm0c-web.mjs ../wasm/mm0c-web.wasm wasm/
cp ../lessons/typed/*.md ../lessons/typed/index.json ../lessons/LICENSE-ACL2 lessons/
{ echo '#lang provable-lisp'; cat ../bench/store/types.canon; } > examples/store-types.lisp
{ echo '#lang provable-lisp'; cat ../bench/compiler/01-remove-one-armed-if.canon; } > examples/compiler-01.lisp
ls -l canon.wasm
