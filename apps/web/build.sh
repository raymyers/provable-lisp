#!/bin/sh
# Builds the editor's generated files, so that apps/web/ is the whole site
# (serve it as it is, from any static host; node apps/web/serve.js does locally):
#   provable.wasm             provable for wasm32-unknown-unknown
#   vendor/codemirror.js   the CodeMirror bundle, from vendor-src/ (npm; kept if npm is missing)
#   wasm/                  mm0-c's wasm build (the root build.sh writes it here)
#   lessons/               the lessons, from docs/lessons/typed/, each in sexpr and in pythonic (lesson-build.mjs;
#                          with the ACL2 license they are adapted under)
#   examples/store-types.provable, examples/compiler-01.provable
#                          two examples from test/bench/, with their #lang line
set -e
cd "$(dirname "$0")"
ROOT=../..
# (CI brings its own Rust with the wasm32 target; locally, Nix does: src/provable/toolchain.sh)
[ -n "${CI:-}" ] || export PATH="$($ROOT/src/provable/toolchain.sh):$PATH"
(cd $ROOT/src/provable && cargo build --profile web --lib --target wasm32-unknown-unknown)
cp $ROOT/src/provable/target/wasm32-unknown-unknown/web/provable.wasm provable.wasm
if command -v npm >/dev/null; then
  (cd vendor-src && npm ci --no-audit --no-fund && npm run build)
elif [ ! -f vendor/codemirror.js ]; then echo "apps/web/build.sh: vendor/codemirror.js is missing and npm is not found" >&2; exit 1; fi
[ -f wasm/mm0c-web.mjs ] || { echo "apps/web/build.sh: wasm/mm0c-web.mjs is missing: run the root build.sh" >&2; exit 1; }
rm -rf lessons && mkdir -p lessons
cp $ROOT/docs/lessons/LICENSE-ACL2 lessons/
node lesson-build.mjs $ROOT/docs/lessons/typed lessons
{ echo '#lang provable-lisp'; cat $ROOT/test/bench/store/types.provable; } > examples/store-types.provable
{ echo '#lang provable-lisp'; cat $ROOT/test/bench/compiler/01-remove-one-armed-if.provable; } > examples/compiler-01.provable
ls -l provable.wasm
