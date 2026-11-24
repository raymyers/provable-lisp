#!/bin/sh
# Rebuild the static assets of the REPL:
#   nqthm.mmb / nqthm.mm0  - the Nqthm base theory, compiled from theories/nqthm.mm1
#   acl2.mmb / acl2.mm0    - the ACL2 base theory, compiled from theories/acl2.mm1
#   wasm/mm0c-web.*        - mm0-c compiled to WebAssembly
# Needs mm0-rs on PATH (or MM0RS=...), and emcc for the wasm step.
set -e
cd "$(dirname "$0")"
MM0RS=${MM0RS:-mm0-rs}
"$MM0RS" compile -q theories/nqthm.mm1 nqthm.mmb
cp theories/nqthm.mm0 nqthm.mm0
"$MM0RS" compile -q theories/acl2.mm1 acl2.mmb
cp theories/acl2.mm0 acl2.mm0
mkdir -p wasm
if command -v emcc >/dev/null; then
  emcc -O2 ../mm0-c/main.c -o wasm/mm0c-web.mjs \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sINVOKE_RUN=0 \
    -sALLOW_MEMORY_GROWTH=1 -sEXPORTED_RUNTIME_METHODS=FS,callMain
else
  echo "emcc not found; keeping the existing wasm/mm0c-web.*" >&2
fi
