#!/bin/sh
# Rebuild the generated assets:
#   src/theories/acl2.mmb    the ACL2 base theory, compiled from src/theories/acl2.mm1
#                            (provable's trusted base; gitignored)
#   apps/web/wasm/mm0c-web.* mm0-c compiled to WebAssembly (for the page, its worker, and Node)
# mm0 (mm0-rs, mm0-c) is a dependency at a pinned revision, MM0_REV below; keep
# it the same as in src/provable/Cargo.toml and flake.nix. Its source is MM0_SRC
# (the Nix dev shell sets it), else .deps/mm0, fetched here. mm0-rs is MM0RS,
# else on the PATH, else built from that source. emcc is needed for the wasm step.
set -e
cd "$(dirname "$0")"
MM0_REV=0d414c0bfdaaeb7fea571895127abc1fa5a3d956
if [ -z "${MM0_SRC:-}" ]; then
  MM0_SRC=$PWD/.deps/mm0
  if [ "$(git -C "$MM0_SRC" rev-parse HEAD 2>/dev/null)" != "$MM0_REV" ]; then
    rm -rf "$MM0_SRC" && git init -q "$MM0_SRC"
    git -C "$MM0_SRC" fetch -q --depth 1 https://github.com/digama0/mm0 "$MM0_REV"
    git -C "$MM0_SRC" checkout -q FETCH_HEAD
  fi
fi
if [ -z "${MM0RS:-}" ]; then
  if command -v mm0-rs >/dev/null; then MM0RS=mm0-rs
  else
    cargo build -q --release --manifest-path "$MM0_SRC/mm0-rs/Cargo.toml" --target-dir .deps/target --bin mm0-rs
    MM0RS=$PWD/.deps/target/release/mm0-rs
  fi
fi
"$MM0RS" compile -q src/theories/acl2.mm1 src/theories/acl2.mmb
mkdir -p apps/web/wasm
if command -v emcc >/dev/null; then
  emcc -O2 "$MM0_SRC/mm0-c/main.c" -o apps/web/wasm/mm0c-web.mjs \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web,worker,node -sINVOKE_RUN=0 \
    -sALLOW_MEMORY_GROWTH=1 -sEXPORTED_RUNTIME_METHODS=FS,callMain
else
  echo "emcc not found; keeping the existing apps/web/wasm/mm0c-web.*" >&2
fi
