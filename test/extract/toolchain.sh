#!/bin/sh
# SBCL, to run extracted Common Lisp (ADR 0008), from Nix into a GC-rooted
# test/extract/.toolchain-sbcl; prints the PATH entry to use:
#   export PATH="$(test/extract/toolchain.sh):$PATH"
# Fails (no output, exit 1) without Nix.
set -e
cd "$(dirname "$0")"
export PATH=/nix/var/nix/profiles/default/bin:$PATH
if [ ! -x .toolchain-sbcl/bin/sbcl ]; then
  command -v nix >/dev/null 2>&1 || exit 1
  nix build --extra-experimental-features 'nix-command flakes' nixpkgs#sbcl -o .toolchain-sbcl >&2
fi
echo "$PWD/.toolchain-sbcl/bin"
