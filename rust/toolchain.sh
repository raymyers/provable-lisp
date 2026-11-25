#!/bin/sh
# Builds a Rust toolchain with the wasm32 target via Nix into ./.toolchain
# (a Nix GC root), and prints the PATH entry to use:
#   export PATH="$(./toolchain.sh):$PATH"
set -e
cd "$(dirname "$0")"
export PATH=/nix/var/nix/profiles/default/bin:$PATH
if [ ! -x .toolchain/bin/cargo ]; then
  nix build --impure --extra-experimental-features 'nix-command flakes' -o .toolchain --expr '
    let f = (builtins.getFlake "github:nix-community/fenix/c0e82cad53833b053f4e1ec2c596cb3b18f00cbf").packages.${builtins.currentSystem};
    in f.combine [ f.stable.cargo f.stable.rustc f.stable.rust-std f.stable.clippy f.stable.rustfmt
                   f.targets.wasm32-unknown-unknown.stable.rust-std ]' >&2
fi
echo "$PWD/.toolchain/bin"
