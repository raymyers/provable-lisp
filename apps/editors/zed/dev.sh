#!/bin/sh
# Local development of the Zed extension, without committing.
#
# Zed fetches a grammar from a git commit, so this snapshots the working-tree
# grammar (../tree-sitter-provable-lisp) into a private git repo and writes a
# copy of the extension, pointed at that snapshot, to dev/extension:
#
#   apps/editors/zed/dev.sh          # regenerate, test, snapshot, write the copy
#
# The first time, in Zed: `zed: install dev extension`, and pick
# apps/editors/zed/dev/extension. After later runs: `zed: rebuild dev extension`
# (or the Rebuild button on the extensions page).
set -e
here=$(cd "$(dirname "$0")" && pwd)
grammar=$(cd "$here/../tree-sitter-provable-lisp" && pwd)
dev="$here/dev"

# tree-sitter: from the PATH, or from Nix
ts() {
  if command -v tree-sitter >/dev/null 2>&1; then tree-sitter "$@"
  else PATH=/nix/var/nix/profiles/default/bin:$PATH nix shell --extra-experimental-features 'nix-command flakes' nixpkgs#tree-sitter nixpkgs#nodejs -c tree-sitter "$@"
  fi
}
(cd "$grammar" && ts generate && ts test)

# the grammar snapshot: a git repo of its own, one commit per run
mkdir -p "$dev/grammar"
rsync -a --delete --exclude .git "$grammar/" "$dev/grammar/"
cd "$dev/grammar"
[ -d .git ] || git init -q
git add -A
git -c user.name=dev -c user.email=dev@localhost commit -qm snapshot --allow-empty
rev=$(git rev-parse HEAD)

# the extension copy, its grammar entry pointed at the snapshot
mkdir -p "$dev/extension"
rsync -a --delete --exclude /dev --exclude /target --exclude grammars --exclude extension.wasm --exclude dev.sh "$here/" "$dev/extension/"
sed -n '/^\[grammars\.provable_lisp\]/q;p' "$here/extension.toml" > "$dev/extension/extension.toml"
cat >> "$dev/extension/extension.toml" <<TOML
[grammars.provable_lisp]
repository = "file://$dev/grammar"
rev = "$rev"
TOML
echo "dev extension: $dev/extension (grammar $rev)"
