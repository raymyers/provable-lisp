#!/usr/bin/env bash
# The whole suggestion benchmark, in every mode (bench/suggest/README.md):
# writes bench/suggest/results-MODE.tsv and prints each mode's summary.
#   bench/suggest/run-all.sh [OLD_CANON]   OLD_CANON: an older binary to compare (its suggestions as printed)
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd); cd "$ROOT"
export PATH="$(rust/toolchain.sh):/nix/store/y4h6rziz1rs4cnxk0jq7q0yqs7vhbrfw-nodejs-18.12.0/bin:/nix/var/nix/profiles/default/bin:$PATH"
if [ -n "${1:-}" ]; then
  node bench/suggest/run.mjs --mode fast --canon "$1" --out bench/suggest/results-old.tsv > /dev/null
  node bench/suggest/run.mjs --mode advise --canon "$1" --out bench/suggest/results-old-advise.tsv > /dev/null
fi
for m in fast full advise; do
  node bench/suggest/run.mjs --mode $m --out bench/suggest/results-$m.tsv > /dev/null
done
