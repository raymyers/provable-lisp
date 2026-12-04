#!/usr/bin/env bash
# The whole suggestion benchmark, in every mode (test/bench/suggest/README.md):
# writes test/bench/suggest/results-MODE.tsv and prints each mode's summary.
#   test/bench/suggest/run-all.sh [OLD_PROVABLE]   OLD_PROVABLE: an older binary to compare (its suggestions as printed)
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
export PATH="$(src/provable/toolchain.sh):/nix/store/y4h6rziz1rs4cnxk0jq7q0yqs7vhbrfw-nodejs-18.12.0/bin:/nix/var/nix/profiles/default/bin:$PATH"
if [ -n "${1:-}" ]; then
  node test/bench/suggest/run.mjs --mode fast --provable "$1" --out test/bench/suggest/results-old.tsv > /dev/null
  node test/bench/suggest/run.mjs --mode advise --provable "$1" --out test/bench/suggest/results-old-advise.tsv > /dev/null
fi
for m in fast full advise; do
  node test/bench/suggest/run.mjs --mode $m --out test/bench/suggest/results-$m.tsv > /dev/null
done
