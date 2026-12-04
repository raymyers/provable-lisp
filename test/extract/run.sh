#!/usr/bin/env bash
# Extracted Common Lisp runs as provable run does (ADR 0008): each program
# with a main (test/extract/programs/*.provable, */main.provable, and the spec
# suite's provable run cases) is extracted with -o and run with
# `sbcl --script`, and its stdout must equal `provable run`'s. Without SBCL
# (test/extract/toolchain.sh, from Nix) it prints "extract-run: skipped".
# The last line is "extract-run: N programs run alike" or
# "extract-run: FAILED: ...".
#
#   test/extract/run.sh
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd); cd "$ROOT"
PROVABLE=${PROVABLE:-$ROOT/src/provable/target/release/provable}
sb=$(test/extract/toolchain.sh 2>/dev/null)/sbcl
[ -x "$sb" ] || { echo "extract-run: skipped (no SBCL: test/extract/toolchain.sh needs Nix)"; exit 0; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

# the spec suite's provable run cases, each as files of its own
python3 - "$tmp/spec" <<'PY'
import re, sys, os, glob
root = sys.argv[1]
for f in sorted(glob.glob('test/spec/*.provable')):
    for case in re.split(r'^;;;; case ', open(f).read(), flags=re.M)[1:]:
        name = case.split('\n', 1)[0].split()[0]
        if not re.search(r'^;; \$ provable run main\.provable\s*$', case, re.M):
            continue
        d = os.path.join(root, name); os.makedirs(d)
        cur, files = 'main.provable', {'main.provable': []}
        for line in case.split('\n')[1:]:
            m = re.match(r'^;;; file (\S+)', line)
            if m:
                cur = m.group(1); files[cur] = []; continue
            files[cur].append(line)
        for n, ls in files.items():
            open(os.path.join(d, n), 'w').write('\n'.join(ls) + '\n')
PY

n=0; failed=
for f in test/extract/programs/*.provable test/extract/programs/*/main.provable "$tmp"/spec/*/main.provable; do
  [ -f "$f" ] || continue
  k=$((n + 1)); out=$tmp/out$k; stem=$(basename "$f"); stem=${stem%.*}
  label=${f#"$tmp/"}; label=${label%/main.provable}
  want=$("$PROVABLE" run "$f" 2>&1)
  if ! "$PROVABLE" extract "$f" -o "$out" > /dev/null 2> "$tmp/err"; then
    echo "  FAIL $label: provable extract: $(cat "$tmp/err")"; failed="$failed $label"; n=$k; continue
  fi
  got=$("$sb" --script "$out/$stem.lisp" 2> "$tmp/sberr")
  if [ "$want" = "$got" ]; then echo "  ok   $label"
  else
    echo "  FAIL $label: SBCL's output differs from provable run's"
    diff <(echo "$want") <(echo "$got") | head -8 | sed 's/^/    /'
    grep -v '^;' "$tmp/sberr" | grep . | head -5 | sed 's/^/    /'
    failed="$failed $label"
  fi
  n=$k
done
if [ -n "$failed" ]; then echo "extract-run: FAILED:$failed"; exit 1; fi
echo "extract-run: $n programs run alike"
