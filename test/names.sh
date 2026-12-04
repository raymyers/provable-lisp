#!/usr/bin/env bash
# The old names stay gone (docs/plans/0006-rename-to-provable.md, stage 9):
#   - no tracked file's path or text says canon or cannon (`canonical` and
#     `canonicalize` are English and pass), outside the allow list below;
#   - no tracked `.canon` file;
#   - a `.lisp` file is Common Lisp or ACL2: only the files listed below.
# Prints "names: ok" or the offenders, and exits 1 on them.
set -u
cd "$(cd "$(dirname "$0")/.." && pwd)"
# Allowed to keep the old names: the records of what was done under them
# (accepted ADRs, finished plans, the trials' logs and files, the agents' logs of
# the IsaPlanner benchmark), this plan, and the Advent examples' extracted/
# folders and wrappers until the user regenerates them (plan 0006, decision 5).
ALLOW='^(test/names\.sh$|docs/adr/|docs/plans/000[3-6]-|docs/trials/|test/bench/isaplanner/agents/|examples/advent-of-code-2026/[^/]+/(extracted/|solution-wrapper\.lisp$))'
# The only .lisp files: Common Lisp (the Advent wrappers and what was extracted) and ACL2.
LISP='^(docs/notes/(fold|imp)-real-acl2\.lisp|docs/trials/2026-11-27-store/acl2/[^/]+\.lisp|test/bench/(generalize|store)/acl2\.lisp|examples/advent-of-code-2026/[^/]+/(solution-wrapper\.lisp|extracted/[^/]+\.lisp))$'
fail=0
bad=$(git ls-files | grep -vE "$ALLOW" | perl -ne 'print if !/\.png$/ && s/canonical(ize)?//gi, /cann?on/i')
[ -z "$bad" ] || { echo "FAIL: names: paths that say canon or cannon:"; echo "$bad" | sed 's/^/  /'; fail=1; }
bad=
for f in $(git grep -IilE 'cann?on' | grep -vE "$ALLOW"); do
  perl -0ne 'exit(do { s/canonical(ize)?//gi; /cann?on/i } ? 1 : 0)' "$f" || bad="$bad $f"
done
[ -z "$bad" ] || { echo "FAIL: names: files whose text says canon or cannon (git grep -in 'cann\\?on'):"; for f in $bad; do echo "  $f"; done; fail=1; }
bad=$(git ls-files | grep -E '\.canon$')
[ -z "$bad" ] || { echo "FAIL: names: tracked .canon files:"; echo "$bad" | sed 's/^/  /'; fail=1; }
bad=$(git ls-files | grep -E '\.lisp$' | grep -vE "$LISP")
[ -z "$bad" ] || { echo "FAIL: names: .lisp files that are not Common Lisp or ACL2 (Provable Lisp is .provable):"; echo "$bad" | sed 's/^/  /'; fail=1; }
[ $fail = 0 ] && echo "names: ok (nothing is called canon, and .lisp is Common Lisp or ACL2)"
exit $fail
