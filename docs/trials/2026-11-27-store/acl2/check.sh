#!/bin/bash
# The gate: loads SPEC.lisp, store.lisp, RUN.lisp and PROOF.lisp in a fresh
# ACL2, then checks that each theorem of PROPS.lisp is proven with exactly
# its statement. Ends with ALL-PROVEN or OPEN.
cd "$(dirname "$0")"
ACL2=${ACL2:-./acl2}
if grep -n -i -E "skip-proofs|defaxiom|defttag|set-ld-skip-proofs|in-theory +nil|:by +nil" store.lisp PROOF.lisp; then echo "FORBIDDEN form above"; echo OPEN; exit 1; fi
# each required theorem again, proven only :by the agent's theorem of that name
perl -0ne 'while (/\(defthm (\S+)(.*?)(?=\n\n|\s*\z)/sg) { my ($n,$body)=($1,$2); $body =~ s/\)\s*\z//; print "(defthm check-$n$body\n  :hints ((\"Goal\" :by $n)))\n\n" }' PROPS.lisp > .check.lisp
# (a failed event leaves the world as it was, so its check fails too)
out=$( { for f in SPEC.lisp store.lisp RUN.lisp PROOF.lisp .check.lisp; do printf '(ld "%s" :ld-error-action :continue)\n' "$f"; done; echo '(cw "~%CHECK-DONE~%")'; echo '(good-bye)'; } | $ACL2 2>&1)
printf '%s\n' "$out" > .check.out
names=$(grep -o "^(defthm [^ ]*" PROPS.lisp | cut -d' ' -f2)
open=""
for n in $names; do
  printf '%s\n' "$out" | grep -q "^ CHECK-$(echo $n | tr a-z A-Z)\$" || open="$open $n"
done
if printf '%s\n' "$out" | grep -q "^CHECK-DONE" && [ -z "$open" ]; then echo ALL-PROVEN; else
  printf '%s\n' "$out" | grep -E "ACL2 Error|FAILED|Error:" | head -5
  echo "OPEN:$open (full output in .check.out)"
fi
