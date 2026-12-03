#!/bin/bash
S=/private/tmp/claude-501/-Users-Apple-dev-mm0/6115dcfb-1a8e-4682-b41e-24acad822c3f/scratchpad
E=/Users/Apple/dev/mm0/examples
cd $S/acl2 || exit 1
tail -n +118 $E/acl2.mm0 > body.mm0 && perl gen.pl body.mm0 > body.mm1 && cat ../headm.mm1 body.mm1 ${EXTRA:-} > acl2.mm1 || exit 1
rm -f acl2.mmb
out=$(../target/release/mm0-rs compile acl2.mm1 acl2.mmb 2>&1)
echo "$out" | grep -v "^elab" | head -${1:-40}
if echo "$out" | grep -q "error"; then echo FAILED; exit 1; fi
../mm0-c acl2.mmb < $E/acl2.mm0 2>&1 | head -20
[ ${PIPESTATUS[0]} -eq 0 ] && echo VERIFIED || echo FAILED
