#!/bin/sh
# usage: run.sh file.lisp  -- runs it in the flake's ACL2 8.6 with the locally certified books
cd /Users/Apple/dev/tiny-verified-compiler && nix develop --command sh -c "unset ACL2_HOME ACL2; export ACL2_SYSTEM_BOOKS=/private/tmp/claude-501/-Users-Apple-dev-mm0/6115dcfb-1a8e-4682-b41e-24acad822c3f/scratchpad/realacl2/books; /nix/store/zvqxrjnsk10xq2rbw9g8qyciz192dkan-acl2-8.6/bin/acl2 < $1" 2>&1
