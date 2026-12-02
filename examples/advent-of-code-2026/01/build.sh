#!/bin/sh
set -e

PROVABLE_LISP_CLI=../../cannon-lisp/rust/target/release/canon

${PROVABLE_LISP_CLI} extract ./solution-core.lisp --target common-lisp -o extracted
