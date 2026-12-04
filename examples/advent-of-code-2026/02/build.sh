#!/bin/sh
set -e

PROVABLE_LISP_CLI=../../../src/provable/target/release/provable

${PROVABLE_LISP_CLI} extract ./solution-core.provable --target common-lisp -o extracted
