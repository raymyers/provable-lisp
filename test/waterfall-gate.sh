#!/usr/bin/env bash
# The gate every commit passes (docs/plans/0003-waterfall-plan.md):
#   1. cargo build --release, cargo test
#   2. the spec suite (test/spec/, all in defthm form since M7.2),
#      and the lessons (docs/lessons/typed/, node test/lessons.mjs)
#   3. the defthm benchmarks against test/bench/baseline/*.tsv: nothing proven there may
#      stop proving (a ratchet), and mm0-c must accept what is proven. A
#      baseline that is the one word "all" requires every theorem of the
#      benchmark to prove, including theorems added later.
#      test/bench/suggest/run.mjs --gate: the suggestion benchmark's subset, in
#      full mode, against test/bench/baseline/suggest.tsv (a ratchet).
#   4. test/to-defthm.test.mjs: agent A's proof converted to defthm still checks.
#   5. test/require-store.test.mjs: the trial checker (provable check --require) on
#      the store trial's REQUIRED.provable.
#      test/lsp.test.mjs: the language server (provable lsp) driven as an editor
#      drives it: diagnostics, hovers, quick fixes after the trials.
#      apps/web/suggest-test.mjs: the edits that accept suggestions (without the
#      page; with a URL it tests the page in headless Chromium).
#      apps/web/errors-test.mjs: the reading of an error's :at for the editor's
#      underline (likewise).
#      test/feedback-sweep.mjs: every error, warning and gate line a form
#      prints while the editor checks it reaches a mark on the page.
#      apps/web/panel-test.mjs: the editor panel's pieces: layout of printed
#      forms, the definitions Browse lists, one-line reasons, queries
#      (likewise).
#      test/extract/run.sh: extracted Common Lisp (provable extract, ADR 0008)
#      runs under SBCL as provable run does; "skipped" without SBCL from Nix.
#      test/syntax.test.mjs: the two syntaxes (ADR 0010): the pairs of
#      test/syntax/ convert to each other as written, and the corpus round-trips;
#      "todo" until provable has `convert`.
#   6. apps/web/incremental-test.mjs --quick: the editor's incremental checker (the
#      wasm build, apps/web/build.sh) prints what fresh checks print after edits.
#   6b. test/names.sh: the old names stay gone, and .lisp is only Common Lisp and ACL2.
#   7. test/browser-tests.sh: the pages in headless Chromium (apps/web/errors-test,
#      suggest-test, steps-test, page-test, lessons-test, panel-test, names-test,
#      loop-test
#      with the page's URL),
#      served on a free port; "skipped", not a failure, without Playwright
#      and its Chromium (about 45 s).
#
# After the build and cargo test, the steps run side by side (their output is
# printed in the order above); the browser tests run last, alone, since they
# have timeouts. JOBS=N bounds the spec suite's and the iso benchmark's workers.
#
#   test/waterfall-gate.sh            all of it
#   test/waterfall-gate.sh --quick    1 and 2 only
#   test/waterfall-gate.sh --bless    all of it, then rewrite the baselines when nothing regressed
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd); cd "$ROOT"
export PATH="$(src/provable/toolchain.sh):/nix/store/y4h6rziz1rs4cnxk0jq7q0yqs7vhbrfw-nodejs-18.12.0/bin:/nix/var/nix/profiles/default/bin:$PATH"
MODE=${1:-}
fail=0
OUT=$(mktemp -d); trap 'rm -rf "$OUT"' EXIT
(cd src/provable && cargo build --release 2>&1 | tail -1) || exit 1
ct=$(cd src/provable && cargo test --release 2>&1); ctrc=$?
echo "$ct" | grep -E "^test result|FAILED|panicked" | sort | uniq -c
[ $ctrc = 0 ] || { echo "FAIL: cargo test"; fail=1; }
export PROVABLE=$ROOT/src/provable/target/release/provable
# job NAME COMMAND..: run it in the background; its output and status are kept
# for `show NAME`, which waits for it, prints the output and records a failure.
job() { local name=$1; shift; ( "$@" > "$OUT/$name.out" 2>&1; echo $? > "$OUT/$name.rc" ) & eval "pid_$name=$!"; }
show() { local name=$1; eval "wait \$pid_$name"; cat "$OUT/$name.out"; [ "$(cat "$OUT/$name.rc" 2>/dev/null)" = 0 ] || fail=1; }
spec() {
  local spec; spec=$(node test/spec.mjs 2>&1 | tail -1); echo "spec: $spec"
  case "$spec" in *" 0 failed, 0 todo, 0 newly passing"*) ;; *) echo "FAIL: spec suite (run: PROVABLE=\$PWD/src/provable/target/release/provable node test/spec.mjs | grep -v '^  pass')"; return 1 ;; esac
}
lessons() {
  local lessons; lessons=$(node test/lessons.mjs 2>&1 | tail -1); echo "typed lessons: $lessons"
  case "$lessons" in "all typed lessons behave as written"*) ;; *) echo "FAIL: typed lessons (run: node test/lessons.mjs)"; return 1 ;; esac
}
job spec spec; job lessons lessons
# the old names stay gone (docs/plans/0006-rename-to-provable.md; test/names.sh)
nm=$(test/names.sh) || fail=1; echo "$nm"
if [ "$MODE" = --quick ]; then show spec; show lessons; exit $fail; fi
# (the wasm build, for steps 6 and 7: it needs cargo's lock, free since the tests ended)
job wasm apps/web/build.sh
bench() {  # name, then the arguments of test/bench/defthm.sh
  local fail=0 name=$1; shift
  local base=test/bench/baseline/$name.tsv new; new=$(mktemp)
  test/bench/defthm.sh "$@" 2>"$new.err" | cut -f1,2 > "$new"
  local rej=; grep -q REJECTED "$new.err" && { echo "FAIL: $name: mm0-c rejected a proof"; fail=1; rej=1; }
  local total proven; total=$(wc -l < "$new" | tr -d ' '); proven=$(grep -c '	proven$' "$new")
  # (a baseline that is the one word "all": every theorem of the benchmark,
  # including any added later, must prove)
  if [ "$(cat "$base")" = all ]; then
    local open; open=$(awk -F'\t' '$2!="proven"{print $1}' "$new" | tr '\n' ' ')
    echo "$name: $proven of $total proven (baseline all)${open:+; NOT PROVEN: $open}"
    [ -n "$open" ] && fail=1
    [ "$total" = 0 ] && { echo "FAIL: $name: no theorems"; fail=1; }
    rm -f "$new" "$new.err"; return $fail
  fi
  local lost; lost=$(join -t$'\t' <(sort "$base") <(sort "$new") | awk -F'\t' '$2=="proven" && $3!="proven"{print $1}' | tr '\n' ' ')
  local won; won=$(join -t$'\t' <(sort "$base") <(sort "$new") | awk -F'\t' '$2!="proven" && $3=="proven"{print $1}' | tr '\n' ' ')
  echo "$name: $proven of $total proven (baseline $(grep -c '	proven$' "$base"))${won:+; newly proven: $won}${lost:+; LOST: $lost}"
  [ -n "$lost" ] && fail=1
  [ "$total" -lt "$(wc -l < "$base")" ] && { echo "FAIL: $name: fewer theorems than the baseline"; fail=1; }
  # (--bless: a benchmark that now proves everything gets the baseline "all")
  if [ "$MODE" = --bless ] && [ -z "$lost" ] && [ -z "$rej" ]; then
    if [ "$proven" = "$total" ]; then echo all > "$base"; else cp "$new" "$base"; fi
  fi
  rm -f "$new" "$new.err"; return $fail
}
# the suggestion benchmark's subset (test/bench/suggest/README.md): a ratchet on the
# cases whose top suggestion, or three rounds of them, made the file prove
suggest_bench() {
  local sb rc=0; sb=$(node test/bench/suggest/run.mjs --gate $([ "$MODE" = --bless ] && echo --bless) 2>/dev/null) || { echo "FAIL: test/bench/suggest (run: node test/bench/suggest/run.mjs --gate)"; rc=1; }; echo "$sb" | tail -1; return $rc
}
others() {
  local fail=0 td sg er pn rq ls ex
  td=$(node test/to-defthm.test.mjs) || { echo "FAIL: test/to-defthm.test.mjs"; fail=1; }; echo "$td" | head -1
  sg=$(node apps/web/suggest-test.mjs) || { echo "FAIL: apps/web/suggest-test.mjs"; fail=1; }; echo "suggest: $(echo "$sg" | tail -1)"
  er=$(node apps/web/errors-test.mjs) || { echo "FAIL: apps/web/errors-test.mjs"; fail=1; }; echo "errors: $(echo "$er" | tail -1)"
  pn=$(node apps/web/panel-test.mjs) || { echo "FAIL: apps/web/panel-test.mjs"; fail=1; }; echo "panel: $(echo "$pn" | tail -1)"
  rq=$(node test/require-store.test.mjs) || { echo "FAIL: test/require-store.test.mjs"; fail=1; }; echo "$rq" | tail -1
  ls=$(node test/lsp.test.mjs) || { echo "FAIL: test/lsp.test.mjs (run: node test/lsp.test.mjs)"; fail=1; }; echo "lsp: $(echo "$ls" | tail -1)"
  ex=$(test/extract/run.sh) || { echo "FAIL: test/extract/run.sh"; echo "$ex" | grep FAIL; fail=1; }; echo "$ex" | tail -1
  sx=$(node test/syntax.test.mjs) || { echo "FAIL: test/syntax.test.mjs"; echo "$sx" | grep FAIL; fail=1; }; echo "$sx" | tail -1
  # the store trial's proven file (M7.3) against its requirements (M8.2)
  rq=$(cd docs/trials/2026-11-28-store-defthm && "$PROVABLE" check store.provable --require REQUIRED.provable 2>&1 | tail -1)
  case "$rq" in *"(require REQUIRED.provable store.provable PROVEN)"*) echo "require-store-proven: ok" ;; *) echo "FAIL: require-store-proven: $rq"; fail=1 ;; esac
  return $fail
}
show spec; show lessons
job b1 bench isaplanner-iso iso test/bench/isaplanner
job b2 bench isaplanner-cum cum test/bench/isaplanner
job b3 bench lemmas-A file test/bench/isaplanner/lemmas/A.provable
job b4 bench lemmas-B file test/bench/isaplanner/lemmas/B.provable
job b5 bench store-types file test/bench/store/types.provable
job b6 bench generalize file test/bench/generalize/rev.provable
job b7 bench compiler-01 file test/bench/compiler/01-remove-one-armed-if.provable
job b8 bench stack file test/bench/stack/compile.provable
job b9 bench stack-nested file test/bench/stack/compile-nested.provable
job sb suggest_bench; job others others
for j in b1 b2 b3 b4 b5 b6 b7 b8 b9 sb others; do show $j; done
# the editor's incremental checker against fresh checks (docs/adr/0005-incremental-checking.md)
eval "wait \$pid_wasm"
if [ "$(cat "$OUT/wasm.rc" 2>/dev/null)" = 0 ]; then
  inc=$(node apps/web/incremental-test.mjs --quick 2>&1 | tail -1); echo "incremental: $inc"
  case "$inc" in "incremental checks agree"*) ;; *) echo "FAIL: incremental (run: node apps/web/incremental-test.mjs --quick)"; fail=1 ;; esac
  # every line a form prints reaches a mark on the page (test/feedback-sweep.mjs)
  fs=$(node test/feedback-sweep.mjs 2>&1) || { echo "$fs" | grep '^FAIL' | head -10; fail=1; }; echo "$fs" | tail -1
  # the pages in headless Chromium, on the wasm build just made
  bt=$(test/browser-tests.sh 2>&1) || { echo "$bt" | grep -v '^  ok' | sed '$d'; fail=1; }; echo "$bt" | tail -1
else echo "FAIL: apps/web/build.sh"; fail=1; fi
[ $fail = 0 ] && echo "GATE OK" || echo "GATE FAILED"
exit $fail
