#!/usr/bin/env bash
# The browser tests (apps/web/*-test.mjs with the page's URL) in headless
# Chromium, against apps/web/serve.js on a free port (so that gates running at
# once do not clash). They need Playwright, a Node it runs on (20 or later)
# and its Chromium. Found from:
#   PLAYWRIGHT (the module's index.mjs), PLAYWRIGHT_NODE, and either CHROMIUM
#   (an executable) or PLAYWRIGHT_BROWSERS_PATH; else
#   a `playwright` launcher on PATH or in the Nix store (playwright-test),
#   whose script names its Node and its browsers.
# Without them it prints "browser tests: skipped (...)" and exits 0.
# The last line is "browser tests: N passed" or "browser tests: FAILED: ...".
#
#   test/browser-tests.sh [TEST ...]    (default: errors suggest steps page lessons panel names loop syntax)
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd); cd "$ROOT"
TESTS=${*:-errors suggest steps page lessons panel names loop syntax}
skip() { echo "browser tests: skipped ($1)"; exit 0; }

# --- find Playwright, its Node and its browsers
mod=${PLAYWRIGHT:-}; pnode=${PLAYWRIGHT_NODE:-}; browsers=${PLAYWRIGHT_BROWSERS_PATH:-}
launcher=$(command -v playwright 2>/dev/null || true)
if [ -z "$launcher" ] || ! grep -q PLAYWRIGHT_BROWSERS_PATH "$launcher" 2>/dev/null; then
  launcher=$(ls -d /nix/store/*-playwright-test-*/bin/playwright 2>/dev/null | sed 's/.*-playwright-test-\([0-9.]*\)\/bin\/playwright$/\1 &/' | sort -t. -k1,1n -k2,2n -k3,3n | tail -1 | cut -d' ' -f2)
fi
if [ -n "$launcher" ]; then
  [ -n "$mod" ] || mod=$(cd "$(dirname "$launcher")/.." && pwd)/lib/node_modules/playwright/index.mjs
  [ -n "$pnode" ] || pnode=$(sed -n 's/^exec "\([^"]*\/bin\/node\)".*/\1/p' "$launcher" | head -1)
  [ -n "$browsers" ] || browsers=$(sed -n "s/.*PLAYWRIGHT_BROWSERS_PATH-'\([^']*\)'.*/\1/p" "$launcher" | head -1)
fi
[ -n "$mod" ] || skip "no Playwright found"
[ -f "$mod" ] || skip "no Playwright module at $mod"
[ -n "$pnode" ] || pnode=$(command -v node)
[ -x "$pnode" ] || skip "no Node for Playwright"
v=$("$pnode" -e 'process.stdout.write(process.versions.node.split(".")[0])' 2>/dev/null)
[ "${v:-0}" -ge 20 ] 2>/dev/null || skip "Playwright needs Node 20 or later, found ${v:-none} at $pnode"
if [ -n "${CHROMIUM:-}" ]; then
  [ -x "$CHROMIUM" ] || skip "CHROMIUM=$CHROMIUM is not an executable"
else
  [ -n "$browsers" ] && ls -d "$browsers"/chromium* >/dev/null 2>&1 || skip "no Chromium for Playwright (PLAYWRIGHT_BROWSERS_PATH=${browsers:-unset})"
  export PLAYWRIGHT_BROWSERS_PATH=$browsers
fi
export PLAYWRIGHT=$mod

# --- the server, on a free port
log=$(mktemp)
"$pnode" apps/web/serve.js 0 > "$log" 2>&1 &
server=$!
disown $server
trap 'kill $server 2>/dev/null; rm -f "$log"' EXIT
url=
for _ in $(seq 50); do url=$(head -1 "$log" | grep '^http' || true); [ -n "$url" ] && break; sleep 0.1; done
[ -n "$url" ] || { echo "browser tests: FAILED: apps/web/serve.js did not start: $(cat "$log")"; exit 1; }

# --- the tests
passed=0; failed=
for t in $TESTS; do
  out=$("$pnode" "apps/web/$t-test.mjs" "$url" 2>&1); code=$?
  if [ $code = 0 ]; then passed=$((passed + 1)); echo "  ok   $t: $(echo "$out" | tail -1)"
  else failed="$failed $t"; echo "$out" | grep -E '^(FAIL|page error)|Error' | head -10 | sed 's/^/    /'; echo "  FAIL $t: $(echo "$out" | tail -1)"; fi
done
if [ -n "$failed" ]; then echo "browser tests: FAILED:$failed (run: test/browser-tests.sh$failed)"; exit 1; fi
echo "browser tests: $passed passed"
