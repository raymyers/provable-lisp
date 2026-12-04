#!/usr/bin/env bash
# The benchmark in defthm form (ADR 0003): what the committed waterfall proves
# with no hints, checked by mm0-c.
#
#   test/bench/defthm.sh iso   test/bench/isaplanner   each property alone (no other theorem is a rule)
#   test/bench/defthm.sh cum   test/bench/isaplanner   all in one file, in order: earlier theorems are rules
#   test/bench/defthm.sh file  test/bench/isaplanner/lemmas/A.provable   one file of defthms
#
# Prints one tab-separated line per theorem: name, result (proven, false, open),
# and with PROVABLE_WF_DEBUG=1 how it was proved. Then a count line on stderr. See test/bench/README.md.
# NORULE: the properties that take `:rule-classes nil` in cum mode (misoriented as rules).
set -u
MODE=$1; ARG=$2
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
PROVABLE=${PROVABLE:-$ROOT/src/provable/target/release/provable}
TIMEOUT=${TIMEOUT:-60}
NORULE=${NORULE:-p04,p52,p53}
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
WORK=$(mktemp -d)
run() { (cd "$(dirname "$1")" && perl -e "alarm $2; exec @ARGV" "$PROVABLE" check "$(basename "$1")" --verdict 2>"$1.err"); }
status() {  # $1 output, $2 name, $3 the kernel's verdict was PROVEN for the whole file
  # (a status line with a long :uses list wraps after the name)
  if printf '%s' "$1" | grep -qE "\(false $2([ )]|\$)"; then echo false
  elif printf '%s' "$1" | grep -qE "\(proven $2([ )]|\$)"; then echo proven
  else echo open; fi
}
how() { grep -o "\] $1 simplify\|\] $1 induct cand.*\|\] $1 pushed and proved" "$2" 2>/dev/null | sed "s/^\] $1 //" | sort -u | paste -sd';' - | cut -c1-80; }
case $MODE in
iso)
  SET=$(cd "$ARG" && pwd); cp "$SET/defs.provable" "$WORK/"
  perl -0ne 'while (/(\(defthm (\S+) \(.*?)(?=\n\(defthm |\n*\z)/sg) { my ($t,$n)=($1,$2); open F, ">", "'"$WORK"'/$n.provable"; print F "(import \"defs.provable\")\n$t\n"; close F }' "$SET/props.provable"
  # (the files are independent: JOBS of them at a time, printed in order)
  one() {
    local f=$1 n out r; n=$(basename "$f" .provable); out=$(run "$f" "$TIMEOUT")
    r=$(status "$out" "$n")
    # (alone in its file: proven only with the kernel's verdict)
    if [ "$r" = proven ] && ! printf '%s' "$out" | grep -q "(verdict $n.provable PROVEN)"; then r=rejected; fi
    printf '%s\t%s\t%s\n' "$n" "$r" "$(how "$n" "$f.err")" > "$f.res"
  }
  k=0
  for f in "$WORK"/p*.provable; do
    one "$f" & k=$((k + 1)); [ $((k % JOBS)) = 0 ] && wait
  done
  wait
  cat "$WORK"/p*.provable.res ;;
cum|file)
  if [ "$MODE" = cum ]; then
    SET=$(cd "$ARG" && pwd); cp "$SET/defs.provable" "$WORK/"; f="$WORK/all.provable"
    { echo '(import "defs.provable")'; cat "$SET/props.provable"; } |
      NORULE="$NORULE" perl -0pe 'for my $n (split /,/, $ENV{NORULE}) { s/(\(defthm \Q$n\E .*?)\)(\s*)(?=\n\(defthm |\z)/$1\n  :rule-classes nil)$2/s }' > "$f"
  else
    d=$(cd "$(dirname "$ARG")" && pwd); mkdir -p "$WORK/x"; cp "$d/$(basename "$ARG")" "$WORK/x/"; cp "$d"/../defs.provable "$WORK/" 2>/dev/null; f="$WORK/x/$(basename "$ARG")"
  fi
  out=$(run "$f" $((TIMEOUT * 10)))
  for n in $(grep -o '^(defthm [^ ]*' "$f" | cut -d' ' -f2); do
    printf '%s\t%s\t%s\n' "$n" "$(status "$out" "$n")" "$(how "$n" "$f.err")"
  done
  printf '%s' "$out" | grep -q "(rejected" && echo "REJECTED by mm0-c" >&2
  printf '%s\n' "$out" | grep "^(verdict" >&2 ;;
*) echo "usage: test/bench/defthm.sh iso|cum SET | file FILE" >&2; exit 2 ;;
esac | tee "$WORK/out.tsv"
echo "proven $(cut -f2 "$WORK/out.tsv" | grep -c '^proven$') of $(wc -l < "$WORK/out.tsv" | tr -d ' ')" >&2
rm -rf "$WORK"
