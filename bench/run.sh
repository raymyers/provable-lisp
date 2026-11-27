#!/bin/bash
# Push-button run of a benchmark set. Tier 1: for each property, try the proofs
# that need no thought (bare auto, (induct), (induct v) for each parameter), stop at
# the first one the gate proves, and recheck it with the kernel (--verdict).
#
#   bench/run.sh bench/isaplanner [canon-binary]
#
# Tier 2 then follows the stuck reports: for each (cases v) a report suggests,
# the induction again with (case PATTERN (cases v)) at the case it shows.
#
# Prints one tab-separated line per property: name, result, tier, proof, seconds.
# Results: proven (gate and kernel), false (testing found a counterexample),
# open (no push-button proof), rejected (the kernel refused the gate's proof).
set -u
SET=$(cd "$1" && pwd)
CANON=${2:-$(cd "$(dirname "$0")/.." && pwd)/rust/target/release/canon}
TIMEOUT=${TIMEOUT:-60}
WORK=$(mktemp -d)
cp "$SET/defs.canon" "$WORK/"

# one property per record: name, then the defprop text
perl -0ne 'while (/(\(defprop (\S+) \(.*?)(?=\n\(defprop |\n*\z)/sg) { my ($t,$n)=($1,$2); $t =~ s/\n/\x01/g; print "$n\t$t\n" }' "$SET/props.canon" |
while IFS=$'\t' read -r name text; do
  prop=$(printf '%s' "$text" | tr '\001' '\n')
  params=$(printf '%s' "$prop" | head -1 | perl -ne 's/^\(defprop \S+ //; while (/\(([a-z][a-z0-9-]*) /g) { print "$1\n" unless $1 eq "List" }')
  tries=("" "(induct)")
  for v in $params; do tries+=("(induct $v)"); done
  # (induct (f a ..)) for each call in the property whose arguments are all parameters
  while IFS= read -r call; do [ -n "$call" ] && tries+=("(induct $call)"); done < <(
    printf '%s' "$prop" | perl -e 'my $p = join "", <>; $p =~ s/^\(defprop \S+ (\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))//; my %v = map {$_=>1} ($1 =~ /\(([a-z][a-z0-9-]*) /g);
      my %seen; while ($p =~ /\(([a-z][a-z0-9-]*)((?: [a-z][a-z0-9-]*)+)\)/g) { my ($f,$a)=($1,$2); next if $f =~ /^(list|cons|pr|and|or|not|implies|null)$/; next if grep { !$v{$_} } split " ", $a; print "($f$a)\n" unless $seen{"$f$a"}++ }')
  result=open; used=-; secs=0; tier=-; reports=()
  attempt() {  # $1: the proof step; sets result, used, secs on success
    local step="$1" d t0 t1
    d=$(mktemp -d "$WORK/try.XXXX"); cp "$WORK/defs.canon" "$d/"
    printf '(import "defs.canon")\n%s\n(defproof %s %s)\n' "$prop" "$name" "$step" > "$d/PROOF.canon"
    t0=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
    out=$(cd "$d" && perl -e "alarm $TIMEOUT; exec @ARGV" "$CANON" check PROOF.canon --verdict 2>&1)
    t1=$(perl -MTime::HiRes=time -e 'printf "%.3f", time')
    secs=$(perl -e "printf '%.2f', $t1 - $t0")
    if printf '%s' "$out" | grep -q "(false $name"; then result=false; used="$step"; return 0; fi
    if printf '%s' "$out" | grep -q "(proven $name"; then
      if printf '%s' "$out" | grep -q "(verdict PROOF.canon SPEC-PROVEN)"; then result=proven; else result=rejected; fi
      used="$step"; return 0
    fi
    return 1
  }
  # tier 1: the push-button proofs
  for step in "${tries[@]}"; do
    if attempt "$step"; then tier=1; break; fi
    reports+=("$step"$'\002'"$out")
  done
  # tier 2: each stuck report's (cases v) suggestions, inside the case it shows
  if [ "$result" = open ]; then
    for r in "${reports[@]}"; do
      step=${r%%$'\002'*}; rep=${r#*$'\002'}
      case "$step" in "(induct "?*) ;; *) continue ;; esac
      pat=$(printf '%s' "$rep" | perl -0ne 'print $1 if /:where \(\(\S+ (\([^()]*\))\)\)/')
      [ -z "$pat" ] && continue
      for v in $(printf '%s' "$rep" | perl -0ne 'if (/:suggest (.*?)\)\n\(/s) { my $s=$1; print "$1\n" while $s =~ /\(cases (\S+?)\)/g }'); do
        if attempt "${step%)} (case $pat (cases $v)))"; then tier=2; break 2; fi
      done
    done
  fi
  [ -z "$used" ] && used="auto"
  printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$result" "$tier" "$used" "$secs"
done
