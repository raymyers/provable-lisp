while (<>) {
  if (/^def (NOT|AND|OR|IMPLIES|IFF|BOOLEANP|ACL2_NUMBERP|ATOM|holds|FIX|LENGTH|INTEGER_ABS|B0|B1|STR) /) { $_ = "\@_ $_"; }
  print;
  if (/^axiom (\w+)eq \(a b: obj\): \$ a = b -> \1 a = \1 b \$;/) {
    print "\@(register-eqd '$1) theorem $1eqd (h: \$ G -> a = b \$): \$ G -> $1 a = $1 b \$ = '(syl $1eq h);\n";
  } elsif (/^axiom (\w+)eq \(a b c d: obj\): \$ a = b -> c = d -> \1 a c = \1 b d \$;/) {
    print "\@(register-eqd '$1) theorem $1eqd (h1: \$ G -> a = b \$) (h2: \$ G -> c = d \$):\n  \$ G -> $1 a c = $1 b d \$ = '(sylc $1eq h1 h2);\ndo (add-eqN-thms '$1);\n";
  } elsif (/^def feq/) {
    print $_ = <>; print <<'E2';
theorem feqidd (f: fun): $ G -> f == f $ = '(a1i @ !! ax_gen x eqid);
theorem appeq_r (f: fun) (h: $ G -> a = b $): $ G -> f @ a = f @ b $ = '(syl appeq h);
theorem feq_app (f g: fun) (a: obj): $ f == g -> f @ a = g @ a $ =
'(!! ealie x (bi1d @ eqeqd (appeq_r id) (appeq_r id)));
@(register-eqd 'app) theorem appeqd (G: wff) (f g: fun) (a b: obj) (h1: $ G -> f == g $) (h2: $ G -> a = b $):
  $ G -> f @ a = g @ b $ = '(eqtrd (appeq_r h2) (syl feq_app h1));
do (add-eqN-thms 'app);
E2
  } elsif (/^axiom EQUAL_f/) {
    print <<'E2';
@(register-eqd 'EQUAL) theorem EQUALeqd (h1: $ G -> a = b $) (h2: $ G -> c = d $):
  $ G -> EQUAL a c = EQUAL b d $ =
'(casesd
  (exp @ eqtr4d (syl EQUAL_t anr) (syl EQUAL_t @ mpbid (anwl @ eqeqd h1 h2) anr))
  (exp @ eqtr4d (syl EQUAL_f anr) (syl EQUAL_f @ mpbid (anwl @ noteqd @ eqeqd h1 h2) anr)));
do { (add-eqN-thms 'EQUAL) (add-eq-thm 'EQUAL) };
E2
  } elsif (/^axiom IF_t/) {
    print <<'E2';
@(register-eqd 'IF) theorem IFeqd (h1: $ G -> a = b $) (h2: $ G -> c = d $) (h3: $ G -> e = f $):
  $ G -> IF a c e = IF b d f $ =
'(casesd
  (exp @ eqtrd (syl IF_f anr) @ eqtr4d (anwl h3) (syl IF_f @ mpbid (anwl @ eqeq1d h1) anr))
  (exp @ eqtrd (syl IF_t anr) @ eqtr4d (anwl h2) (syl IF_t @ mpbid (anwl @ noteqd @ eqeq1d h1) anr)));
do { (add-eqN-thms 'IF) (add-eq-thm 'IF) };
E2
  }
}
