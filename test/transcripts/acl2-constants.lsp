; logic: acl2
;
; Distinct constants are provably different: symbols (by their names,
; Axiom 63), strings (Axiom 54), characters (Axiom 52) and numerals (by <).

;; == Symbols and keywords
(equal 'abc 'abd)
;=> NIL
(equal 'abc 'abc)
;=> T
(equal :chocolate :hard)
;=> NIL
(equal 'x t)
;=> NIL
(equal 'foo nil)
;=> NIL
(equal nil 'nil)
;=> T
(case :hard (:chocolate 1) (:hard 2) (otherwise 3))
;=> 2
(equal 'abc :abc)
;=> NIL   ; xfail: same name, different packages: needs the package axioms 67/69 for ACL2 symbols

;; == Strings and characters
(equal "abc" "abd")
;=> NIL
(equal "abc" "abc")
;=> T
(equal #\a #\b)
;=> NIL
(equal "" "a")
;=> NIL

;; == Numerals
(< 3 5)
;=> T
(< 5 3)
;=> NIL
(< 4 4)
;=> NIL
(equal 3 5)
;=> NIL
(equal '(1 a "x") '(1 a "y"))
;=> NIL

;; == In proofs
(defun kind (x)
  (cond ((consp x) :cons)
        ((symbolp x) :symbol)
        ((stringp x) :string)
        (t :other)))
;=> ok
(defthm kind-not-cons-of-atom
  (implies (not (consp x)) (not (equal (kind x) :cons))))
;=> ok
