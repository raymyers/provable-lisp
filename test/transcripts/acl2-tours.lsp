; logic: acl2
;
; The examples of the ACL2 tours ("A Flying Tour of ACL2" and "A Walking
; Tour of ACL2"), from books/system/doc/tours.lsp at
; https://github.com/acl2/acl2/blob/654699634dbb820f26dc25a18e39484b9c295672/books/system/doc/tours.lsp
; Section titles are the xdoc topics. Inputs are as in the tours; where a
; form or an expected output had to change, an "adapted:" comment says why.
; Run with: node test/transcript.mjs test/transcripts/acl2-tours.lsp

;; == An Example of ACL2 in Use / The Admission of App
(defun app (x y)
  (cond ((endp x) y)
        (t (cons (car x)
                 (app (cdr x) y)))))
;=> ok

;; == Evaluating App on Sample Input
(app nil '(x y z))
;=> (X Y Z)
(app '(1 2 3) '(4 5 6 7))
;=> (1 2 3 4 5 6 7)
(app '(a b c d e f g) '(x y z))
;=> (A B C D E F G X Y Z)
(app (app '(1 2) '(3 4)) '(5 6))
;=> (1 2 3 4 5 6)
(app '(1 2) (app '(3 4) '(5 6)))
;=> (1 2 3 4 5 6)
(let ((a '(1 2))
      (b '(3 4))
      (c '(5 6)))
  (equal (app (app a b) c)
         (app a (app b c))))
;=> T

;; == ACL2 is an Untyped Language
(app '(a b c) 27)
;=> (A B C . 27)

;; == Hey Wait!  Is ACL2 Typed or Untyped(Q)
; adapted: the tour runs with guard checking on, so ACL2 reports a guard
; violation for (endp 7). This REPL is the logic only (no guards); ACL2 with
; (set-guard-checking nil) also returns 27.
(app 7 27)
;=> 27

;; == Free Variables in Top-Level Input
(equal (app (app a b) c)
       (app a (app b c)))
;=> error
; adapted: the tour shows (1 2 3 4 5 6) as the value, but this is an EQUAL
; of two equal lists, whose value in ACL2 is T.
(equal (app (app '(1 2) '(3 4)) '(5 6))
       (app '(1 2) (app '(3 4) '(5 6))))
;=> T

;; == The Associativity of App
(let ((a '(1 2))
      (b '(3 4))
      (c '(5 6)))
  (equal (app (app a b) c)
         (app a (app b c))))
;=> T

;; == Revisiting the Admission of App
; "the type of APP is described by the theorem (OR (CONSP (APP X Y)) (EQUAL (APP X Y) Y))"
(defthm app-type
  (or (consp (app x y)) (equal (app x y) y))
  :rule-classes nil)
;=> ok

;; == The Proof of the Associativity of App
(defthm associativity-of-app
  (equal (app (app a b) c)
         (app a (app b c))))
;=> ok

;; == Using the Associativity of App to Prove a Trivial Consequence
(defthm trivial-consequence
  (equal (app (app (app (app x1 x2) (app x3 x4)) (app x5 x6)) x7)
         (app x1 (app (app x2 x3) (app (app x4 x5) (app x6 x7))))))
;=> ok

;; == You Must Think about the Use of a Formula as a Rule
; adapted: renamed, since it is shown as an alternative to the event above
; (in ACL2, a different event with the same name is an error).
(defthm associativity-of-app-no-rule
  (equal (app (app a b) c)
         (app a (app b c)))
  :rule-classes nil)
;=> ok

;; == An Example Common Lisp Function Definition
; adapted: renamed (it is another definition of app); the type declaration
; is a guard, which the logic ignores.
(defun app-cl (x y)
  (declare (type (satisfies true-listp) x))
  (cond ((endp x) y)
        (t (cons (car x)
                 (app-cl (cdr x) y)))))
;=> ok
(app-cl '(1 2 3) '(4 5 6 7))
;=> (1 2 3 4 5 6 7)

;; == Modeling in ACL2
; adapted: single-step is left undefined in the tour; any definition will do.
(defun single-step (s) (cons 'step s))
;=> ok
(defun mc (s n)
  (if (zp n)
      s
      (mc (single-step s) (- n 1))))
;=> ok
(mc nil 3)
;=> (STEP STEP STEP)

;; == Numbers in ACL2
3
;=> 3
0
;=> 0
-3
;=> -3
19/3
;=> 19/3
-22/7
;=> -22/7
#c(3 5/2)
;=> #C(3 5/2)
; adapted: the tour says #b1011 = 23; it is 11.
#b1011
;=> 11
#b-111
;=> -7
#o-777
;=> -511
4/2
;=> 2
2/1
;=> 2
#c(4/2 0)
;=> 2
(defun classify-number (x)
  (cond ((rationalp x)
         (cond ((integerp x)
                (cond ((< 0 x) 'positive-integer)
                      ((= 0 x) 'zero)
                      (t 'negative-integer)))
               ((< 0 x) 'positive-non-integral-rational)
               (t 'negative-non-integral-rational)))
        ((complex-rationalp x) 'complex-rational)
        (t 'NaN)))
;=> ok

;; == ACL2 Conses or Ordered Pairs
'(a . b)
;=> (A . B)
'(a . nil)
;=> (A)
'(a)
;=> (A)
'(a b)
;=> (A B)
'(a b c)
;=> (A B C)
'((a . 1) (b . 2))
;=> ((A . 1) (B . 2))
'(A b c . 7)
;=> (A B C . 7)
(car '(a . b))
;=> A
(cdr '(a . b))
;=> B
(consp '(a . b))
;=> T

;; == ACL2 Symbols
'plus
;=> PLUS
'A12
;=> A12
'+1A
;=> +1A
'1+
;=> 1+
+12
;=> 12
'|Abc|
;=> |Abc|
'|An odd duck|
;=> |An odd duck|
t
;=> T
nil
;=> NIL
(symbolp nil)
;=> T
(consp nil)
;=> NIL
(equal 'abc 'Abc)
;=> T

;; == ACL2 Strings / ACL2 Characters
"She said \"Hi!\""
;=> "She said \"Hi!\""
(stringp "abc")
;=> T
(characterp (code-char 65))
;=> T
(code-char 65)
;=> #\A

;; == Beyond the tours: running classify-number, distinct symbols
; Not in the tours; these show what evaluation can and cannot do yet.
(classify-number 'abc)
;=> NAN
(equal 'abc 'abd)
;=> NIL
(classify-number 3)
;=> POSITIVE-INTEGER
(classify-number 0)
;=> ZERO
(classify-number -3)
;=> NEGATIVE-INTEGER
(classify-number 19/3)
;=> POSITIVE-NON-INTEGRAL-RATIONAL   ; xfail: needs integerp and < on rational constants
