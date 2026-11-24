; logic: acl2
;; Hints that steer a proof, as in ACL2: :in-theory, :do-not-induct and
;; :expand (besides :induct and :use, which the other transcripts exercise).

;; == Definitions
(defun app (x y) (if (consp x) (cons (car x) (app (cdr x) y)) y))
;=> ok

(defun tlp (x) (if (consp x) (tlp (cdr x)) (equal x nil)))
;=> ok

;; == :do-not-induct
;; simplification alone does not prove associativity, and induction is forbidden
(defthm app-assoc-no-induct
  (equal (app (app a b) c) (app a (app b c)))
  :hints (("Goal" :do-not-induct t)))
;=> error

(defthm app-assoc
  (equal (app (app a b) c) (app a (app b c))))
;=> ok

;; a theorem that needs no induction is not affected
(defthm app-of-cons
  (equal (app (cons a x) y) (cons a (app x y)))
  :hints (("Goal" :do-not-induct t)))
;=> ok

;; == :in-theory
;; with app disabled for this proof, the induction step cannot open (app x nil)
(defthm app-nil-closed
  (implies (tlp x) (equal (app x nil) x))
  :hints (("Goal" :in-theory (disable app))))
;=> error

;; the hint's theory lasts for that proof only: app is enabled again here
(defthm app-nil
  (implies (tlp x) (equal (app x nil) x)))
;=> ok

;; and a globally disabled function can be enabled for one proof
(in-theory (disable app))
;=> ok

(defthm app-of-nil
  (equal (app nil y) y)
  :rule-classes nil)
;=> error

(defthm app-of-nil
  (equal (app nil y) y)
  :rule-classes nil
  :hints (("Goal" :in-theory (enable app))))
;=> ok

;; == :expand
(defun len2 (x) (if (consp x) (+ 1 (len2 (cdr x))) 0))
;=> ok

(in-theory (disable len2))
;=> ok

;; a disabled function stays closed
(defthm len2-of-cons-closed
  (equal (len2 (cons a x)) (+ 1 (len2 x)))
  :rule-classes nil)
;=> error

;; :expand opens the call named in the hint, here even though len2 is disabled
(defthm len2-of-cons
  (equal (len2 (cons a x)) (+ 1 (len2 x)))
  :rule-classes nil
  :hints (("Goal" :expand ((len2 (cons a x))))))
;=> ok

;; the term must be a call of a recursive function over the theorem's variables
(defthm len2-bad-expand
  (equal (len2 (cons a x)) (+ 1 (len2 x)))
  :hints (("Goal" :expand ((len2 y)))))
;=> error
