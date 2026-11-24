; logic: acl2
; Constant folding for the expressions of acl2-imp-compiler.lsp, in the style
; of Nipkow and Klein, "Concrete Semantics", chapter 3: smart constructors
; fold constants and drop neutral elements, and the optimizers asimp and bsimp
; preserve the value of an expression.
;
; Everything is checked by mm0-c. The same events, with the same hints, pass in
; ACL2 8.6 with the community books (notes/fold-real-acl2.lisp). The lemmas
; and hints are the ones ACL2 asks for: evaluation ignores aexp-fix and
; bexp-fix, the value types (integerp, booleanp), and :expand for the
; evaluator on a constructor term.

(include-book "centaur/fty/top" :dir :system)
;=> ok

;; == Expressions
(fty::deftagsum aexp
  (:n ((val integerp)))
  (:v ((name symbolp)))
  (:plus ((left aexp) (right aexp))))
;=> ok

(fty::deftagsum bexp
  (:bc ((val booleanp)))
  (:not ((arg bexp)))
  (:and ((left bexp) (right bexp)))
  (:less ((left aexp) (right aexp))))
;=> ok

(defun lookup (x s)
  (cond ((atom s) 0)
        ((equal (car (car s)) x) (ifix (cdr (car s))))
        (t (lookup x (cdr s)))))
;=> ok

(defun aval (a s)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n (aexp-n->val a)
    :v (lookup (aexp-v->name a) s)
    :plus (+ (aval (aexp-plus->left a) s) (aval (aexp-plus->right a) s))))
;=> ok

(defun bval (b s)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc (bexp-bc->val b)
    :not (not (bval (bexp-not->arg b) s))
    :and (and (bval (bexp-and->left b) s) (bval (bexp-and->right b) s))
    :less (< (aval (bexp-less->left b) s) (aval (bexp-less->right b) s))))
;=> ok

;; == Constant folding for arithmetic
;; a smart constructor: folds two constants and drops a 0
(defun plus-opt (a b)
  (cond ((and (equal (aexp-kind a) :n) (equal (aexp-kind b) :n))
         (aexp-n (+ (aexp-n->val a) (aexp-n->val b))))
        ((and (equal (aexp-kind a) :n) (equal (aexp-n->val a) 0)) (aexp-fix b))
        ((and (equal (aexp-kind b) :n) (equal (aexp-n->val b) 0)) (aexp-fix a))
        (t (aexp-plus a b))))
;=> ok

;; the lemmas an ACL2 user would add: evaluation ignores fixing, and its type
(defthm aval-of-aexp-fix
  (equal (aval (aexp-fix a) s) (aval a s)))
;=> ok

(defthm integerp-lookup (integerp (lookup x s)))
;=> ok

(defthm integerp-aval (integerp (aval a s)))
;=> ok

;; ACL2 does not open aval on a constructor term by itself, hence :expand
(defthm aval-plus-opt
  (equal (aval (plus-opt a b) s) (+ (aval a s) (aval b s)))
  :hints (("Goal" :expand ((aval (aexp-plus a b) s) (aval a s) (aval b s)))))
;=> ok

;; from here on plus-opt is used only through aval-plus-opt
(in-theory (disable plus-opt))
;=> ok

(defun asimp (a)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n (aexp-fix a)
    :v (aexp-fix a)
    :plus (plus-opt (asimp (aexp-plus->left a)) (asimp (aexp-plus->right a)))))
;=> ok

;; the optimizer preserves the value
(defthm aval-asimp
  (equal (aval (asimp a) s) (aval a s)))
;=> ok

;; == Constant folding for booleans
(defun less-opt (a b)
  (if (and (equal (aexp-kind a) :n) (equal (aexp-kind b) :n))
      (bexp-bc (< (aexp-n->val a) (aexp-n->val b)))
    (bexp-less a b)))
;=> ok

(defun not-opt (b)
  (if (equal (bexp-kind b) :bc)
      (bexp-bc (not (bexp-bc->val b)))
    (bexp-not b)))
;=> ok

(defun and-opt (a b)
  (cond ((equal (bexp-kind a) :bc) (if (bexp-bc->val a) (bexp-fix b) (bexp-bc nil)))
        ((equal (bexp-kind b) :bc) (if (bexp-bc->val b) (bexp-fix a) (bexp-bc nil)))
        (t (bexp-and a b))))
;=> ok

(defthm booleanp-bval (booleanp (bval b s)))
;=> ok

(defthm bval-of-bexp-fix
  (equal (bval (bexp-fix b) s) (bval b s)))
;=> ok

(defthm bval-less-opt
  (equal (bval (less-opt a b) s) (< (aval a s) (aval b s))))
;=> ok

(defthm bval-not-opt
  (equal (bval (not-opt b) s) (not (bval b s)))
  :hints (("Goal" :expand ((bval (bexp-not b) s) (bval b s)))))
;=> ok

(defthm bval-and-opt
  (equal (bval (and-opt a b) s) (and (bval a s) (bval b s)))
  :hints (("Goal" :expand ((bval (bexp-and a b) s) (bval a s) (bval b s)))))
;=> ok

(in-theory (disable less-opt not-opt and-opt))
;=> ok

(defun bsimp (b)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc (bexp-fix b)
    :not (not-opt (bsimp (bexp-not->arg b)))
    :and (and-opt (bsimp (bexp-and->left b)) (bsimp (bexp-and->right b)))
    :less (less-opt (asimp (bexp-less->left b)) (asimp (bexp-less->right b)))))
;=> ok

;; the optimizer preserves the value
(defthm bval-bsimp
  (equal (bval (bsimp b) s) (bval b s)))
;=> ok
