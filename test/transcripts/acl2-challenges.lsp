; logic: acl2
;; The ACL2 tutorial's introductory challenge problems 1 to 3 and the first
;; part of problem 4, done by The Method: each failing first attempt, then the
;; lemmas its checkpoints call for, then the theorem.
;;
;; Adapted from the ACL2 documentation topics INTRODUCTORY-CHALLENGE-PROBLEM-1
;; to -4 and their -ANSWER topics (books/system/doc/acl2-doc.lisp, ACL2 8.6),
;; by Matt Kaufmann and J Strother Moore, Copyright (C) Regents of the
;; University of Texas; distributed under the ACL2 license
;; (lessons/LICENSE-ACL2).
;;
;; Changes from the documentation's answers: the four prelude definitions are
;; added (built in to ACL2; member and subsetp are there macros for
;; member-equal and subsetp-equal, and append for binary-append); the failing
;; first attempts are kept, under other names; and two lemmas are proved that
;; ACL2 does without: associativity-of-append (ACL2 proves rev-append by a
;; generalization and a second induction) and dupsp-append-member (ACL2
;; proves that case of dupsp-rev by four nested inductions).

;; == Prelude
(defun append (x y) (if (endp x) y (cons (car x) (append (cdr x) y))))
;=> ok
(defun member (e x) (cond ((endp x) nil) ((equal e (car x)) x) (t (member e (cdr x)))))
;=> ok
(defun subsetp (x y) (cond ((endp x) t) ((member (car x) y) (subsetp (cdr x) y)) (t nil)))
;=> ok
(defun true-listp (x) (if (consp x) (true-listp (cdr x)) (equal x nil)))
;=> ok

;; == Problem 1: triple-rev
(defun rev (x) (if (endp x) nil (append (rev (cdr x)) (list (car x)))))
;=> ok
(defthm triple-rev-first-try (equal (rev (rev (rev x))) (rev x)))
;=> error
(defthm rev-append-first-try (equal (rev (append a b)) (append (rev b) (rev a))))
;=> error
(defthm associativity-of-append (equal (append (append a b) c) (append a (append b c))))
;=> ok
(defthm rev-append (equal (rev (append a b)) (append (rev b) (rev a))))
;=> ok
(defthm triple-rev (equal (rev (rev (rev x))) (rev x)))
;=> ok
;; the alternative lemma that the answer mentions
(defthm rev-rev (implies (true-listp x) (equal (rev (rev x)) x)))
;=> ok

;; == Problem 2: subsetp-reflexive
(defthm subsetp-reflexive-first-try (subsetp x x))
;=> error
(defthm subsetp-cdr (implies (subsetp a (cdr b)) (subsetp a b)))
;=> ok
;; (the case split of this induction is on (member (car x) x), which is x when
;; x is a cons: a variable assumed false is NIL)
(defthm subsetp-reflexive (subsetp x x))
;=> ok

;; == Problem 3: dupsp-rev
(defun dupsp (x) (if (endp x) nil (if (member (car x) (cdr x)) t (dupsp (cdr x)))))
;=> ok
(defthm dupsp-rev-first-try (equal (dupsp (rev x)) (dupsp x)))
;=> error
(defthm dupsp-append (implies (not (member e x)) (equal (dupsp (append x (list e))) (dupsp x))))
;=> ok
;; the rule matches but its hypothesis, about (rev (cdr x)), is not relieved
(defthm dupsp-rev-second-try (equal (dupsp (rev x)) (dupsp x)))
;=> error
(defthm member-rev-first-try (iff (member e (rev x)) (member e x)))
;=> error
;; member does not return a boolean: this is not an equality
(defthm member-append-as-equal (equal (member e (append a b)) (or (member e a) (member e b))))
;=> error
;; a theorem (iff lhs rhs) is a rule that rewrites lhs where it is a test
(defthm member-append (iff (member e (append a b)) (or (member e a) (member e b))))
;=> ok
(defthm member-rev (iff (member e (rev x)) (member e x)))
;=> ok
;; one case is left: the element added at the end is already there
(defthm dupsp-rev-third-try (equal (dupsp (rev x)) (dupsp x)))
;=> error
;; (its hypothesis is relieved by the iff rule member-rev)
(defthm dupsp-append-member (implies (member e x) (dupsp (append x (list e)))))
;=> ok
(defthm dupsp-rev (equal (dupsp (rev x)) (dupsp x)))
;=> ok

;; == Problem 4, first part: collect-once
(defun collect-once (x)
  (if (endp x)
      nil
      (if (member (car x) (cdr x))
          (collect-once (cdr x))
          (cons (car x) (collect-once (cdr x))))))
;=> ok
(collect-once '(1 2 1 3 2))
;=> (1 3 2)
(defthm main-theorem-1-about-collect-once (subsetp (collect-once x) x))
;=> ok
(defthm main-theorem-2-first-try (not (dupsp (collect-once x))))
;=> error
;; (the induction hypothesis is about e, and the case assumes e = (car x))
(defthm member-collect-once (iff (member e (collect-once x)) (member e x)))
;=> ok
(defthm main-theorem-2-about-collect-once (not (dupsp (collect-once x))))
;=> ok
;; what the two main theorems leave out
(defthm collect-once-keeps-everything (subsetp x (collect-once x)))
;=> ok

;; == iff rules: only in a test, only when enabled
;; with member-rev disabled, the hypothesis is not rewritten
(defthm member-rev-use-disabled
  (implies (member e (rev x)) (member e x))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t :in-theory (disable member-rev))))
;=> error
(defthm member-rev-use
  (implies (member e (rev x)) (member e x))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t)))
;=> ok
;; not a test: the value of (member e (rev x)) is not that of (member e x)
(defthm member-rev-as-value
  (equal (member e (rev x)) (member e x))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t)))
;=> error
