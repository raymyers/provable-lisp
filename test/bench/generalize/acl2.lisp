; test/bench/generalize: theorems ACL2 8.7 proves with no helper lemma, by
; destructor elimination, fertilization and generalization in a nested
; induction. The Provable Lisp statements are in rev.provable.
(set-gag-mode nil)
(defun app (x y) (if (endp x) y (cons (car x) (app (cdr x) y))))
(defun rev (x) (if (endp x) nil (app (rev (cdr x)) (list (car x)))))
(defun sum (x) (if (endp x) 0 (+ (nfix (car x)) (sum (cdr x)))))
(defun cnt (e x) (if (endp x) 0 (if (equal e (car x)) (+ 1 (cnt e (cdr x))) (cnt e (cdr x)))))
(defun mem (e x) (if (endp x) nil (if (equal e (car x)) t (mem e (cdr x)))))
(defthm rev-rev (implies (true-listp x) (equal (rev (rev x)) x)) :rule-classes nil)
(defthm len-rev (equal (len (rev x)) (len x)) :rule-classes nil)
(defthm sum-rev (equal (sum (rev x)) (sum x)) :rule-classes nil)
(defthm cnt-rev (equal (cnt e (rev x)) (cnt e x)) :rule-classes nil)
(defthm mem-rev (iff (mem e (rev x)) (mem e x)) :rule-classes nil)
(good-bye)
