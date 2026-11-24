(include-book "centaur/fty/top" :dir :system)

(fty::deftagsum aexp
  (:n ((val integerp)))
  (:v ((name symbolp)))
  (:plus ((left aexp) (right aexp))))

(fty::deftagsum bexp
  (:bc ((val booleanp)))
  (:not ((arg bexp)))
  (:and ((left bexp) (right bexp)))
  (:less ((left aexp) (right aexp))))

(defun lookup (x s)
  (cond ((atom s) 0)
        ((equal (car (car s)) x) (ifix (cdr (car s))))
        (t (lookup x (cdr s)))))

(defun aval (a s)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n (aexp-n->val a)
    :v (lookup (aexp-v->name a) s)
    :plus (+ (aval (aexp-plus->left a) s) (aval (aexp-plus->right a) s))))

(defun bval (b s)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc (bexp-bc->val b)
    :not (not (bval (bexp-not->arg b) s))
    :and (and (bval (bexp-and->left b) s) (bval (bexp-and->right b) s))
    :less (< (aval (bexp-less->left b) s) (aval (bexp-less->right b) s))))

(defun plus-opt (a b)
  (cond ((and (equal (aexp-kind a) :n) (equal (aexp-kind b) :n))
         (aexp-n (+ (aexp-n->val a) (aexp-n->val b))))
        ((and (equal (aexp-kind a) :n) (equal (aexp-n->val a) 0)) (aexp-fix b))
        ((and (equal (aexp-kind b) :n) (equal (aexp-n->val b) 0)) (aexp-fix a))
        (t (aexp-plus a b))))

(defthm aval-of-aexp-fix
  (equal (aval (aexp-fix a) s) (aval a s)))

(defthm integerp-lookup (integerp (lookup x s)))

(defthm integerp-aval (integerp (aval a s)))

(defthm aval-plus-opt
  (equal (aval (plus-opt a b) s) (+ (aval a s) (aval b s)))
  :hints (("Goal" :expand ((aval (aexp-plus a b) s) (aval a s) (aval b s)))))

(in-theory (disable plus-opt))

(defun asimp (a)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n (aexp-fix a)
    :v (aexp-fix a)
    :plus (plus-opt (asimp (aexp-plus->left a)) (asimp (aexp-plus->right a)))))

(defthm aval-asimp
  (equal (aval (asimp a) s) (aval a s)))

(defun less-opt (a b)
  (if (and (equal (aexp-kind a) :n) (equal (aexp-kind b) :n))
      (bexp-bc (< (aexp-n->val a) (aexp-n->val b)))
    (bexp-less a b)))

(defun not-opt (b)
  (if (equal (bexp-kind b) :bc)
      (bexp-bc (not (bexp-bc->val b)))
    (bexp-not b)))

(defun and-opt (a b)
  (cond ((equal (bexp-kind a) :bc) (if (bexp-bc->val a) (bexp-fix b) (bexp-bc nil)))
        ((equal (bexp-kind b) :bc) (if (bexp-bc->val b) (bexp-fix a) (bexp-bc nil)))
        (t (bexp-and a b))))

(defthm booleanp-bval (booleanp (bval b s)))

(defthm bval-of-bexp-fix
  (equal (bval (bexp-fix b) s) (bval b s)))

(defthm bval-less-opt
  (equal (bval (less-opt a b) s) (< (aval a s) (aval b s))))

(defthm bval-not-opt
  (equal (bval (not-opt b) s) (not (bval b s)))
  :hints (("Goal" :expand ((bval (bexp-not b) s) (bval b s)))))

(defthm bval-and-opt
  (equal (bval (and-opt a b) s) (and (bval a s) (bval b s)))
  :hints (("Goal" :expand ((bval (bexp-and a b) s) (bval a s) (bval b s)))))

(in-theory (disable less-opt not-opt and-opt))

(defun bsimp (b)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc (bexp-fix b)
    :not (not-opt (bsimp (bexp-not->arg b)))
    :and (and-opt (bsimp (bexp-and->left b)) (bsimp (bexp-and->right b)))
    :less (less-opt (asimp (bexp-less->left b)) (asimp (bexp-less->right b)))))

(defthm bval-bsimp
  (equal (bval (bsimp b) s) (bval b s)))
