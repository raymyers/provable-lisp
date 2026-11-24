; logic: acl2
; A sequel to acl2-fty-compiler.lsp: a verified compiler from IMP, a small
; imperative language with assignment, sequencing, conditionals and while
; loops, to a stack machine with relative jumps. The design follows the
; textbook one (Nipkow and Klein, "Concrete Semantics", chapter 8), written
; afresh here: boolean expressions compile to code that leaves 1 or 0 on the
; stack, and jumps are taken on 0.
;
; The source semantics is big-step with fuel: (ceval c s n) runs c from memory
; s with at most n nested steps, and gives :timeout if that is not enough. The
; machine is run for a number of steps given by a clock function (ccount), as
; in ACL2 proofs about machine code, and code is placed in a larger program
; with (code-at p o c): the instructions c occur in p from position o.
;
; Theorem: if the source program terminates within its fuel, its compiled code,
; run from the start for (ccount c s n) steps, ends at the end of the code with
; an empty stack and the same memory as the source program.
;
; Everything is checked by mm0-c. The file also runs unchanged in ACL2 8.6 with
; the community books, where the same hints are needed: the :induct hints for
; the three compiler lemmas and code-at-app-self, and the :use hint for
; code-at-self. ACL2 also needs cfg and mstep disabled.

(include-book "centaur/fty/top" :dir :system)
;=> ok

;; == IMP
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

(fty::deftagsum com
  (:skip ())
  (:assign ((name symbolp) (val aexp)))
  (:seq ((first com) (second com)))
  (:if ((test bexp) (then com) (else com)))
  (:while ((test bexp) (body com))))
;=> ok

(defun lookup (x s)
  (cond ((atom s) 0)
        ((equal (car (car s)) x) (cdr (car s)))
        (t (lookup x (cdr s)))))
;=> ok

(defun update (x v s) (cons (cons x v) s))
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

;; big-step semantics with fuel n; every recursive call uses one unit, and
;; running out gives :timeout, which then stays :timeout
(defun ceval (c s n)
  (declare (xargs :measure (nfix n)))
  (if (or (zp n) (equal s :timeout))
      :timeout
    (com-case c
      :skip s
      :assign (update (com-assign->name c) (aval (com-assign->val c) s) s)
      :seq (ceval (com-seq->second c) (ceval (com-seq->first c) s (- n 1)) (- n 1))
      :if (if (bval (com-if->test c) s)
              (ceval (com-if->then c) s (- n 1))
            (ceval (com-if->else c) s (- n 1)))
      :while (if (bval (com-while->test c) s)
                 (ceval c (ceval (com-while->body c) s (- n 1)) (- n 1))
               s))))
;=> ok

;; == The stack machine
(fty::deftagsum instr
  (:push ((val integerp)))
  (:load ((name symbolp)))
  (:store ((name symbolp)))
  (:add ())
  (:less ())
  (:jmp ((ofs integerp)))
  (:jmpz ((ofs integerp))))
;=> ok

(defun fetch (pc p)
  (declare (xargs :measure (len p)))
  (cond ((atom p) nil)
        ((equal pc 0) (car p))
        (t (fetch (- pc 1) (cdr p)))))
;=> ok

;; a configuration: program counter, stack, memory
(defun cfg (pc stk s) (list pc stk s))
;=> ok

(defun exec1 (i pc stk s)
  (instr-case i
    :push (cfg (+ pc 1) (cons (instr-push->val i) stk) s)
    :load (cfg (+ pc 1) (cons (lookup (instr-load->name i) s) stk) s)
    :store (cfg (+ pc 1) (cdr stk) (update (instr-store->name i) (car stk) s))
    :add (cfg (+ pc 1) (cons (+ (car (cdr stk)) (car stk)) (cdr (cdr stk))) s)
    :less (cfg (+ pc 1) (cons (if (< (car (cdr stk)) (car stk)) 1 0) (cdr (cdr stk))) s)
    :jmp (cfg (+ pc 1 (instr-jmp->ofs i)) stk s)
    :jmpz (cfg (if (equal (car stk) 0) (+ pc 1 (instr-jmpz->ofs i)) (+ pc 1)) (cdr stk) s)))
;=> ok

(defun mstep (p c)
  (exec1 (fetch (car c) p) (car c) (car (cdr c)) (car (cdr (cdr c)))))
;=> ok

(defthm mstep-cfg
  (equal (mstep p (cfg pc stk s)) (exec1 (fetch pc p) pc stk s)))
;=> ok

(in-theory (disable cfg mstep))
;=> ok

(defun run (p k c)
  (if (zp k) c (run p (- k 1) (mstep p c))))
;=> ok

(defun app (x y) (if (consp x) (cons (car x) (app (cdr x) y)) y))
;=> ok

(defthm len-app (equal (len (app x y)) (+ (len x) (len y))))
;=> ok

(defthm app-assoc (equal (app (app x y) z) (app x (app y z))))
;=> ok

(defthm fetch-len-app
  (implies (consp b) (equal (fetch (len a) (app a b)) (car b))))
;=> ok

;; clocks are combined with clk+, which stays closed during proofs
(defun clk+ (i j) (+ (nfix i) (nfix j)))
;=> ok

(defthm run-clk+
  (equal (run p (clk+ i j) c) (run p j (run p i c))))
;=> ok

(defthm run-0 (equal (run p 0 c) c))
;=> ok
(defthm run-1 (equal (run p 1 c) (mstep p c)))
;=> ok

(in-theory (disable clk+))
;=> ok

;; c occurs in p starting at position o
(defun code-at (p o c)
  (declare (xargs :measure (len c)))
  (if (consp c)
      (and (equal (fetch o p) (car c)) (code-at p (+ o 1) (cdr c)))
    t))
;=> ok

(defthm code-at-app
  (implies (acl2-numberp o)
           (equal (code-at p o (app a b))
                  (and (code-at p o a) (code-at p (+ o (len a)) b)))))
;=> ok

;; == The compiler
(defun acomp (a)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n (list (instr-push (aexp-n->val a)))
    :v (list (instr-load (aexp-v->name a)))
    :plus (app (acomp (aexp-plus->left a))
               (app (acomp (aexp-plus->right a)) (list (instr-add))))))
;=> ok

(defun bcomp (b)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc (list (instr-push (if (bexp-bc->val b) 1 0)))
    :not (app (bcomp (bexp-not->arg b)) (list (instr-push 1) (instr-less)))
    :and (cons (instr-push 1)
               (app (bcomp (bexp-and->left b))
                    (app (bcomp (bexp-and->right b)) (list (instr-add) (instr-less)))))
    :less (app (acomp (bexp-less->left b))
               (app (acomp (bexp-less->right b)) (list (instr-less))))))
;=> ok

(defun ccomp (c)
  (declare (xargs :measure (com-count c)))
  (com-case c
    :skip nil
    :assign (app (acomp (com-assign->val c)) (list (instr-store (com-assign->name c))))
    :seq (app (ccomp (com-seq->first c)) (ccomp (com-seq->second c)))
    :if (app (bcomp (com-if->test c))
             (cons (instr-jmpz (+ (len (ccomp (com-if->then c))) 1))
                   (app (ccomp (com-if->then c))
                        (cons (instr-jmp (len (ccomp (com-if->else c))))
                              (ccomp (com-if->else c))))))
    :while (app (bcomp (com-while->test c))
                (cons (instr-jmpz (+ (len (ccomp (com-while->body c))) 1))
                      (app (ccomp (com-while->body c))
                           (list (instr-jmp (- (+ (len (bcomp (com-while->test c)))
                                                  (len (ccomp (com-while->body c)))
                                                  2)))))))))
;=> ok

;; an example: sum := 0; i := 0; while i < 5 do (sum := sum + i; i := i + 1)
(defconst *sum-prog*
  (com-seq (com-assign (quote sum) (aexp-n 0))
    (com-seq (com-assign (quote i) (aexp-n 0))
      (com-while (bexp-less (aexp-v (quote i)) (aexp-n 5))
        (com-seq (com-assign (quote sum) (aexp-plus (aexp-v (quote sum)) (aexp-v (quote i))))
                 (com-assign (quote i) (aexp-plus (aexp-v (quote i)) (aexp-n 1))))))))
;=> ok

(ccomp *sum-prog*)
;=> ((:PUSH 0) (:STORE SUM) (:PUSH 0) (:STORE I) (:LOAD I) (:PUSH 5) (:LESS) (:JMPZ 9) (:LOAD SUM) (:LOAD I) (:ADD) (:STORE SUM) (:LOAD I) (:PUSH 1) (:ADD) (:STORE I) (:JMP -13))

(lookup (quote sum) (ceval *sum-prog* nil 100))
;=> 10

;; == Correctness
;; the number of steps the code of an expression takes
(defun aclk (a)
  (declare (xargs :measure (aexp-count a)))
  (aexp-case a
    :n 1
    :v 1
    :plus (clk+ (aclk (aexp-plus->left a)) (clk+ (aclk (aexp-plus->right a)) 1))))
;=> ok

(defun bclk (b)
  (declare (xargs :measure (bexp-count b)))
  (bexp-case b
    :bc 1
    :not (clk+ (bclk (bexp-not->arg b)) (clk+ 1 1))
    :and (clk+ 1 (clk+ (bclk (bexp-and->left b)) (clk+ (bclk (bexp-and->right b)) (clk+ 1 1))))
    :less (clk+ (aclk (bexp-less->left b)) (clk+ (aclk (bexp-less->right b)) 1))))
;=> ok

(defun acomp-ind (a o stk s)
  (declare (xargs :measure (aexp-count a)) (irrelevant o stk s))
  (aexp-case a
    :n nil
    :v nil
    :plus (list (acomp-ind (aexp-plus->left a) o stk s)
                (acomp-ind (aexp-plus->right a) (+ o (len (acomp (aexp-plus->left a))))
                           (cons (aval (aexp-plus->left a) s) stk) s))))
;=> ok

(defthm acomp-correct
  (implies (and (acl2-numberp o) (code-at p o (acomp a)))
           (equal (run p (aclk a) (cfg o stk s))
                  (cfg (+ o (len (acomp a))) (cons (aval a s) stk) s)))
  :hints (("Goal" :induct (acomp-ind a o stk s))))
;=> ok

(defun bcomp-ind (b o stk s)
  (declare (xargs :measure (bexp-count b)) (irrelevant o stk s))
  (bexp-case b
    :bc nil
    :not (bcomp-ind (bexp-not->arg b) o stk s)
    :and (list (bcomp-ind (bexp-and->left b) (+ o 1) (cons 1 stk) s)
               (bcomp-ind (bexp-and->right b) (+ o 1 (len (bcomp (bexp-and->left b))))
                          (cons (if (bval (bexp-and->left b) s) 1 0) (cons 1 stk)) s))
    :less nil))
;=> ok

(defthm bcomp-correct
  (implies (and (acl2-numberp o) (code-at p o (bcomp b)))
           (equal (run p (bclk b) (cfg o stk s))
                  (cfg (+ o (len (bcomp b))) (cons (if (bval b s) 1 0) stk) s)))
  :hints (("Goal" :induct (bcomp-ind b o stk s))))
;=> ok

;; the number of machine steps the compiled code takes
(defun ccount (c s n)
  (declare (xargs :measure (nfix n)))
  (if (or (zp n) (equal s :timeout))
      0
    (com-case c
      :skip 0
      :assign (clk+ (aclk (com-assign->val c)) 1)
      :seq (clk+ (ccount (com-seq->first c) s (- n 1))
                 (ccount (com-seq->second c) (ceval (com-seq->first c) s (- n 1)) (- n 1)))
      :if (if (bval (com-if->test c) s)
              (clk+ (bclk (com-if->test c)) (clk+ 1 (clk+ (ccount (com-if->then c) s (- n 1)) 1)))
            (clk+ (bclk (com-if->test c)) (clk+ 1 (ccount (com-if->else c) s (- n 1)))))
      :while (if (bval (com-while->test c) s)
                 (clk+ (bclk (com-while->test c))
                       (clk+ 1 (clk+ (ccount (com-while->body c) s (- n 1))
                                     (clk+ 1 (ccount c (ceval (com-while->body c) s (- n 1)) (- n 1))))))
               (clk+ (bclk (com-while->test c)) 1)))))
;=> ok

;; the compiled example, run for that many steps, also leaves sum = 10
(lookup (quote sum) (car (cdr (cdr (run (ccomp *sum-prog*) (ccount *sum-prog* nil 100) (cfg 0 nil nil))))))
;=> 10

(defun ccomp-ind (c s n o)
  (declare (xargs :measure (nfix n)) (irrelevant o))
  (if (or (zp n) (equal s :timeout))
      nil
    (com-case c
      :skip nil
      :assign nil
      :seq (list (ccomp-ind (com-seq->first c) s (- n 1) o)
                 (ccomp-ind (com-seq->second c) (ceval (com-seq->first c) s (- n 1)) (- n 1)
                            (+ o (len (ccomp (com-seq->first c))))))
      :if (list (ccomp-ind (com-if->then c) s (- n 1) (+ o (len (bcomp (com-if->test c))) 1))
                (ccomp-ind (com-if->else c) s (- n 1)
                           (+ o (len (bcomp (com-if->test c))) 1 (len (ccomp (com-if->then c))) 1)))
      :while (list (ccomp-ind (com-while->body c) s (- n 1) (+ o (len (bcomp (com-while->test c))) 1))
                   (ccomp-ind c (ceval (com-while->body c) s (- n 1)) (- n 1) o)))))
;=> ok

(defthm ccomp-correct
  (implies (and (acl2-numberp o)
                (code-at p o (ccomp c))
                (not (equal (ceval c s n) :timeout)))
           (equal (run p (ccount c s n) (cfg o stk s))
                  (cfg (+ o (len (ccomp c))) stk (ceval c s n))))
  :hints (("Goal" :induct (ccomp-ind c s n o))))
;=> ok

;; the compiled program occurs in itself at 0
(defun code-at-self-ind (a c)
  (if (consp c) (code-at-self-ind (app a (list (car c))) (cdr c)) a))
;=> ok

(defthm code-at-app-self
  (code-at (app a c) (len a) c)
  :hints (("Goal" :induct (code-at-self-ind a c))))
;=> ok

(defthm code-at-self
  (code-at c 0 c)
  :hints (("Goal" :use ((:instance code-at-app-self (a nil))))))
;=> ok

;; Compiled code computes the same final memory as the source program.
(defthm compiler-correct
  (implies (not (equal (ceval c s n) :timeout))
           (equal (run (ccomp c) (ccount c s n) (cfg 0 nil s))
                  (cfg (len (ccomp c)) nil (ceval c s n)))))
;=> ok

;=> ok
