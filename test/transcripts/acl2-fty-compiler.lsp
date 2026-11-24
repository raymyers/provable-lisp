; logic: acl2
; A sequel to acl2-fty-aexpr.lsp: McCarthy and Painter's "Correctness of a
; compiler for arithmetic expressions" (1967), with multiplication added as in
; their section 6. Expressions are compiled for a single-address machine with
; an accumulator and instructions li, load, sto and add (and mul); temporary
; results go to registers t, t+1, ... Theorem 1 says the compiled code leaves
; the value of the expression in the accumulator and changes no register below
; t. Everything is checked by mm0-c.
;
; Variables live in a read-only region (the environment env), so the paper's
; hypothesis (4.8), that the machine holds the source variables, holds by
; construction; registers are numbered, and memory is an association list.
;
; The file also runs unchanged in ACL2 8.6 with the community books, where
; every event succeeds. As here, ACL2 finds the induction for outcome-app by
; itself but needs the :induct hints for the two compiler theorems.

;; == The source language (as in acl2-fty-aexpr.lsp)
(include-book "centaur/fty/top" :dir :system)
;=> ok
(fty::deftagsum aexpr
  (:num ((val natp)))
  (:var ((name symbolp)))
  (:plus ((left aexpr) (right aexpr)))
  (:times ((left aexpr) (right aexpr))))
;=> ok
(defun lookup (name env)
  (cond ((atom env) 0)
        ((equal (car (car env)) name) (nfix (cdr (car env))))
        (t (lookup name (cdr env)))))
;=> ok
; (2.1) value(e, xi)
(defun aexpr-eval (x env)
  (declare (xargs :measure (aexpr-count x)))
  (aexpr-case x
    :num (aexpr-num->val x)
    :var (lookup (aexpr-var->name x) env)
    :plus (+ (aexpr-eval (aexpr-plus->left x) env) (aexpr-eval (aexpr-plus->right x) env))
    :times (* (aexpr-eval (aexpr-times->left x) env) (aexpr-eval (aexpr-times->right x) env))))
;=> ok

;; == The machine
; (3.1)-(3.4): the instructions, with their analytic and synthetic syntax
(fty::deftagsum instr
  (:li ((val natp)))
  (:load ((name symbolp)))
  (:sto ((adr acl2-numberp)))
  (:add ((adr acl2-numberp)))
  (:mul ((adr acl2-numberp))))
;=> ok
; (3.8)-(3.10): c(x, mem) and a(x, v, mem) on registers
(defun reg (x mem)
  (cond ((atom mem) 0)
        ((equal (car (car mem)) x) (cdr (car mem)))
        (t (reg x (cdr mem)))))
;=> ok
(defun set-reg (x v mem) (cons (cons x v) mem))
;=> ok
(defthm reg-of-set-reg
  (equal (reg x (set-reg y v mem)) (if (equal x y) v (reg x mem))))
;=> ok
; (3.11) step: a state is (cons ac mem)
(defun exec-instr (i st env)
  (instr-case i
    :li (cons (instr-li->val i) (cdr st))
    :load (cons (lookup (instr-load->name i) env) (cdr st))
    :sto (cons (car st) (set-reg (instr-sto->adr i) (car st) (cdr st)))
    :add (cons (+ (reg (instr-add->adr i) (cdr st)) (car st)) (cdr st))
    :mul (cons (* (reg (instr-mul->adr i) (cdr st)) (car st)) (cdr st))))
;=> ok
; (3.12) outcome(p, eta)
(defun outcome (p st env)
  (if (consp p) (outcome (cdr p) (exec-instr (car p) st env) env) st))
;=> ok
(defun app (x y) (if (consp x) (cons (car x) (app (cdr x) y)) y))
;=> ok
; (3.13)
(defthm outcome-app
  (equal (outcome (app p1 p2) st env) (outcome p2 (outcome p1 st env) env))
  :hints (("Goal" :induct (outcome p1 st env))))
;=> ok

;; == The compiler
; (4.2) compile(e, t)
(defun aexpr-compile (x tmp)
  (declare (xargs :measure (aexpr-count x)))
  (aexpr-case x
    :num (list (instr-li (aexpr-num->val x)))
    :var (list (instr-load (aexpr-var->name x)))
    :plus (app (aexpr-compile (aexpr-plus->left x) tmp)
               (cons (instr-sto tmp)
                     (app (aexpr-compile (aexpr-plus->right x) (+ tmp 1))
                          (list (instr-add tmp)))))
    :times (app (aexpr-compile (aexpr-times->left x) tmp)
                (cons (instr-sto tmp)
                      (app (aexpr-compile (aexpr-times->right x) (+ tmp 1))
                           (list (instr-mul tmp)))))))
;=> ok
; the paper's example, (x + 3) + (x + (y + 2)), compiled with t = 10
(aexpr-compile (aexpr-plus (aexpr-plus (aexpr-var 'x) (aexpr-num 3))
                           (aexpr-plus (aexpr-var 'x) (aexpr-plus (aexpr-var 'y) (aexpr-num 2))))
               10)
;=> ((:LOAD X) (:STO 10) (:LI 3) (:ADD 10) (:STO 10) (:LOAD X) (:STO 11) (:LOAD Y) (:STO 12) (:LI 2) (:ADD 12) (:ADD 11) (:ADD 10))
(car (outcome (aexpr-compile (aexpr-plus (aexpr-plus (aexpr-var 'x) (aexpr-num 3))
                                          (aexpr-plus (aexpr-var 'x) (aexpr-plus (aexpr-var 'y) (aexpr-num 2))))
                              10)
              (cons 0 nil) '((x . 4) (y . 1))))
;=> 14

;; == Correctness
; the induction of section 5: on the expression, with the temporary t and the
; machine state of each summand's code
(defun compile-ind (x tmp st env)
  (declare (xargs :measure (aexpr-count x)) (irrelevant tmp st env))
  (aexpr-case x
    :num nil
    :var nil
    :plus (list (compile-ind (aexpr-plus->left x) tmp st env)
                (compile-ind (aexpr-plus->right x) (+ tmp 1)
                             (exec-instr (instr-sto tmp) (outcome (aexpr-compile (aexpr-plus->left x) tmp) st env) env)
                             env))
    :times (list (compile-ind (aexpr-times->left x) tmp st env)
                 (compile-ind (aexpr-times->right x) (+ tmp 1)
                              (exec-instr (instr-sto tmp) (outcome (aexpr-compile (aexpr-times->left x) tmp) st env) env)
                              env))))
;=> ok
; registers below t are not changed
(defthm compile-preserves-low-registers
  (implies (and (acl2-numberp tmp) (< x tmp))
           (equal (reg x (cdr (outcome (aexpr-compile e tmp) st env)))
                  (reg x (cdr st))))
  :hints (("Goal" :induct (compile-ind e tmp st env))))
;=> ok
; the value ends up in the accumulator
(defthm compile-computes-value
  (implies (acl2-numberp tmp)
           (equal (car (outcome (aexpr-compile e tmp) st env))
                  (aexpr-eval e env)))
  :hints (("Goal" :induct (compile-ind e tmp st env))))
;=> ok
; Theorem 1: outcome(compile(e, t), eta) =_t a(ac, value(e, xi), eta)
(defthm mccarthy-painter
  (implies (and (acl2-numberp tmp) (< x tmp))
           (and (equal (car (outcome (aexpr-compile e tmp) st env)) (aexpr-eval e env))
                (equal (reg x (cdr (outcome (aexpr-compile e tmp) st env))) (reg x (cdr st))))))
;=> ok
