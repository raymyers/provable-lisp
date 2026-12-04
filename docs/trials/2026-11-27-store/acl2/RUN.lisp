; RUN, over the agent's STORE-PUT, STORE-DEL and STORE-GET (loaded after
; store.lisp, as SPEC.provable's run over the declared functions).

(in-package "ACL2")

(defun run (cs tr)
  (if (atom cs)
      nil
    (let ((c (car cs)))
      (case (car c)
        (:put (run (cdr cs) (store-put (cadr c) (caddr c) tr)))
        (:del (run (cdr cs) (store-del (cadr c) tr)))
        (otherwise (cons (store-get (cadr c) tr) (run (cdr cs) tr)))))))
