(load "./extracted/solution-core.lisp")

(in-package :canon-user)

(defun read-lines (path)
  (with-open-file (in path)
    (loop for line = (read-line in nil)
          while line collect line)))

(let ((nums (mapcar #'parse-integer (read-lines "./input.txt"))))
  (let ((top-3 (top-3-items nums)) (bottom-3 (bottom-3-items nums)))
    (format t "Top 3: ~A~%" top-3)
    (format t "Product: ~A~%~%" (reduce '* top-3))
    (format t "Bottom 3: ~A~%" bottom-3)
    (format t "Product: ~A~%" (reduce '* bottom-3)))
  )
