(load "./extracted/solution-core.lisp")

(in-package :canon-user)

(defun read-space-from-char (x)
  (case x
    (#\# (make-t))
    (#\. (make-g))
    (otherwise nil)))

(defun read-spaces-from-string (str)
  (mapcar #'read-space-from-char (coerce str 'list)))

(defun read-lines (path)
  (with-open-file (in path)
    (loop for line = (read-line in nil)
          while line collect line)))

(let ((land (mapcar #'read-spaces-from-string (read-lines "./input.txt"))))

  (format cl:t "rows ~A~%" (length land))
  (format cl:t "cols ~A~%" (length (car land)))
  (format cl:t "squares ~A~%" (count-squares land 0 (length land) 0))
)
