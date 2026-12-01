#lang provable-lisp
(import "core.lisp")
(defimpl ColorShow (Show Color)
  (show ((x Color)) String (match x (red "red") (green "green") ((rgb _ _ _) "mixed"))))
(defun describe ((S (Show T)) (x T)) String (S.show x))
