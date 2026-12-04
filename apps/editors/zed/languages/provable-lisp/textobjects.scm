(source_file
  (list
    .
    (symbol) @_def
    (#any-of? @_def "defun" "defthm" "deftest" "deftype" "defalias" "definterface" "defimpl" "defprop" "defproof" "axiom" "declare")
    .
    (_)
    (_)* @function.inside) @function.around)

(comment)+ @comment.around

; pythonic
(pythonic
  (form
    .
    (definition)) @function.around)

(hash_comment)+ @comment.around
