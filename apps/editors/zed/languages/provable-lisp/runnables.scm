; A run button on every theorem: the tasks tagged `provable-lisp-defthm` get
; its name as $ZED_CUSTOM_NAME (see apps/editors/zed/README.md).
(list
  .
  (symbol) @run @_head
  (#eq? @_head "defthm")
  .
  (symbol) @NAME
  (#set! tag provable-lisp-defthm))

; pythonic: thm NAME
(definition
  kind: (def_keyword) @run @_head
  (#eq? @_head "thm")
  name: (_) @NAME
  (#set! tag provable-lisp-defthm))
