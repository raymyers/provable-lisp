(list "(" ")" @end) @indent

; pythonic: inside a group; after a line that ends in a colon, the next is
; indented by config.toml's increase_indent_pattern
(parens ")" @end) @indent
(brackets "[" "]" @end) @indent
