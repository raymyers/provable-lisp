const R = ['CONSP', 'SYMBOLP', 'STRINGP', 'CHARACTERP', 'ACL2_NUMBERP'];
let out = '-- Disjointness of the types (Axiom 14), as equations: R1_R2e from `R1 a = T`, and in context form R1_R2d\n';
for (const a of R) for (const b of R) if (a !== b) {
  out += `theorem ${a}_${b}e (h: $ ${a} a = T $): $ ${b} a = NIL $ = '(trud @ NOT_e @ IMPLIES_mp (a1i ${a}_${b}) (holds_eqT @ a1i h));\n`;
  out += `theorem ${a}_${b}d (h: $ G -> ${a} a = T $): $ G -> ${b} a = NIL $ = '(NOT_e @ IMPLIES_mp (a1i ${a}_${b}) (holds_eqT h));\n`;
}
out += '\n-- Terms with different types are distinct\n';
for (const a of R) out += `theorem ne_${a} (h1: $ ${a} a = T $) (h2: $ ${a} b = NIL $): $ a != b $ =\n'(mt (eqtr3d (a1i h1) (eqtrd (${a}eqd id) (a1i h2))) T_ne_NIL);\n`;
process.stdout.write(out);
