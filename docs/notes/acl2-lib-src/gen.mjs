const num = (n) => {
  if (n === 0) return '0'; if (n === 1) return '1';
  const inner = num(n >> 1);
  return `${n & 1 ? 'B1' : 'B0'} ${/ /.test(inner) ? '(' + inner + ')' : inner}`;
};
const names = ['WITNESS','KEYWORD','LISP','ACL2','ACL2-OUTPUT-CHANNEL','ACL2-INPUT-CHANNEL','ACL2-PC','ACL2-USER','NIL','STRING','T','LIST'];
const chars = [...new Set(names.join(''))].sort();
const cname = (c) => c === '-' ? 'c_dash' : 'c_' + c;
for (const c of chars) console.log(`--| The character \`#\\${c}\` (code ${c.charCodeAt(0)}).\ndef ${cname(c)}: obj = $ CODE_CHAR (${num(c.charCodeAt(0))}) $;`);
console.log();
const str = (s) => { let t = 'NIL'; for (const c of [...s].reverse()) t = `CONS ${cname(c)} ${t === 'NIL' ? t : '(' + t + ')'}`; return t; };
for (const s of names) console.log(`--| The string \`"${s}"\`.\ndef s_${s.replace(/-/g,'_')}: obj = $ STR (${str(s)}) $;`);
console.log(num(256));
