// usage: node patch.mjs file patchfile ; patchfile = blocks separated by lines "<<<<", "====", ">>>>"
import fs from 'node:fs';
const [F, P] = process.argv.slice(2);
let t = fs.readFileSync(F, 'utf8');
const src = fs.readFileSync(P, 'utf8');
const re = /<<<<\n([\s\S]*?)\n====\n([\s\S]*?)\n>>>>/g;
let m, n = 0;
while ((m = re.exec(src))) {
  const [_, a, b] = m;
  const i = t.indexOf(a);
  if (i < 0 || t.indexOf(a, i + 1) >= 0) { console.error('not unique/not found:\n' + a.slice(0, 200)); process.exit(1); }
  t = t.slice(0, i) + b + t.slice(i + a.length); n++;
}
fs.writeFileSync(F, t); console.log('applied', n);
