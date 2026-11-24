#!/usr/bin/env node
// The `canon` command (cannon-lisp-core.md):
//   canon run FILE | check FILE [--verdict] [-o CERT] | ask FILE 'QUERY' | audit SPEC | explain CODE | guide TOPIC

import { Program } from './canon/elaborate.js';
import { CanonError, read, show, pretty } from './canon/reader.js';
import { Interp, showValue } from './canon/eval.js';
import { explain, guide, GUIDE_TOPICS } from './canon/docs.js';
import { gate } from './canon/gate.js';
import { ask } from './canon/ask.js';
import { audit } from './canon/audit.js';

const COMMANDS = ['run', 'check', 'ask', 'audit', 'explain', 'guide'];
const [cmd, ...args] = process.argv.slice(2);

const print = (x) => process.stdout.write(pretty(x) + '\n');
const errorForm = (e) => ['error', e.name_, ':code', e.code, { str: e.message }, ...e.extra];

function load(file) {
  const prog = new Program();
  prog.loadBase();
  const f = prog.loadFile(file);
  return { prog, file: f };
}

async function main() {
  switch (cmd) {
    case 'run': {
      const { prog } = load(args[0]);
      const m = prog.defs.get('main');
      if (!m) throw new CanonError('main', 'E002', `${args[0]} has no main`);
      new Interp(prog).call('main', []);
      return 0;
    }
    case 'check': {
      const verdict = args.includes('--verdict');
      const oi = args.indexOf('-o');
      const cert = oi >= 0 ? args[oi + 1] : null;
      const file = args.find((a, i) => !a.startsWith('-') && args[i - 1] !== '-o');
      let loaded;
      try { loaded = load(file); } catch (e) {
        if (!(e instanceof CanonError)) throw e;
        print(errorForm(e));
        print(['gate', file, 'SPEC-OPEN']);
        return 1;
      }
      const r = await gate(loaded.prog, loaded.file, { verdict, cert, print });
      return r.proven ? 0 : 1;
    }
    case 'ask': {
      const { prog, file } = load(args[0]);
      const q = read(args[1] ?? '', 'query');
      if (q.length !== 1) throw new CanonError('query', 'E001', 'ask takes one query, such as (eval term)');
      for (const out of await ask(prog, file, q[0])) {
        if (typeof out === 'string') process.stdout.write(out + '\n'); else print(out);
      }
      return 0;
    }
    case 'audit': {
      const { prog, file } = load(args[0]);
      print(await audit(prog, file));
      return 0;
    }
    case 'explain': {
      const page = explain(args[0]);
      if (!page) { process.stderr.write(`no code ${args[0]}\n`); return 2; }
      process.stdout.write(page);
      return 0;
    }
    case 'guide': {
      const g = guide(args[0]);
      if (!g) { process.stderr.write(`topics: ${GUIDE_TOPICS.join(', ')}\n`); return 2; }
      process.stdout.write(g);
      return 0;
    }
    default:
      process.stderr.write(`usage: canon (${COMMANDS.join('|')}) ...\n`);
      return 2;
  }
}

main().then((code) => process.exit(code), (e) => {
  if (e instanceof CanonError) { print(errorForm(e)); process.exit(1); }
  throw e;
});
