#!/usr/bin/env node
// The `canon` command (cannon-lisp-core.md). Nothing is implemented yet:
// every command reports that, so the feature tests (test/spec.mjs) are all todo.

const COMMANDS = ['run', 'check', 'ask', 'audit', 'explain', 'guide'];
const [cmd] = process.argv.slice(2);
if (!COMMANDS.includes(cmd)) {
  process.stderr.write(`usage: canon (${COMMANDS.join('|')}) ...\n`);
  process.exit(2);
}
process.stdout.write(`(error canon :code E000 "canon ${cmd} is not implemented")\n`);
process.exit(2);
