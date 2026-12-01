#!/usr/bin/env node
// A static server for the editor: node web/serve.js [port], then open
// http://127.0.0.1:PORT/web/ (it serves cannon-lisp/, so that the editor can
// load ../wasm/ and the benchmark files as examples). Port 0 takes a free
// one; the first line printed is the page's URL.
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('..', import.meta.url));
const types = { '.html': 'text/html', '.js': 'text/javascript', '.mjs': 'text/javascript', '.wasm': 'application/wasm', '.canon': 'text/plain; charset=utf-8', '.lisp': 'text/plain; charset=utf-8', '.css': 'text/css', '.md': 'text/plain; charset=utf-8' };
const port = Number(process.argv[2] ?? 8000);
const server = createServer(async (req, res) => {
  let path = normalize(decodeURIComponent(new URL(req.url, 'http://x').pathname)).replace(/^(\.\.[/\\])+/, '');
  if (path === '/') { res.writeHead(302, { location: '/web/' }); res.end(); return; }
  if (path.endsWith('/')) path += 'index.html';
  const file = join(root, path);
  try {
    const data = await readFile(file);
    res.writeHead(200, { 'content-type': types[extname(file)] ?? 'application/octet-stream' });
    res.end(data);
  } catch {
    res.writeHead(404); res.end('not found');
  }
}).listen(port, '127.0.0.1', () => console.log(`http://127.0.0.1:${server.address().port}/web/`));
