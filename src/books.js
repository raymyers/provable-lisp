// Books for include-book: "centaur/fty/top" is books/centaur/fty/top.lisp.
// Event processing is synchronous, so the text of every book a session may
// include is loaded beforehand (preloadBooks) into session.bookCache.

import { readEvents } from './sexp.js';

/** Book names included by top-level forms of `text`. */
function includedBooks(text) {
  const { events } = readEvents(text);
  const out = [];
  for (const { sexp } of events) {
    if (Array.isArray(sexp) && sexp[0] === 'INCLUDE-BOOK' && sexp[1]?.str !== undefined) out.push(normalize(sexp[1].str));
  }
  return out;
}

/** Book names are case-sensitive paths without the .lisp extension. */
export function normalize(name) { return name.replace(/\.lisp$/, ''); }

/**
 * Load (with `load(name) -> Promise<string|null>`) every book included by
 * the texts, and by those books, into session.bookCache.
 */
export async function preloadBooks(session, texts, load) {
  const todo = texts.flatMap(includedBooks);
  while (todo.length) {
    const name = todo.pop();
    if (session.bookCache.has(name)) continue;
    const src = await load(name);
    session.bookCache.set(name, src);
    if (src !== null) todo.push(...includedBooks(src));
  }
}

/** A loader for Node: books are files under `root`/books. */
export function nodeLoader(root) {
  return async (name) => {
    const { readFile } = await import('node:fs/promises');
    const { join } = await import('node:path');
    try { return await readFile(join(root, 'books', `${name}.lisp`), 'utf8'); } catch { return null; }
  };
}
