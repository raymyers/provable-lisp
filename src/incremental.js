// Incremental checking of a document of events, as in Proof General:
// events are processed in order; editing an event undoes it and everything
// after it. Each processed event is followed by a full mm0-c check of the
// session, so "accepted" always means "accepted by the MMB verifier".

import { writeMMB } from './mmb.js';
import { runEvents, ProverError } from './prover.js';
import { ParseError } from './sexp.js';
import { checkMMB } from './check.js';
import { preloadBooks } from './books.js';

export class Checker {
  constructor(env, session, baseMM0, loadBook = null) {
    this.loadBook = loadBook;
    this.env = env;
    this.session = session;
    this.baseMM0 = baseMM0;
    this.done = []; // [{text, before: snapshot, result}]
  }

  /** The functions defined so far. */
  functions() {
    return [...this.session.fns.values()].filter((f) => !f.name.startsWith("'")).map((f) => ({
      name: f.name.toLowerCase(),
      args: (f.nqFormals ?? f.formals).map((a) => a.toLowerCase()),
      doc: f.doc ?? null,
      kind: f.kind,
      measure: f.meas ? (f.meas.rel === 'COUNT' ? `(${this.session.L.countName.toLowerCase().replace(/_/g, '-')} ${(f.nqFormals[f.k] ?? '').toLowerCase()})` : this.session.coreStr(f.meas.core).toLowerCase()) : null,
      type: f.type ?? null,
    })).concat(
      [...this.session.macros.values()].map((m) => ({ name: m.name.toLowerCase(), args: lambdaList(m.params), doc: null, kind: 'macro', measure: null, type: null })),
      [...this.session.progFns.entries()].map(([name, p]) => ({ name: name.toLowerCase(), args: p.formals.map((a) => a.toLowerCase()), doc: null, kind: 'program', measure: null, type: null })),
    );
  }

  /** The .mm0 text of the declarations added by the events so far. */
  sessionMM0() { return this.abbrev(this.env.session(this.baseMM0).mm0.slice(this.baseMM0.length).trim()); }
  abbrev(text) { return this.session.L.abbrev?.(text) ?? text; }

  /**
   * Bring the session in line with `texts` (one string per event).
   * `onStatus(i, result)` is called for every event (cached or new);
   * `isStale()` aborts the run when a newer update has arrived.
   * Processing stops at the first event that fails or is rejected; with
   * `keepGoing` (a notebook of cells), a failed event is skipped instead: it
   * adds nothing to the session, and the events after it still run.
   */
  async update(texts, onStatus, isStale = () => false, { keepGoing = false } = {}) {
    if (this.loadBook) await preloadBooks(this.session, texts, this.loadBook);
    let k = 0;
    while (k < this.done.length && k < texts.length && this.done[k].text === texts[k]) k++;
    if (k < this.done.length) {
      this.session.restore(this.done[k].before);
      this.done.length = k;
    }
    for (let i = 0; i < k; i++) {
      onStatus(i, this.done[i].result);
      if (!ok(this.done[i].result) && !keepGoing) return;
    }
    for (let i = k; i < texts.length; i++) {
      if (isStale()) return;
      onStatus(i, { state: 'running' });
      const before = this.session.snapshot();
      this.session.lastFailure = null;
      const t0 = performance.now();
      let result;
      try {
        const msgs = runEvents(this.session, texts[i]);
        result = { state: 'proved', message: msgs.join('\n'), proveMs: performance.now() - t0, warnings: this.session.lastWarnings ?? [] };
      } catch (e) {
        if (!(e instanceof ProverError || e instanceof ParseError)) console.error(e);
        this.session.restore(before);
        result = { state: 'failed', message: e.message, warnings: this.session.lastWarnings ?? [] };
        // the checkpoints of a failed proof, as data (for a view that lays them out)
        if (this.session.lastFailure && /checkpoint/i.test(e.message)) result.failure = this.session.lastFailure;
      }
      if (result.state === 'proved') {
        // what this event added to the .mm0 spec
        result.mm0 = this.abbrev(this.env.newStmts.slice(before.env.stmts).filter((s) => s.mm0).map((s) => s.mm0).join('\n\n'));
        onStatus(i, result);
        const { file, mm0 } = this.env.session(this.baseMM0);
        const mmb = writeMMB(file);
        const t1 = performance.now();
        const r = await checkMMB(mmb, mm0);
        result = { ...result, state: r.ok ? 'accepted' : 'rejected', checkMs: performance.now() - t1, size: mmb.length };
        if (!r.ok) { result.message += `\n\nmm0-c rejected the session:\n${r.output}`; if (keepGoing) this.session.restore(before); }
        this.lastSession = { mmb, mm0 };
      }
      this.done.push({ text: texts[i], before, result });
      onStatus(i, result);
      if (!ok(result) && !keepGoing) return;
    }
  }
}

const ok = (r) => r.state === 'accepted';

/** A macro lambda list (a Cons list) as display strings. */
function lambdaList(v) {
  const out = [];
  while (v && v.car !== undefined) { const p = v.car; out.push(typeof p === 'string' ? p.toLowerCase() : p.car !== undefined ? `(${String(p.car).toLowerCase()} ...)` : String(p)); v = v.cdr; }
  return out;
}

