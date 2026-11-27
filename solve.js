// solve.js — a drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new }, as one JSON string,
// by the rule in makefun-diff's header: lines split after every "\n" (a last
// line without one is a line too), common prefix then common suffix, Myers's
// greedy search with deletion-preferred ties and no edge pruning, then the
// makefun-diff patch format (3 context lines, "%" lines for lines without a
// trailing newline).
//
// The work is done by the native addon (diff.node, compiled from diff.c) when
// it loads; otherwise this file's JavaScript implementation of the same rule
// runs instead, so the entry still answers every case exactly.

import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
let native = null;
try {
  native = require('./diff.node');
} catch {
  native = null;
}

const CONTEXT = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(`${parts[i]}\n`);
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The runs of the edit script of oldTokens into newTokens: [{ kind, count }],
 * in order. kind 0 = keep, 1 = delete, 2 = insert. Myers's greedy search with
 * the deletion-preferred tie-break, storing each depth's furthest-x row and
 * backtracking from the first depth that reaches both ends.
 */
function editRuns(a, b) {
  const n = a.length;
  const m = b.length;
  // rows[d][k + d] = furthest x after the snake, +2 (0 = never reached).
  const rows = [];
  const snake = (x, k) => {
    let y = x - k;
    while (x + 1 < n && y + 1 < m && a[x + 1] === b[y + 1]) { x++; y++; }
    return x;
  };
  let x0 = snake(-1, 0);
  rows.push([x0 + 2]);
  if (x0 + 1 >= n && x0 + 1 - 0 >= m) return backtrack(rows, 0, 0, n, m);
  let D = -1;
  let kFinal = 0;
  for (let d = 1; d <= n + m; d++) {
    const prev = rows[d - 1];
    const row = new Array(2 * d + 1).fill(0);
    let done = false;
    for (let k = -d; k <= d; k += 2) {
      const ri = k - 1 + (d - 1);
      const ai = k + 1 + (d - 1);
      const rm = ri >= 0 && ri < prev.length ? prev[ri] : 0;
      const ad = ai >= 0 && ai < prev.length ? prev[ai] : 0;
      const canRm = rm !== 0 && rm - 1 < n;
      const canAd = ad !== 0 && ad - 2 - k < m;
      if (!canRm && !canAd) { row[k + d] = 0; continue; }
      const byDel = canRm ? rm - 1 : -2;
      const byIns = canAd ? ad - 2 : -2;
      let x = byDel >= byIns ? byDel : byIns;
      x = snake(x, k);
      row[k + d] = x + 2;
      if (x + 1 >= n && x - k + 1 >= m) { D = d; kFinal = k; done = true; break; }
    }
    rows.push(row);
    if (done) break;
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
  return backtrack(rows, D, kFinal, n, m);
}

/** Rebuild the runs by walking back from (D, kFinal) through the stored rows. */
function backtrack(rows, D, kFinal, n, m) {
  const rev = [];
  const push = (kind, count) => { if (count > 0) rev.push({ kind, count }); };
  let x = rows[D][kFinal + D] - 2;
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const prev = rows[d - 1];
    const ri = k - 1 + (d - 1);
    const ai = k + 1 + (d - 1);
    const rm = ri >= 0 && ri < prev.length ? prev[ri] : 0;
    const ad = ai >= 0 && ai < prev.length ? prev[ai] : 0;
    const canRm = rm !== 0 && rm - 1 < n;
    const canAd = ad !== 0 && ad - 2 - k < m;
    const byDel = canRm ? rm - 1 : -2;
    const byIns = canAd ? ad - 2 : -2;
    let xStart;
    let op;
    let prevK;
    if (byDel >= byIns) { xStart = byDel; op = 1; prevK = k - 1; }
    else { xStart = byIns; op = 2; prevK = k + 1; }
    push(0, x - xStart);
    push(op, 1);
    x = prevK === k - 1 ? rm - 2 : ad - 2;
    k = prevK;
  }
  push(0, x + 1);
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    if (runs.length > 0 && runs[runs.length - 1].kind === r.kind) runs[runs.length - 1].count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** make.fun's own patch of input.old into input.new, in JavaScript. */
function diffPatchJS(input) {
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: 0, count: prefix });
  runs.push(...editRuns(a.slice(prefix, n - suffix), b.slice(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: 0, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === 0) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.at(-1);
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === 1) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.at(-1);
    const prev = h?.at(-1);
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h.at(-1);
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  if (native !== null) return native.diffPatch(input.old, input.new);
  return diffPatchJS(input);
}
