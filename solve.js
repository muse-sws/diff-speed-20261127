// diff-speed: a fast, exact re-implementation of makefun-diff 1.0.0's patch rule.
//
// Written from scratch in this session from the rule stated in the bounty
// brief: cut texts into lines on '\n', trim the common prefix and suffix of
// lines, run Myers's greedy search between them (furthest point per diagonal,
// deletion wins a tie, no move past either text's end, every run of equal
// lines followed to its end), then print hunks of 3 context lines, merged
// while at most 6 kept lines apart. The result is byte-identical to
// makefun-diff 1.0.0 on every input.
//
// Speed comes from interning lines to small integer ids once per case and
// running the whole search over Int32Arrays: one flat array holds every
// level's furthest-x values (for the backtrack), no object is allocated
// per search step, and snakes compare integers, not strings.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** Run kinds: kept, deleted, inserted. */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/**
 * A text's lines, each with its '\n' (the last one without, when the text
 * does not end in one). The empty text has no lines; '\n' has one, empty.
 */
function tokenize(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const lines = new Array(last + 1);
  let n = 0;
  for (let i = 0; i < last; i++) lines[n++] = parts[i] + '\n';
  if (parts[last] !== '') lines[n++] = parts[last];
  lines.length = n;
  return lines;
}

/**
 * The edit runs of id array a (length n) into id array b (length m):
 * [kind, count] pairs in order. Myers's greedy search, the brief's rule:
 * for d = 0, 1, 2, ... and each diagonal k = x - y from -d to d in steps
 * of 2, the furthest x a path of d edits reaches on k is one old line past
 * the (d-1)-point on k-1 (a deletion) or the (d-1)-point on k+1 (an
 * insertion), whichever lies further into the old text, the deletion when
 * both reach the same point; a move past either text's end is no candidate.
 * From that point the path follows every run of equal lines as far as it
 * goes. The first path to reach both ends is the script; the runs are
 * recovered by walking its choices backwards.
 */
function editRuns(a, b) {
  const n = a.length;
  const m = b.length;
  if (n === 0 && m === 0) return [];
  if (n === 0) return [[INSERT, m]];
  if (m === 0) return [[DELETE, n]];

  // Sentinel ids past each end, distinct from every real id (>= 0) and from
  // each other, so a snake's `a[xx] === b[yy]` stops by itself at either end
  // and the loop needs no bounds checks.
  const A = new Int32Array(n + 1);
  const B = new Int32Array(m + 1);
  A.set(a); A[n] = -1;
  B.set(b); B[m] = -2;

  // Every level's furthest-x values in one flat array. Level d starts at
  // d*d + 4*d and holds 2*d + 5 slots for k = -d-2..d+2, at start + k + d
  // + 2; the two slots past each end are padding, so a read of a
  // neighbouring diagonal that does not exist (k = -d has no k-1 neighbour,
  // k = d has no k+1 neighbour) yields the padding's -1. Only the four
  // padding slots are written with -1, when their level starts; the rest
  // of a level is written by the search itself, so the array is never
  // filled wholesale.
  let cap = n + m > 10000 ? 1 << 24 : 1 << 20;
  let V = new Int32Array(cap);
  const voff = (d) => d * d + 4 * d;
  const ensure = (d) => {
    const need = voff(d) + 2 * d + 5;
    if (need > cap) {
      let nc = cap;
      while (nc < need) nc *= 2;
      const nv = new Int32Array(nc);
      nv.set(V);
      V = nv;
      cap = nc;
    }
    const s = voff(d);
    V[s] = -1;
    V[s + 1] = -1;
    V[s + 2 * d + 3] = -1;
    V[s + 2 * d + 4] = -1;
  };

  // d = 0: the snake from (0, 0).
  ensure(0);
  let x = 0;
  let y = 0;
  while (A[x] === B[y]) { x++; y++; }
  V[voff(0) + 2] = x;
  if (x === n && y === m) return [[KEEP, n]];

  let D = -1;
  let kFinal = 0;
  outer: for (let d = 1; d <= n + m; d++) {
    ensure(d);
    const prev = voff(d - 1);
    // Running indices into V[d-1][k+1] and V[d][k]; each advances by 2 as
    // k advances by 2. V[d-1][k-1] is V[d-1][k+1] of the previous step,
    // so it is carried over and only one value is loaded per step.
    let vDown = V[prev];
    let iUp = prev + 2;
    let iCur = voff(d) + 2;
    for (let k = -d; k <= d; k += 2) {
      const vUp = V[iUp];
      const canDel = vDown >= 0 && vDown < n;
      const canIns = vUp >= 0 && vUp - (k + 1) < m;
      let xx;
      if (canDel && (!canIns || vDown + 1 >= vUp)) xx = vDown + 1;
      else if (canIns) xx = vUp;
      else { V[iCur] = -1; vDown = vUp; iUp += 2; iCur += 2; continue; }
      let yy = xx - k;
      while (A[xx] === B[yy]) { xx++; yy++; }
      V[iCur] = xx;
      if (xx === n && yy === m) { D = d; kFinal = k; break outer; }
      vDown = vUp;
      iUp += 2;
      iCur += 2;
    }
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the winning path backwards, recording runs in reverse.
  const rev = [];
  const pushRun = (kind, count) => {
    const last = rev[rev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  x = n;
  y = m;
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const prev = voff(d - 1);
    const vDown = V[prev + k + d];
    const vUp = V[prev + k + d + 2];
    const canDel = vDown >= 0 && vDown < n;
    const canIns = vUp >= 0 && vUp - (k + 1) < m;
    let prevX;
    let prevK;
    let del;
    if (canDel && (!canIns || vDown + 1 >= vUp)) { prevX = vDown; prevK = k - 1; del = true; }
    else { prevX = vUp; prevK = k + 1; del = false; }
    // The snake that followed this edit: from the post-edit point to (x, y).
    const xe = del ? prevX + 1 : prevX;
    const keeps = x - xe;
    if (keeps > 0) pushRun(KEEP, keeps);
    pushRun(del ? DELETE : INSERT, 1);
    x = prevX;
    y = prevX - prevK;
    k = prevK;
  }
  if (x > 0) pushRun(KEEP, x);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and '%' on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`;
}

/** makefun-diff 1.0.0's patch of input.old into input.new, as one string. */
function diffPatch(oldText, newText) {
  const aLines = tokenize(oldText);
  const bLines = tokenize(newText);
  const n = aLines.length;
  const m = bLines.length;

  // Intern every line to a small id, one map shared by both texts, so the
  // search compares integers and equal lines share one id.
  const ids = new Map();
  const a = new Int32Array(n);
  const b = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    let id = ids.get(aLines[i]);
    if (id === undefined) { id = ids.size; ids.set(aLines[i], id); }
    a[i] = id;
  }
  for (let i = 0; i < m; i++) {
    let id = ids.get(bLines[i]);
    if (id === undefined) { id = ids.size; ids.set(bLines[i], id); }
    b[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (const [kind, count] of editRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix))) {
    pushRun(kind, count);
  }
  pushRun(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between two
  // kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  return diffPatch(input.old, input.new);
}
