// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// CDCL search over the cells themselves: variables are exactly the
// grid cells, and every row/column constraint is enforced by exact
// line propagation — a forward/backward DP over a block automaton
// (arc consistency) that reports every cell value forced by the
// current assignments. DP deductions enter conflict analysis through
// on-demand explanation clauses: a small set of assigned cells of
// the line that already blocks every placement avoiding the
// deduction, found by a placement hitting-set search, deletion-
// minimized, and kept in a subset cache (an explanation stays valid
// while its literals still hold and precede the explained var on
// the trail). The CDCL core is watched literals + binary implication
// lists, 1-UIP learning with recursive clause minimization, VSIDS
// branching biased toward cells in the tightest lines, Glucose-style
// restarts, target phasing from the deepest trail, and LBD-based
// clause deletion with pool compaction.
//
// Two measured ingredients matter most on the hard tiers. First,
// intersection probing at level 0 tests cells in tight lines with
// propagation only (no conflict analysis): both polarities are
// assumed in turn, a refuted value becomes a permanent level-0
// fact, and so does every lit the two polarities imply in common;
// re-probing after thousands of learnt clauses harvests newly
// refutable cells and newly common implications, and the
// implication counts feed an impact score that branching reads.
// Second, every restart diversifies phases with a deterministic
// LCG flip whose rate escalates while the deepest trail stalls:
// without it the search dives back into the same basin after each
// restart and stalls near half the grid, while with it learnt
// clauses stay shorter and lower-LBD and the search breaks
// through.
//
// Everything runs under a deterministic work budget (counted
// propagations, DP steps and conflicts — never the clock, no
// randomness), so two executions write identical bytes. Small
// instances solve first; large instances each get a probing slice,
// then the remaining budget concentrates in slices on whichever
// large instance has assigned the most cells so far, so an easy
// large instance is finished instead of starving all of them
// equally. A format-valid fallback answer is written for every
// instance before any solving, each finished instance is flushed to
// disk immediately, and a grid counts as solved only after it
// verifies against every clue.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// Block automaton for one line. States: for block b, S(b) (gap before
// the block), then c(b) states ending in U(b) (block complete); finally
// S(k). Filled: s -> s+1 except from U(b) and S(k). Empty: S(b) -> S(b),
// U(b) -> S(b+1). Accept: S(k) and U(k-1).
class Line {
  constructor(cells, clue) {
    this.cells = cells;
    this.clue = clue;
    this.n = cells.length;
    const k = clue.length;
    let total = 1;
    for (const c of clue) total += c + 1;
    this.states = total;
    this.words = Math.max(1, Math.ceil(total / 32));
    const W = this.words;
    this.sMask = new Uint32Array(W);
    this.uMask = new Uint32Array(W);
    this.fSrc = new Uint32Array(W);
    this.accept = new Uint32Array(W);
    const setBit = (a, i) => {
      a[i >> 5] |= 1 << (i & 31);
    };
    let off = 0;
    for (let b = 0; b < k; b++) {
      setBit(this.sMask, off);
      setBit(this.uMask, off + clue[b]);
      off += clue[b] + 1;
    }
    setBit(this.sMask, off);
    setBit(this.accept, off);
    if (k > 0) setBit(this.accept, off - 1);
    for (let s = 0; s < total; s++) {
      const isU = (this.uMask[s >> 5] >> (s & 31)) & 1;
      if (!isU && s !== off) setBit(this.fSrc, s);
    }
    // Per-state transitions for the explanation placement walk,
    // which steps the automaton once per position per placement:
    // transF[s] is the state after a filled cell (-1 when
    // impossible), transE[s] the state after an empty one.
    this.transF = new Int16Array(total).fill(-1);
    this.transE = new Int16Array(total).fill(-1);
    for (let s = 0; s < total; s++) {
      const isU = (this.uMask[s >> 5] >> (s & 31)) & 1;
      const isS = (this.sMask[s >> 5] >> (s & 31)) & 1;
      this.transE[s] = isS ? s : s + 1;
      if (!isU && s !== off) this.transF[s] = s + 1;
    }
    this.F = new Uint32Array((this.n + 1) * W);
    this.B = new Uint32Array((this.n + 1) * W);
    this.F[0] = 1;
    for (let w = 0; w < W; w++) this.B[this.n * W + w] = this.accept[w];
    // Cell values and the changed-position window since the last
    // solve, maintained by enqueue/cancelUntil so solveLine needs
    // no O(n) refill or diff scan per call.
    this.vals = new Int8Array(this.n);
    this.chLo = 0;
    this.chHi = this.n - 1;
    this.cachedNf = -2;
  }
}

class Solver {
  constructor(puzzle) {
    this.puzzle = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.N = this.W * this.H;
    this.work = 0;
    this.workCap = Infinity;
    this.budgetHit = false;
    this.done = false;
    this.solved = false;
    this.conflicts = 0;
    this.decisions = 0;
    this.varInc = 1;
    this.clauseInc = 1;
    this.learntCount = 0;
    this.conflictsAtRestart = 0;
    this.restartCount = 0;
    this.lastReduce = 0;
    this.lbdQueue = new Int32Array(50);
    this.lbdQHead = 0;
    this.lbdQSum = 0;
    this.lbdQCount = 0;
    this.lbdTotal = 0;

    // Lines for DP propagation.
    this.lines = [];
    for (let y = 0; y < this.H; y++) {
      const cells = new Int32Array(this.W);
      for (let x = 0; x < this.W; x++) cells[x] = y * this.W + x;
      this.lines.push(new Line(cells, puzzle.rows[y]));
    }
    for (let x = 0; x < this.W; x++) {
      const cells = new Int32Array(this.H);
      for (let y = 0; y < this.H; y++) cells[y] = y * this.W + x;
      this.lines.push(new Line(cells, puzzle.cols[x]));
    }

    // Cell-only encoding: variables are exactly the cells. Line
    // constraints are enforced by DP propagation with explanation
    // reasons, so no structural vars or encoding clauses exist;
    // every clause in the pool is learnt. (An order-encoding SAT
    // encoding measured far more expensive per conflict: its
    // channeling clauses dominate unit propagation while adding no
    // guidance the DP does not already provide.)
    this.numVars = this.N;
    const V = this.numVars;
    this.assign = new Int8Array(V + 1);
    this.level = new Int32Array(V + 1);
    this.trailPos = new Int32Array(V + 1).fill(-1);
    this.phase = new Int8Array(V + 1).fill(-1);
    this.activity = new Float64Array(V + 1);
    this.seen = new Uint8Array(V + 1);
    // reasonKind: 0 decision (or level-0 probing fact), 1 clause,
    // 2 dp. reasonRef: clause id or line id. reasonPos: forced
    // position in line (dp only).
    this.reasonKind = new Uint8Array(V + 1);
    this.reasonRef = new Int32Array(V + 1).fill(-1);
    this.reasonPos = new Int32Array(V + 1).fill(-1);
    this.trail = new Int32Array(V);
    this.trailLen = 0;
    this.trailLim = [];
    this.qhead = 0;
    this.assignedCells = 0;
    this.maxCells = 0;
    this.pool = new Int32Array(1 << 20);
    this.poolLen = 0;
    this.cOff = [];
    this.cLen = [];
    this.cAct = [];
    this.cDel = [];
    this.cLbd = [];
    this.watchers = [];
    this.binImp = [];
    for (let i = 0; i < 2 * (V + 1); i++) {
      this.watchers.push([]);
      this.binImp.push([]);
    }
    this.lbdStamp = new Int32Array(V + 1);
    this.lbdGen = 0;
    this.targetPhase = new Int8Array(V + 1);
    this.bestTrail = 0;
    this.heap = [];
    this.heapPos = new Int32Array(V + 1).fill(-1);
    // DP scratch.
    const maxN = Math.max(this.W, this.H);
    let maxWords = 1;
    for (const l of this.lines) maxWords = Math.max(maxWords, l.words);
    this.vals = new Int8Array(maxN);
    this.forcedBuf = new Int32Array(maxN * 2);
    this.bwdS = new Uint32Array((maxN + 1) * maxWords);
    this.placement = new Int8Array(maxN);
    this.ePos = new Int32Array(maxN);
    this.eVals = new Int8Array(maxN);
    this.eStamp = new Int32Array(maxN);
    this.eAssign = new Int8Array(maxN);
    this.eGen = 0;
    this.explStore = new Map();
    this.explCount = 0;
    this.reasonMemo = null;
    this.dirty = [];
    this.inDirty = new Uint8Array(this.lines.length);
    for (let i = 0; i < this.lines.length; i++) this.markDirty(i);
    this.lineUnknowns = new Int32Array(this.lines.length);
    this.lines.forEach((line, li) => {
      this.lineUnknowns[li] = line.n;
    });
    this.probedInit = false;
    this.lastProbeConf = 0;
    // Intersection-probing state: impact[v] is the product of the
    // implication counts of v's two polarities at its last probe
    // (branching reads it), probeStamp marks one polarity's
    // implied lits by generation for the intersection.
    this.impact = new Float64Array(V + 1);
    this.probeStamp = new Int32Array(2 * (V + 1));
    this.probeGen = 0;
    // Restarts since the deepest trail last improved; the phase
    // flip rate escalates while the search is stalled.
    this.restartsSinceBest = 0;
    this.bestTrailAtRestart = 0;
    // Intersection probing fixes common implications at level 0.
    // (Under a tight restart policy this bent healthy searches
    // into worse basins; under the loose long-dive policy below
    // it deepens them instead — the two settings pair.)
    this.fixCommons = true;

    this.seedPhases();
    for (let v = 1; v <= V; v++) this.heapInsert(v);
  }

  // One-off completion counts per line (automaton DP) to seed phases
  // and initial activities: a cell's phase leans to the value taken
  // by more completions of its row and column, and cells in tight
  // lines (few completions) start with higher activity.
  seedPhases() {
    const fillScore = new Float64Array(this.N);
    const emptyScore = new Float64Array(this.N);
    const lineScore = new Float64Array(this.lines.length);
    this.lines.forEach((line, li) => {
      const { cells, clue } = line;
      const n = line.n;
      const k = clue.length;
      let S = 1;
      for (const c of clue) S += c + 1;
      const transF = new Int16Array(S).fill(-1);
      const transE = new Int16Array(S).fill(-1);
      let off = 0;
      const isU = new Uint8Array(S);
      const isS = new Uint8Array(S);
      for (let b = 0; b < k; b++) {
        isS[off] = 1;
        isU[off + clue[b]] = 1;
        off += clue[b] + 1;
      }
      isS[off] = 1;
      for (let s = 0; s < S; s++) {
        if (isS[s]) transE[s] = s;
        if (isU[s]) transE[s] = s + 1;
        if (!isU[s] && s !== off) transF[s] = s + 1;
      }
      const accept = new Uint8Array(S);
      accept[off] = 1;
      if (k > 0) accept[off - 1] = 1;
      const CAP = 1e12;
      const fC = new Float64Array((n + 1) * S);
      const bC = new Float64Array((n + 1) * S);
      fC[0] = 1;
      for (let p = 0; p < n; p++) {
        for (let s = 0; s < S; s++) {
          const c = fC[p * S + s];
          if (!c) continue;
          if (transE[s] >= 0) fC[(p + 1) * S + transE[s]] = Math.min(CAP, fC[(p + 1) * S + transE[s]] + c);
          if (transF[s] >= 0) fC[(p + 1) * S + transF[s]] = Math.min(CAP, fC[(p + 1) * S + transF[s]] + c);
        }
      }
      for (let s = 0; s < S; s++) bC[n * S + s] = accept[s];
      for (let p = n - 1; p >= 0; p--) {
        for (let s = 0; s < S; s++) {
          let c = 0;
          if (transE[s] >= 0) c += bC[(p + 1) * S + transE[s]];
          if (transF[s] >= 0) c += bC[(p + 1) * S + transF[s]];
          bC[p * S + s] = Math.min(CAP, c);
        }
      }
      lineScore[li] = 100 / (1 + Math.log10(bC[0] + 1));
      for (let p = 0; p < n; p++) {
        let f = 0;
        let e = 0;
        for (let s = 0; s < S; s++) {
          const c = fC[p * S + s];
          if (!c) continue;
          if (transF[s] >= 0) f += c * bC[(p + 1) * S + transF[s]];
          if (transE[s] >= 0) e += c * bC[(p + 1) * S + transE[s]];
        }
        fillScore[cells[p]] += f;
        emptyScore[cells[p]] += e;
      }
    });
    for (let cell = 0; cell < this.N; cell++) {
      this.phase[cell + 1] = fillScore[cell] >= emptyScore[cell] ? 1 : -1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      this.activity[cell + 1] = Math.max(lineScore[y], lineScore[this.H + x]);
    }
  }

  litVal(lit) {
    const a = this.assign[lit >> 1];
    if (a === 0) return 0;
    return ((lit & 1) === 0) === (a === 1) ? 1 : -1;
  }

  markDirty(lid) {
    if (!this.inDirty[lid]) {
      this.inDirty[lid] = 1;
      this.dirty.push(lid);
    }
  }

  // Take the dirty line with fewest unknowns next: the most
  // constrained line yields its forced cells (or the conflict)
  // soonest, so propagation rounds waste fewer line solves.
  pickDirty() {
    const d = this.dirty;
    let bi = 0;
    let bu = this.lineUnknowns[d[0]];
    for (let i = 1; i < d.length; i++) {
      const u = this.lineUnknowns[d[i]];
      if (u < bu) {
        bu = u;
        bi = i;
      }
    }
    const lid = d[bi];
    d[bi] = d[d.length - 1];
    d.pop();
    this.inDirty[lid] = 0;
    return lid;
  }

  enqueue(lit, kind, ref, pos) {
    const v = lit >> 1;
    const val = (lit & 1) === 0 ? 1 : -1;
    const cur = this.assign[v];
    if (cur !== 0) return cur === val;
    this.assign[v] = val;
    this.level[v] = this.trailLim.length;
    this.trailPos[v] = this.trailLen;
    this.trail[this.trailLen++] = lit;
    this.reasonKind[v] = kind;
    this.reasonRef[v] = ref;
    this.reasonPos[v] = pos;
    this.assignedCells++;
    const cell = v - 1;
    const y = (cell / this.W) | 0;
    const x = cell % this.W;
    this.lineUnknowns[y]--;
    this.lineUnknowns[this.H + x]--;
    const lv = val === 1 ? FILLED : EMPTY;
    const rowLine = this.lines[y];
    rowLine.vals[x] = lv;
    if (x < rowLine.chLo) rowLine.chLo = x;
    if (x > rowLine.chHi) rowLine.chHi = x;
    const colLine = this.lines[this.H + x];
    colLine.vals[y] = lv;
    if (y < colLine.chLo) colLine.chLo = y;
    if (y > colLine.chHi) colLine.chHi = y;
    this.markDirty(y);
    this.markDirty(this.H + x);
    return true;
  }

  addClause(lits) {
    const len = lits.length;
    if (this.poolLen + len > this.pool.length) {
      const np = new Int32Array(Math.max(this.pool.length * 2, this.poolLen + len));
      np.set(this.pool);
      this.pool = np;
    }
    const id = this.cOff.length;
    this.cOff.push(this.poolLen);
    this.cLen.push(len);
    this.cAct.push(0);
    this.cDel.push(0);
    this.cLbd.push(0);
    for (let i = 0; i < len; i++) this.pool[this.poolLen++] = lits[i];
    if (len === 1) {
      this.enqueue(lits[0], 1, id, -1);
    } else if (len === 2) {
      this.binImp[lits[0] ^ 1].push(lits[1], id);
      this.binImp[lits[1] ^ 1].push(lits[0], id);
    } else {
      this.watchers[lits[0] ^ 1].push(id, lits[1]);
      this.watchers[lits[1] ^ 1].push(id, lits[0]);
    }
    return id;
  }

  clauseLits(id) {
    const off = this.cOff[id];
    const len = this.cLen[id];
    const out = new Array(len);
    for (let i = 0; i < len; i++) out[i] = this.pool[off + i];
    return out;
  }

  // Watched-literal + binary-implication unit propagation.
  unitPropagate() {
    const assign = this.assign;
    const pool = this.pool;
    const cOff = this.cOff;
    const cLen = this.cLen;
    const cDel = this.cDel;
    const watchers = this.watchers;
    const binImp = this.binImp;
    while (this.qhead < this.trailLen) {
      const p = this.trail[this.qhead++];
      this.work++;
      const imp = binImp[p];
      for (let i = 0; i < imp.length; i += 2) {
        if ((i & 7) === 0) this.work++;
        const q = imp[i];
        const av = assign[q >> 1];
        if (av === 0) {
          if (!this.enqueue(q, 1, imp[i + 1], -1)) return imp[i + 1];
        } else if (((q & 1) === 0) !== (av === 1)) return imp[i + 1];
      }
      const ws = watchers[p];
      let i = 0;
      let j = 0;
      while (i < ws.length) {
        if ((i & 7) === 0) this.work++;
        const cid = ws[i];
        const blocker = ws[i + 1];
        if (cDel[cid]) {
          i += 2;
          continue;
        }
        const bv = assign[blocker >> 1];
        if (bv !== 0 && ((blocker & 1) === 0) === (bv === 1)) {
          ws[j] = cid;
          ws[j + 1] = blocker;
          j += 2;
          i += 2;
          continue;
        }
        const off = cOff[cid];
        const len = cLen[cid];
        if (pool[off] === (p ^ 1)) {
          pool[off] = pool[off + 1];
          pool[off + 1] = p ^ 1;
        }
        const first = pool[off];
        const fv = assign[first >> 1];
        if (fv !== 0 && ((first & 1) === 0) === (fv === 1)) {
          ws[j] = cid;
          ws[j + 1] = first;
          j += 2;
          i += 2;
          continue;
        }
        let found = false;
        for (let k = 2; k < len; k++) {
          const lit = pool[off + k];
          const av = assign[lit >> 1];
          if (av === 0 || ((lit & 1) === 0) === (av === 1)) {
            pool[off + 1] = lit;
            pool[off + k] = p ^ 1;
            watchers[lit ^ 1].push(cid, first);
            found = true;
            break;
          }
        }
        if (found) {
          i += 2;
          continue;
        }
        ws[j] = cid;
        ws[j + 1] = first;
        j += 2;
        i += 2;
        if (fv !== 0) {
          while (i < ws.length) {
            ws[j] = ws[i];
            ws[j + 1] = ws[i + 1];
            j += 2;
            i += 2;
          }
          ws.length = j;
          return cid;
        }
        if (!this.enqueue(first, 1, cid, -1)) {
          while (i < ws.length) {
            ws[j] = ws[i];
            ws[j + 1] = ws[i + 1];
            j += 2;
            i += 2;
          }
          ws.length = j;
          return cid;
        }
      }
      ws.length = j;
    }
    return -1;
  }

  // Solve one line against current cell assignments. Returns -1 on
  // contradiction, else forced count in forcedBuf as (cell, value).
  // F/B tables update incrementally from the first/last changed
  // position of the window enqueue/cancelUntil maintain; an
  // unchanged line returns its cached verdict.
  solveLine(lid) {
    const line = this.lines[lid];
    const { n, words, sMask, uMask, fSrc } = line;
    const vals = line.vals;
    const lo = line.chLo;
    const hi = line.chHi;
    if (hi < 0) {
      // Assignments unchanged since the last solve: forced cells are
      // already enqueued, so only a cached contradiction matters.
      this.work += 1;
      return line.cachedNf < 0 ? -1 : 0;
    }
    line.chLo = n;
    line.chHi = -1;
    const F = line.F;
    const B = line.B;
    if (lo === 0) {
      F[0] = 1;
      for (let w = 1; w < words; w++) F[w] = 0;
    }
    // Recompute F upward from the first changed position, stopping
    // once a row past the window reproduces its stored value:
    // every later row then recomputes identically, so the table
    // stays exact while most solves touch only a few rows. The
    // two-word case (the common one on the large tiers) is
    // unrolled to scalars.
    let rowsDone = 0;
    let fLast = lo;
    if (words === 2) {
      const s0 = sMask[0], s1 = sMask[1], u0 = uMask[0], u1 = uMask[1];
      const fs0 = fSrc[0], fs1 = fSrc[1];
      for (let p = lo; p < n; p++) {
        const v = vals[p];
        const base = p * 2;
        const nb = base + 2;
        const c0 = F[base], c1 = F[base + 1];
        let nv0 = 0, nv1 = 0;
        if (v !== FILLED) {
          const uu0 = c0 & u0, uu1 = c1 & u1;
          nv0 |= (c0 & s0) | (uu0 << 1);
          nv1 |= (c1 & s1) | ((uu1 << 1) | (uu0 >>> 31));
        }
        if (v !== EMPTY) {
          const cf0 = c0 & fs0, cf1 = c1 & fs1;
          nv0 |= cf0 << 1;
          nv1 |= (cf1 << 1) | (cf0 >>> 31);
        }
        const changed = nv0 !== F[nb] || nv1 !== F[nb + 1];
        F[nb] = nv0;
        F[nb + 1] = nv1;
        rowsDone++;
        fLast = p + 1;
        if (p >= hi && !changed) break;
      }
    } else {
      for (let p = lo; p < n; p++) {
        const v = vals[p];
        const base = p * words;
        const nb = (p + 1) * words;
        let changed = false;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w];
          let nv = 0;
          if (v !== FILLED) {
            const u = cur & uMask[w];
            nv |=
              (cur & sMask[w]) |
              ((u << 1) |
                (w > 0 ? (F[base + w - 1] & uMask[w - 1]) >>> 31 : 0));
          }
          if (v !== EMPTY) {
            const cf = cur & fSrc[w];
            nv |=
              (cf << 1) |
              (w > 0 ? (F[base + w - 1] & fSrc[w - 1]) >>> 31 : 0);
          }
          if (nv !== F[nb + w]) changed = true;
          F[nb + w] = nv;
        }
        rowsDone++;
        fLast = p + 1;
        if (p >= hi && !changed) break;
      }
    }
    let bLast = hi + 1;
    if (words === 2) {
      const s0 = sMask[0], s1 = sMask[1], u0 = uMask[0], u1 = uMask[1];
      const fs0 = fSrc[0], fs1 = fSrc[1];
      for (let p = hi; p >= 0; p--) {
        const v = vals[p];
        const base = p * 2;
        const nb = base + 2;
        const x0 = B[nb], x1 = B[nb + 1];
        const sh0 = (x0 >>> 1) | ((x1 & 1) << 31);
        const sh1 = x1 >>> 1;
        let nv0 = 0, nv1 = 0;
        if (v !== FILLED) {
          nv0 |= (x0 & s0) | (sh0 & u0);
          nv1 |= (x1 & s1) | (sh1 & u1);
        }
        if (v !== EMPTY) {
          nv0 |= sh0 & fs0;
          nv1 |= sh1 & fs1;
        }
        const changed = nv0 !== B[base] || nv1 !== B[base + 1];
        B[base] = nv0;
        B[base + 1] = nv1;
        rowsDone++;
        bLast = p;
        if (p <= lo && !changed) break;
      }
    } else {
      for (let p = hi; p >= 0; p--) {
        const v = vals[p];
        const base = p * words;
        const nb = (p + 1) * words;
        let changed = false;
        for (let w = words - 1; w >= 0; w--) {
          const x = B[nb + w];
          const shifted =
            (x >>> 1) | (w + 1 < words ? (B[nb + w + 1] & 1) << 31 : 0);
          let nv = 0;
          if (v !== FILLED) nv |= (x & sMask[w]) | (shifted & uMask[w]);
          if (v !== EMPTY) nv |= shifted & fSrc[w];
          if (nv !== B[base + w]) changed = true;
          B[base + w] = nv;
        }
        rowsDone++;
        bLast = p;
        if (p <= lo && !changed) break;
      }
    }
    this.work += rowsDone * words + 4;
    if ((B[0] & 1) === 0) {
      line.cachedNf = -1;
      return -1;
    }
    // Forced values can only change where an F or B row changed:
    // scan just that span (a persistent contradiction elsewhere
    // would already have zeroed B[0]).
    const scanLo = Math.max(0, Math.min(lo, bLast - 1));
    const scanHi = Math.min(n - 1, Math.max(hi, fLast));
    this.work += (scanHi - scanLo + 1) * words;
    line.cachedNf = this.readForced(line, scanLo, scanHi);
    return line.cachedNf;
  }

  readForced(line, scanLo, scanHi) {
    const { words, sMask, uMask, fSrc } = line;
    const F = line.F;
    const B = line.B;
    const buf = this.forcedBuf;
    let nf = 0;
    if (words === 2) {
      const s0 = sMask[0], s1 = sMask[1], u0 = uMask[0], u1 = uMask[1];
      const fs0 = fSrc[0], fs1 = fSrc[1];
      for (let p = scanLo; p <= scanHi; p++) {
        const cell = line.cells[p];
        if (this.assign[cell + 1] !== 0) continue;
        const base = p * 2;
        const nb = base + 2;
        const f0 = F[base], f1 = F[base + 1];
        const b0 = B[nb], b1 = B[nb + 1];
        const cf0 = f0 & fs0, cf1 = f1 & fs1;
        const canF =
          (((cf0 << 1) & b0) | (((cf1 << 1) | (cf0 >>> 31)) & b1)) !== 0;
        const uu0 = f0 & u0, uu1 = f1 & u1;
        const canE =
          ((((f0 & s0) | (uu0 << 1)) & b0) |
            (((f1 & s1) | ((uu1 << 1) | (uu0 >>> 31))) & b1)) !== 0;
        if (!canF && !canE) return -1;
        if (canF && !canE) {
          buf[nf++] = cell;
          buf[nf++] = FILLED;
        } else if (canE && !canF) {
          buf[nf++] = cell;
          buf[nf++] = EMPTY;
        }
      }
      return nf / 2;
    }
    for (let p = scanLo; p <= scanHi; p++) {
      const cell = line.cells[p];
      if (this.assign[cell + 1] !== 0) continue;
      const base = p * words;
      const nb = (p + 1) * words;
      let canF = false;
      let canE = false;
      {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w] & fSrc[w];
          if ((((cur << 1) | carry) & B[nb + w]) !== 0) {
            canF = true;
            break;
          }
          carry = cur >>> 31;
        }
      }
      {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w];
          const u = cur & uMask[w];
          if ((((cur & sMask[w]) | ((u << 1) | carry)) & B[nb + w]) !== 0) {
            canE = true;
            break;
          }
          carry = u >>> 31;
        }
      }
      if (!canF && !canE) return -1;
      if (canF && !canE) {
        buf[nf++] = cell;
        buf[nf++] = FILLED;
      } else if (canE && !canF) {
        buf[nf++] = cell;
        buf[nf++] = EMPTY;
      }
    }
    return nf / 2;
  }

  // Recompute backward reachability rows fromP..0 against the
  // explanation scratch values. Returns the rows computed, so the
  // work charge tracks the real DP cost instead of a flat n. With
  // earlyStop, the sweep breaks once a row reproduces its stored
  // value: every earlier row then recomputes identically. That
  // makes explanation minimization trials (one value toggled)
  // cost a few rows instead of the whole line.
  bwdUpdate(line, fromP, earlyStop) {
    const { words, sMask, uMask, fSrc } = line;
    const vals = this.vals;
    const B = this.bwdS;
    let rows = 0;
    if (words === 2) {
      const s0 = sMask[0], s1 = sMask[1], u0 = uMask[0], u1 = uMask[1];
      const fs0 = fSrc[0], fs1 = fSrc[1];
      for (let p = fromP; p >= 0; p--) {
        const v = vals[p];
        const base = p * 2;
        const nb = base + 2;
        const x0 = B[nb], x1 = B[nb + 1];
        const sh0 = (x0 >>> 1) | ((x1 & 1) << 31);
        const sh1 = x1 >>> 1;
        let nv0 = 0, nv1 = 0;
        if (v !== FILLED) {
          nv0 |= (x0 & s0) | (sh0 & u0);
          nv1 |= (x1 & s1) | (sh1 & u1);
        }
        if (v !== EMPTY) {
          nv0 |= sh0 & fs0;
          nv1 |= sh1 & fs1;
        }
        const changed = nv0 !== B[base] || nv1 !== B[base + 1];
        B[base] = nv0;
        B[base + 1] = nv1;
        rows++;
        if (earlyStop && !changed) break;
      }
      return rows;
    }
    for (let p = fromP; p >= 0; p--) {
      const v = vals[p];
      const base = p * words;
      const nb = (p + 1) * words;
      let changed = false;
      for (let w = words - 1; w >= 0; w--) {
        const x = B[nb + w];
        const shifted =
          (x >>> 1) | (w + 1 < words ? (B[nb + w + 1] & 1) << 31 : 0);
        let nv = 0;
        if (v !== FILLED) nv |= (x & sMask[w]) | (shifted & uMask[w]);
        if (v !== EMPTY) nv |= shifted & fSrc[w];
        if (nv !== B[base + w]) changed = true;
        B[base + w] = nv;
      }
      rows++;
      if (earlyStop && !changed) break;
    }
    return rows;
  }

  // Explanation clause for a DP deduction (forcedPos >= 0) or a line
  // contradiction (forcedPos < 0): a small set of assigned cells of
  // the line that already blocks every placement avoiding the
  // deduction, found by repeatedly exhibiting such a placement and
  // adding one assigned cell it disagrees with, then deletion-
  // minimized. The subset cache reuses a stored explanation while
  // its literals still hold and were assigned before the trail bound
  // (a reason must never cite a literal assigned after the var it
  // explains); only a miss pays for the hitting-set search.
  explain(lid, forcedPos, forcedVal, assignedPos, before) {
    this.work += 20;
    const line = this.lines[lid];
    const { n, words, accept } = line;
    const key = (lid << 10) | ((forcedPos + 1) << 2) | forcedVal;
    const stored = this.explStore.get(key);
    if (stored) {
      for (let s = stored.length - 1; s >= 0; s--) {
        const expl = stored[s];
        let ok = true;
        for (let i = 0; i < expl.pairs.length; i++) {
          const code = expl.pairs[i];
          const want = (code & 1) === 1 ? 1 : -1;
          const cell = line.cells[code >> 1];
          if (this.trailPos[cell + 1] >= before || this.assign[cell + 1] !== want) {
            ok = false;
            break;
          }
        }
        if (ok) {
          this.work += expl.pairs.length;
          return expl.lits;
        }
      }
    }
    const vals = this.vals;
    const B = this.bwdS;
    vals.fill(UNKNOWN, 0, n);
    if (forcedPos >= 0) vals[forcedPos] = forcedVal === FILLED ? EMPTY : FILLED;
    for (let w = 0; w < words; w++) B[n * words + w] = accept[w];
    this.work += this.bwdUpdate(line, n - 1, false) * words;
    // Stamp the assigned candidate positions and their values so
    // the blocker search below is a stamp test plus a value read.
    const genA = ++this.eGen;
    for (const p of assignedPos) {
      this.eStamp[p] = genA;
      this.eAssign[p] = this.assign[line.cells[p] + 1] === 1 ? FILLED : EMPTY;
    }
    let eCount = 0;
    const placement = this.placement;
    let valid = false;
    for (;;) {
      if ((B[0] & 1) === 0) {
        valid = true;
        break;
      }
      this.work += n;
      let s = 0;
      const transF = line.transF;
      const transE = line.transE;
      for (let p = 0; p < n; p++) {
        const v = vals[p];
        const nb = (p + 1) * words;
        const tf = transF[s];
        if (v !== EMPTY && tf >= 0 && ((B[nb + (tf >> 5)] >> (tf & 31)) & 1)) {
          placement[p] = FILLED;
          s = tf;
        } else {
          placement[p] = EMPTY;
          s = transE[s];
        }
      }
      // Pick a blocker: an assigned cell the placement disagrees
      // with. For a deduction, prefer the blocker nearest the
      // forced cell — local explanations stay shorter, and
      // shorter reasons make stronger learnt clauses (measured:
      // first-by-position blockers plateau the hard tier, nearest
      // ones break through). A chosen blocker is marked by its
      // scratch value being set.
      let blocker = -1;
      if (forcedPos >= 0) {
        for (let d = 0; d < n && blocker < 0; d++) {
          for (let t = 0; t < 2; t++) {
            if (d === 0 && t === 1) continue;
            const p = t === 0 ? forcedPos - d : forcedPos + d;
            if (p < 0 || p >= n) continue;
            if (this.eStamp[p] !== genA) continue;
            if (vals[p] !== UNKNOWN) continue;
            if (placement[p] !== this.eAssign[p]) {
              blocker = p;
              break;
            }
          }
        }
      } else {
        for (const p of assignedPos) {
          if (vals[p] !== UNKNOWN) continue;
          if (placement[p] !== this.eAssign[p]) {
            blocker = p;
            break;
          }
        }
      }
      if (blocker < 0) {
        eCount = 0;
        for (const p of assignedPos) {
          this.ePos[eCount] = p;
          this.eVals[eCount] = this.eAssign[p];
          eCount++;
        }
        break;
      }
      const bv = this.eAssign[blocker];
      this.ePos[eCount] = blocker;
      this.eVals[eCount] = bv;
      eCount++;
      vals[blocker] = bv;
      this.work += this.bwdUpdate(line, blocker, true) * words;
    }
    // Minimize the hitting set: drop every member whose removal
    // still blocks all placements avoiding the deduction. Shorter
    // reasons make shorter, stronger learnt clauses.
    if (valid && eCount > 1) {
      for (let i = eCount - 1; i >= 0; i--) {
        const p = this.ePos[i];
        vals[p] = UNKNOWN;
        this.work += this.bwdUpdate(line, p, true) * words;
        if ((B[0] & 1) === 0) {
          // Still blocked without it: remove from the set.
          for (let j = i; j < eCount - 1; j++) {
            this.ePos[j] = this.ePos[j + 1];
            this.eVals[j] = this.eVals[j + 1];
          }
          eCount--;
        } else {
          vals[p] = this.eVals[i];
          this.work += this.bwdUpdate(line, p, true) * words;
        }
      }
    }
    const lits = [];
    if (forcedPos >= 0) {
      const cell = line.cells[forcedPos];
      lits.push(((cell + 1) << 1) | (forcedVal === FILLED ? 0 : 1));
    }
    for (let i = 0; i < eCount; i++) {
      const cell = line.cells[this.ePos[i]];
      lits.push(((cell + 1) << 1) | (this.eVals[i] === FILLED ? 1 : 0));
    }
    if (valid) {
      const pairs = new Int32Array(eCount);
      for (let i = 0; i < eCount; i++)
        pairs[i] = (this.ePos[i] << 1) | (this.eVals[i] === FILLED ? 1 : 0);
      let list = this.explStore.get(key);
      if (!list) {
        list = [];
        this.explStore.set(key, list);
      }
      list.push({ pairs, lits });
      if (list.length > 4) list.shift();
      // Hard entry cap keeps memory bounded and deterministic. The
      // cap is generous: a cache hit skips the whole hitting-set
      // search, and explanations stay valid across clause-database
      // reductions, so clearing rarely beats keeping them.
      if (++this.explCount > 80000) {
        this.explStore.clear();
        this.explCount = 0;
      }
    }
    return lits;
  }

  assignedPosBefore(lid, before) {
    const line = this.lines[lid];
    const out = [];
    for (let p = 0; p < line.n; p++) {
      const tp = this.trailPos[line.cells[p] + 1];
      if (tp >= 0 && tp < before) out.push(p);
    }
    return out;
  }

  reasonLits(v) {
    if (this.reasonMemo) {
      const hit = this.reasonMemo.get(v);
      if (hit) return hit;
    }
    let lits;
    if (this.reasonKind[v] === 1) lits = this.clauseLits(this.reasonRef[v]);
    else {
      const lid = this.reasonRef[v];
      const pos = this.reasonPos[v];
      const forcedVal = this.assign[v] === 1 ? FILLED : EMPTY;
      lits = this.explain(lid, pos, forcedVal, this.assignedPosBefore(lid, this.trailPos[v]), this.trailPos[v]);
    }
    if (this.reasonMemo) this.reasonMemo.set(v, lits);
    return lits;
  }

  // Iterate the lits of v's reason (clause reasons read the pool
  // directly; DP reasons go through explain). Calls fn(lit) for each
  // lit other than v's own trail lit; fn may return false to stop.
  forReasonLits(v, fn) {
    const own = this.trail[this.trailPos[v]];
    if (this.reasonKind[v] === 1) {
      const off = this.cOff[this.reasonRef[v]];
      const len = this.cLen[this.reasonRef[v]];
      for (let j = 0; j < len; j++) {
        const q = this.pool[off + j];
        if (q !== own && fn(q) === false) return;
      }
    } else {
      const lits = this.reasonLits(v);
      for (let j = 0; j < lits.length; j++) {
        const q = lits[j];
        if (q !== own && fn(q) === false) return;
      }
    }
  }

  posInLine(lid, cell) {
    if (lid < this.H) return cell % this.W;
    return (cell / this.W) | 0;
  }

  // Full propagation: clause UP + DP lines to fixpoint.
  // Returns conflict lits, or null. Sets this.budgetHit on overflow.
  propagate() {
    this.budgetHit = false;
    for (;;) {
      const cid = this.unitPropagate();
      if (cid >= 0) return this.clauseLits(cid);
      let dpConflict = null;
      while (this.dirty.length > 0) {
        const lid = this.pickDirty();
        const nf = this.solveLine(lid);
        if (nf < 0) {
          dpConflict = this.explain(lid, -1, 0, this.assignedPosBefore(lid, Infinity), Infinity);
          break;
        }
        let bad = false;
        for (let i = 0; i < nf; i++) {
          const cell = this.forcedBuf[i * 2];
          const val = this.forcedBuf[i * 2 + 1];
          const lit = ((cell + 1) << 1) | (val === FILLED ? 0 : 1);
          if (!this.enqueue(lit, 2, lid, this.posInLine(lid, cell))) {
            const pos = this.posInLine(lid, cell);
            const all = this.assignedPosBefore(lid, Infinity).filter((p) => p !== pos);
            dpConflict = this.explain(lid, pos, val, all, Infinity);
            bad = true;
            break;
          }
        }
        if (bad) break;
        if (this.work > this.workCap) {
          this.budgetHit = true;
          return null;
        }
      }
      if (dpConflict) return dpConflict;
      if (this.qhead >= this.trailLen && this.dirty.length === 0) return null;
    }
  }

  bumpVar(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.numVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    this.heapUpdate(v);
  }

  bumpClause(cid) {
    this.cAct[cid] += this.clauseInc;
    if (this.cAct[cid] > 1e20) {
      for (let i = 0; i < this.cAct.length; i++) this.cAct[i] *= 1e-20;
      this.clauseInc *= 1e-20;
    }
  }

  // 1-UIP conflict analysis with learnt-clause minimization.
  // Reasons are read against a fixed trail for the whole analysis
  // (minimization re-reads them repeatedly), so memoize per call.
  analyze(conflLits) {
    this.reasonMemo = new Map();
    const learnt = [0];
    let idx = this.trailLen - 1;
    let pathC = 0;
    let p = -1;
    const dl = this.trailLim.length;
    const visit = (q) => {
      const v = q >> 1;
      if (!this.seen[v] && this.level[v] > 0) {
        this.bumpVar(v);
        this.seen[v] = 1;
        if (this.level[v] >= dl) pathC++;
        else learnt.push(q);
      }
    };
    for (const q of conflLits) visit(q);
    for (;;) {
      while (idx >= 0 && !this.seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      this.seen[p >> 1] = 0;
      pathC--;
      if (pathC === 0) break;
      const v = p >> 1;
      if (this.reasonKind[v] === 1) this.bumpClause(this.reasonRef[v]);
      this.forReasonLits(v, visit);
    }
    learnt[0] = p ^ 1;
    const marked = learnt.slice(1);
    if (learnt.length > 2) {
      const keep = [learnt[0]];
      for (let i = 1; i < learnt.length; i++) {
        if (!this.litRedundant(learnt[i])) keep.push(learnt[i]);
      }
      learnt.length = 0;
      for (const l of keep) learnt.push(l);
    }
    for (const l of marked) this.seen[l >> 1] = 0;
    this.seen[learnt[0] >> 1] = 0;
    let btLevel = 0;
    let maxIdx = 1;
    for (let i = 1; i < learnt.length; i++) {
      const lv = this.level[learnt[i] >> 1];
      if (lv > btLevel) {
        btLevel = lv;
        maxIdx = i;
      }
    }
    if (learnt.length > 1) {
      const t = learnt[1];
      learnt[1] = learnt[maxIdx];
      learnt[maxIdx] = t;
    }
    let lbd = 0;
    const gen = ++this.lbdGen;
    for (const l of learnt) {
      const lv = this.level[l >> 1];
      if (lv > 0 && this.lbdStamp[lv] !== gen) {
        this.lbdStamp[lv] = gen;
        lbd++;
      }
    }
    this.reasonMemo = null;
    return { learnt, btLevel, lbd };
  }

  litRedundant(lit) {
    const stack = [lit];
    const touched = [];
    let ok = true;
    while (stack.length > 0 && ok) {
      const q = stack.pop();
      const v = q >> 1;
      if (this.reasonKind[v] === 0) {
        ok = false;
        break;
      }
      this.forReasonLits(v, (r) => {
        const rv = r >> 1;
        if (this.level[rv] === 0) return;
        if (this.seen[rv] !== 0) return;
        if (this.reasonKind[rv] === 0) {
          ok = false;
          return false;
        }
        this.seen[rv] = 2;
        touched.push(rv);
        stack.push(r);
      });
    }
    for (const t of touched) this.seen[t] = 0;
    return ok;
  }

  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    for (let i = this.trailLen - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.phase[v] = this.assign[v];
      this.assign[v] = 0;
      this.trailPos[v] = -1;
      this.reasonKind[v] = 0;
      this.reasonRef[v] = -1;
      this.assignedCells--;
      const cell = v - 1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      this.lineUnknowns[y]++;
      this.lineUnknowns[this.H + x]++;
      const rowLine = this.lines[y];
      rowLine.vals[x] = UNKNOWN;
      if (x < rowLine.chLo) rowLine.chLo = x;
      if (x > rowLine.chHi) rowLine.chHi = x;
      const colLine = this.lines[this.H + x];
      colLine.vals[y] = UNKNOWN;
      if (y < colLine.chLo) colLine.chLo = y;
      if (y > colLine.chHi) colLine.chHi = y;
      this.markDirty(y);
      this.markDirty(this.H + x);
      this.heapInsert(v);
    }
    this.trailLen = target;
    this.qhead = target;
    this.trailLim.length = level;
  }

  heapInsert(v) {
    if (this.heapPos[v] >= 0) return;
    const i = this.heap.length;
    this.heap.push(v);
    this.heapPos[v] = i;
    this.heapUp(i);
  }

  heapUp(i) {
    const heap = this.heap;
    const pos = this.heapPos;
    const v = heap[i];
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (this.activity[heap[par]] >= this.activity[v]) break;
      heap[i] = heap[par];
      pos[heap[i]] = i;
      i = par;
    }
    heap[i] = v;
    pos[v] = i;
  }

  heapDown(i) {
    const heap = this.heap;
    const pos = this.heapPos;
    const v = heap[i];
    const n = heap.length;
    for (;;) {
      const l = 2 * i + 1;
      const r = l + 1;
      let best = i;
      if (l < n && this.activity[heap[l]] > this.activity[heap[best]]) best = l;
      if (r < n && this.activity[heap[r]] > this.activity[heap[best]]) best = r;
      if (best === i) break;
      heap[i] = heap[best];
      pos[heap[i]] = i;
      i = best;
    }
    heap[i] = v;
    pos[v] = i;
  }

  heapUpdate(v) {
    const i = this.heapPos[v];
    if (i >= 0) this.heapUp(i);
  }

  pickVar() {
    // Branch on cells: among the top VSIDS candidates prefer the
    // cell whose tightest line (row or column) has fewest unknowns
    // and whose probing impact is highest — a decision there
    // constrains the puzzle most.
    const heap = this.heap;
    const pos = this.heapPos;
    const cands = [];
    while (heap.length > 0 && cands.length < 40) {
      const v = heap[0];
      const last = heap.pop();
      if (heap.length > 0) {
        heap[0] = last;
        pos[last] = 0;
        this.heapDown(0);
      }
      pos[v] = -1;
      if (this.assign[v] === 0) cands.push(v);
    }
    if (cands.length === 0) return 0;
    let best = cands[0];
    let bestScore = -1;
    for (const v of cands) {
      const cell = v - 1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      const unk = Math.min(this.lineUnknowns[y], this.lineUnknowns[this.H + x]);
      const imp = Math.sqrt(this.impact[v]);
      const score =
        (this.activity[v] / (1 + unk * 0.15)) * (1 + Math.min(imp, 40) / 10);
      if (score > bestScore) {
        bestScore = score;
        best = v;
      }
    }
    for (const v of cands) if (v !== best) this.heapInsert(v);
    return best;
  }

  // Top-k branching candidates by the pickVar score, without
  // consuming the winner: every popped candidate goes back on
  // the heap, and the caller decides one of them (the heap
  // discards it as assigned on a later pop).
  pickCandidates(k) {
    const heap = this.heap;
    const pos = this.heapPos;
    const scored = [];
    while (heap.length > 0 && scored.length < 40) {
      const v = heap[0];
      const last = heap.pop();
      if (heap.length > 0) {
        heap[0] = last;
        pos[last] = 0;
        this.heapDown(0);
      }
      pos[v] = -1;
      if (this.assign[v] !== 0) continue;
      const cell = v - 1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      const unk = Math.min(this.lineUnknowns[y], this.lineUnknowns[this.H + x]);
      const imp = Math.sqrt(this.impact[v]);
      const score =
        (this.activity[v] / (1 + unk * 0.15)) * (1 + Math.min(imp, 40) / 10);
      scored.push([score, v]);
    }
    this.work += scored.length;
    scored.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    for (const [, v] of scored) this.heapInsert(v);
    return scored.slice(0, k).map((e) => e[1]);
  }

  // Look-ahead decision for the deep-search regime: trial both
  // polarities of the top branching candidates under cheap
  // propagation. A polarity that conflicts is returned as the
  // decision itself, so the main loop's full propagation turns
  // it into a learnt clause refuting it. Otherwise the winning
  // candidate maximizes (implied+1) product over its polarities
  // — the branch constraining the grid most either way — and is
  // decided toward its more-implying polarity. Returns the lit
  // to decide, 0 when nothing is left to decide, or -2 when the
  // work budget ran out mid-trial.
  lookAheadDecision() {
    const cands = this.pickCandidates(3);
    if (cands.length === 0) return 0;
    const dl = this.trailLim.length;
    const base = this.trailLen;
    let bestLit = -1;
    let bestScore = -1;
    for (const cv of cands) {
      const imp = [0, 0];
      for (let t = 0; t < 2; t++) {
        const trial = (cv << 1) | t;
        this.work += 20;
        this.trailLim.push(this.trailLen);
        this.enqueue(trial, 0, -1, -1);
        const confl = this.propagateCheap();
        const hit = this.budgetHit;
        imp[t] = this.trailLen - base - 1;
        this.cancelUntil(dl);
        if (hit) return -2;
        if (confl) return trial;
      }
      const score = (imp[0] + 1) * (imp[1] + 1);
      if (score > bestScore) {
        bestScore = score;
        const phaseT = this.phase[cv] === 1 ? 0 : 1;
        bestLit =
          (cv << 1) | (imp[0] === imp[1] ? phaseT : imp[0] > imp[1] ? 0 : 1);
      }
    }
    return bestLit;
  }

  // Delete the worse half of learnt clauses (higher LBD first) and
  // compact the pool. Called only at decision level 0; clauses
  // reasoning a trail assignment are never deleted.
  reduceDB() {
    const locked = new Uint8Array(this.cOff.length);
    for (let i = 0; i < this.trailLen; i++) {
      const v = this.trail[i] >> 1;
      if (this.reasonKind[v] === 1) locked[this.reasonRef[v]] = 1;
    }
    const ids = [];
    for (let i = 0; i < this.cOff.length; i++)
      if (!this.cDel[i] && this.cLen[i] > 2 && this.cLbd[i] > 2 && !locked[i]) ids.push(i);
    ids.sort((a, b) => this.cLbd[b] - this.cLbd[a] || this.cAct[a] - this.cAct[b]);
    const remove = Math.floor(ids.length / 2);
    for (let i = 0; i < remove; i++) this.cDel[ids[i]] = 1;
    const remap = new Int32Array(this.cOff.length).fill(-1);
    const newPool = new Int32Array(Math.max(1 << 16, this.poolLen));
    let np = 0;
    const nOff = [];
    const nLen = [];
    const nAct = [];
    const nLbd = [];
    for (let i = 0; i < this.cOff.length; i++) {
      if (this.cDel[i]) continue;
      remap[i] = nOff.length;
      nOff.push(np);
      nLen.push(this.cLen[i]);
      nAct.push(this.cAct[i]);
      nLbd.push(this.cLbd[i]);
      const off = this.cOff[i];
      for (let k = 0; k < this.cLen[i]; k++) newPool[np++] = this.pool[off + k];
    }
    this.pool = newPool;
    this.poolLen = np;
    this.cOff = nOff;
    this.cLen = nLen;
    this.cAct = nAct;
    this.cLbd = nLbd;
    this.cDel = new Array(nOff.length).fill(0);
    this.learntCount = nOff.length;
    for (let i = 0; i < this.watchers.length; i++) {
      this.watchers[i] = [];
      this.binImp[i] = [];
    }
    for (let i = 0; i < nOff.length; i++) {
      if (nLen[i] < 2) continue;
      const off = nOff[i];
      if (nLen[i] === 2) {
        this.binImp[this.pool[off] ^ 1].push(this.pool[off + 1], i);
        this.binImp[this.pool[off + 1] ^ 1].push(this.pool[off], i);
      } else {
        this.watchers[this.pool[off] ^ 1].push(i, this.pool[off + 1]);
        this.watchers[this.pool[off + 1] ^ 1].push(i, this.pool[off]);
      }
    }
    for (let i = 0; i < this.trailLen; i++) {
      const v = this.trail[i] >> 1;
      if (this.reasonKind[v] === 1) this.reasonRef[v] = remap[this.reasonRef[v]];
    }
    // Drop the explanation store at this deterministic point:
    // explanations recomputed against the current trail come out
    // shorter than stale cached ones, and the fresher reasons
    // measurably deepen the hard tier's search.
    this.explStore.clear();
    this.explCount = 0;
  }

  // Propagation without explanation building: same UP + DP fixpoint
  // as propagate(), but a DP conflict is reported as a bare boolean
  // instead of an explanation clause. Used by cheap probing, where
  // only the existence of a contradiction matters.
  propagateCheap() {
    this.budgetHit = false;
    for (;;) {
      const cid = this.unitPropagate();
      if (cid >= 0) return true;
      let conflict = false;
      while (this.dirty.length > 0) {
        const lid = this.pickDirty();
        const nf = this.solveLine(lid);
        if (nf < 0) {
          conflict = true;
          break;
        }
        for (let i = 0; i < nf; i++) {
          const cell = this.forcedBuf[i * 2];
          const val = this.forcedBuf[i * 2 + 1];
          const lit = ((cell + 1) << 1) | (val === FILLED ? 0 : 1);
          if (!this.enqueue(lit, 2, lid, this.posInLine(lid, cell))) {
            conflict = true;
            break;
          }
        }
        if (conflict) break;
        if (this.work > this.workCap) {
          this.budgetHit = true;
          return false;
        }
      }
      if (conflict) return true;
      if (this.qhead >= this.trailLen && this.dirty.length === 0) return false;
    }
  }

  // Intersection probing of one var: assume each polarity in turn
  // and propagate (no conflict analysis), recording the implied
  // lits of each side. A contradiction on one side refutes that
  // polarity outright. A lit implied by BOTH polarities holds
  // unconditionally under the current level-0 facts, so it is
  // fixed at level 0 as a reason-free fact (level-0 vars are never
  // traversed by conflict analysis, so no clause is needed). The
  // product of the two implication counts is kept as the var's
  // impact score for branching: a cell whose both values constrain
  // the grid heavily is where a decision bites most. Returns false
  // when the work budget ran out mid-probe (no conclusion drawn).
  probeVarIntersect(v) {
    const litTrue = v << 1;
    const litFalse = (v << 1) | 1;
    // Polarity: v true.
    this.work += 50;
    const markA = this.trailLen;
    this.trailLim.push(this.trailLen);
    this.enqueue(litTrue, 0, -1, -1);
    let conflict = this.propagateCheap();
    if (this.budgetHit) {
      this.cancelUntil(0);
      return false;
    }
    if (conflict) {
      this.cancelUntil(0);
      this.enqueue(litFalse, 0, -1, -1);
      if (this.propagate()) this.done = true;
      return !this.budgetHit;
    }
    const genA = ++this.probeGen;
    let countA = 0;
    for (let i = markA + 1; i < this.trailLen; i++) {
      this.probeStamp[this.trail[i]] = genA;
      countA++;
    }
    this.work += countA;
    this.cancelUntil(0);
    // Polarity: v false.
    this.work += 50;
    const markB = this.trailLen;
    this.trailLim.push(this.trailLen);
    this.enqueue(litFalse, 0, -1, -1);
    conflict = this.propagateCheap();
    if (this.budgetHit) {
      this.cancelUntil(0);
      return false;
    }
    if (conflict) {
      this.cancelUntil(0);
      this.enqueue(litTrue, 0, -1, -1);
      if (this.propagate()) this.done = true;
      return !this.budgetHit;
    }
    let countB = 0;
    const commons = [];
    for (let i = markB + 1; i < this.trailLen; i++) {
      const l = this.trail[i];
      countB++;
      if (this.probeStamp[l] === genA) commons.push(l);
    }
    this.work += countB;
    this.cancelUntil(0);
    this.impact[v] = countA * countB;
    // Fix the common implications at level 0 (see the fixCommons
    // note in the constructor for why this pairs with the loose
    // restart policy).
    if (this.fixCommons) {
      let fixedAny = false;
      for (const l of commons) {
        if (this.assign[l >> 1] === 0) {
          this.enqueue(l, 0, -1, -1);
          fixedAny = true;
        }
      }
      if (fixedAny && this.propagate()) this.done = true;
    }
    return !this.budgetHit;
  }

  // Intersection probing over cells, tightest lines first, in
  // rounds until a round gains no new level-0 facts. Each cell
  // costs two propagations instead of a full conflict analysis, so
  // thousands of cells fit inside a modest work budget; refuted
  // values and common implications become permanent level-0 facts
  // that shrink the CDCL search far more than failed literals
  // alone. (Probing cells through full conflict analysis measured
  // several times more expensive per useful fact: every refuted
  // trial pays a DP-reason-heavy analyze.)
  probeCellsCheap(budget, maxCells) {
    this.cancelUntil(0);
    const confl = this.propagate();
    if (confl) {
      this.done = true;
      return;
    }
    if (this.budgetHit) return;
    for (let round = 0; round < 8; round++) {
      const cells = [];
      for (let cell = 0; cell < this.N; cell++) {
        if (this.assign[cell + 1] !== 0) continue;
        const y = (cell / this.W) | 0;
        const x = cell % this.W;
        cells.push([this.lineUnknowns[y] + this.lineUnknowns[this.H + x], cell]);
      }
      this.work += cells.length;
      cells.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      const before = this.trailLen;
      let probed = 0;
      for (const [, cell] of cells) {
        if (this.work > budget || this.done || probed >= maxCells) break;
        const v = cell + 1;
        if (this.assign[v] !== 0) continue;
        probed++;
        if (!this.probeVarIntersect(v)) break;
      }
      if (this.trailLen === before || this.done || this.work > budget) break;
    }
  }

  // Vivify one learnt clause: assume its lits false one by one and
  // propagate; a conflict or a lit turning true yields a shorter
  // implied clause that replaces it. Runs at level 0.
  vivifyClause(cid) {
    const lits = this.clauseLits(cid);
    const viv = [];
    this.trailLim.push(this.trailLen);
    let result = null;
    for (let i = 0; i < lits.length; i++) {
      const l = lits[i];
      const lv = this.litVal(l);
      if (lv === 1) {
        viv.push(l);
        result = viv;
        break;
      }
      if (lv === -1) continue;
      viv.push(l);
      this.enqueue(l ^ 1, 0, -1, -1);
      const c = this.propagate();
      if (this.budgetHit) {
        result = null;
        break;
      }
      if (c) {
        result = viv;
        break;
      }
      // A later lit may have turned true.
      let turned = -1;
      for (let j = i + 1; j < lits.length; j++) {
        if (this.litVal(lits[j]) === 1) {
          turned = lits[j];
          break;
        }
      }
      if (turned >= 0) {
        viv.push(turned);
        result = viv;
        break;
      }
    }
    this.cancelUntil(0);
    if (!result || result.length >= lits.length) return false;
    this.cDel[cid] = 1;
    if (result.length === 0) {
      this.done = true;
      return true;
    }
    const nid = this.addClause(result);
    this.cLbd[nid] = this.cLbd[cid];
    this.learntCount++;
    if (result.length === 1) {
      const c2 = this.propagate();
      if (c2) this.done = true;
    }
    return true;
  }

  vivifyBatch(budget) {
    this.cancelUntil(0);
    const confl = this.propagate();
    if (confl) {
      this.done = true;
      return;
    }
    const locked = new Uint8Array(this.cOff.length);
    for (let i = 0; i < this.trailLen; i++) {
      const v = this.trail[i] >> 1;
      if (this.reasonKind[v] === 1) locked[this.reasonRef[v]] = 1;
    }
    for (let cid = this.cOff.length - 1; cid >= 0; cid--) {
      if (this.work > budget || this.done) break;
      if (this.cDel[cid] || locked[cid]) continue;
      if (this.cLen[cid] < 3 || this.cLen[cid] > 40) continue;
      if (this.cLbd[cid] < 3 || this.cLbd[cid] > 12) continue;
      this.vivifyClause(cid);
    }
  }

  // Run the search until solved, proven unsatisfiable, or the work
  // cap is hit. Resumable: all state (trail, learnt clauses,
  // activities, phases) persists between slices, so a later slice
  // continues exactly where the previous one stopped.
  solveSlice(workCap) {
    if (this.done) return this.solved;
    this.workCap = workCap;
    if (!this.probedInit) {
      this.probedInit = true;
      // Intersection probing first: fixes cells at level 0 for the
      // price of two propagations each, before any branching. The
      // large tiers get a deep budget — their level-0 facts decide
      // whether the CDCL search can break through at all.
      this.probeCellsCheap(
        Math.min(workCap, this.work + (this.N > 2000 ? 60000000 : 1000000)),
        100000,
      );
      if (this.done) return false;
      if (this.work > workCap) return false;
    }
    for (;;) {
      const confl = this.propagate();
      if (this.budgetHit) return false;
      if (confl) {
        this.conflicts++;
        this.work += 30;
        if (this.trailLim.length === 0) {
          this.done = true;
          return false;
        }
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        const cid = this.addClause(learnt);
        this.cLbd[cid] = lbd;
        this.learntCount++;
        if (learnt.length > 1) this.enqueue(learnt[0], 1, cid, -1);
        this.varInc *= 1.0526;
        this.clauseInc *= 1.0526;
        this.lbdTotal += lbd;
        if (this.lbdQCount === 50) this.lbdQSum -= this.lbdQueue[this.lbdQHead];
        else this.lbdQCount++;
        this.lbdQueue[this.lbdQHead] = lbd;
        this.lbdQSum += lbd;
        this.lbdQHead = (this.lbdQHead + 1) % 50;
        const sinceRestart = this.conflicts - this.conflictsAtRestart;
        // Glucose-style bad-streak restart, tuned loose: on these
        // puzzles LBDs hover near the average for long stretches,
        // and a tight threshold restarts every few dozen conflicts,
        // re-diving into the same basin without exploring it.
        // Longer dives let learnt clauses accumulate into depth.
        // (Measured against a tight 1.2x/50 policy and an adaptive
        // tight/loose switch: the loose policy paired with common-
        // implication fixing and the fast DP below solves both
        // hard-tier instances the others each miss one of.)
        const badStreak =
          this.lbdQCount === 50 &&
          this.lbdQSum / 50 > 1.6 * (this.lbdTotal / this.conflicts);
        if ((badStreak && sinceRestart >= 400) || sinceRestart >= 4000) {
          this.cancelUntil(0);
          this.conflictsAtRestart = this.conflicts;
          this.lbdQCount = 0;
          this.lbdQSum = 0;
          this.lbdQHead = 0;
          for (let v = 1; v <= this.numVars; v++)
            if (this.targetPhase[v] !== 0) this.phase[v] = this.targetPhase[v];
          // Phase diversification: a deterministic LCG flips a
          // slice of the phases per restart. Pure target phasing
          // re-enters the same basin after every restart and the
          // search stalls; the flips keep learnt clauses shorter
          // and lower-LBD and let the search break through to
          // deeper trails. While the deepest trail stops improving
          // the flip rate escalates (about an eighth, rising toward
          // a quarter), so a stalled search is shaken harder instead
          // of circling the same basin at the same strength.
          // Seeded only by the restart counter and a fixed
          // constant, so the whole run stays deterministic.
          this.restartCount++;
          if (this.bestTrail > this.bestTrailAtRestart) {
            this.bestTrailAtRestart = this.bestTrail;
            this.restartsSinceBest = 0;
          } else {
            this.restartsSinceBest++;
          }
          this.fixCommons = true;
          const flipPct = Math.min(
            115,
            31 + ((this.restartsSinceBest >> 2) * 12),
          );
          let rng = (this.restartCount * 2654435761 + 987654321) >>> 0;
          for (let v = 1; v <= this.numVars; v++) {
            rng = (rng * 1664525 + 1013904223) >>> 0;
            if ((rng >>> 24) < flipPct) this.phase[v] = -this.phase[v];
          }
          const cap = 20000 + (this.conflicts >> 2);
          if (this.learntCount > cap) {
            this.reduceDB();
            this.lastReduce = this.conflicts;
          }
          if (this.conflicts - this.lastProbeConf >= 2000) {
            this.lastProbeConf = this.conflicts;
            // Learnt clauses since the last round may make new cell
            // values refutable and new implications common to both
            // polarities: intersection re-probing harvests them,
            // and vivification shortens mid-LBD learnt clauses.
            this.probeCellsCheap(Math.min(workCap, this.work + 20000000), 3000);
            if (this.done) return false;
            this.vivifyBatch(Math.min(workCap, this.work + 2000000));
            if (this.done) return false;
          }
        }
        if (this.work > workCap) return false;
      } else {
        if (this.trailLen > this.bestTrail) {
          this.bestTrail = this.trailLen;
          if (this.assignedCells > this.maxCells) this.maxCells = this.assignedCells;
          for (let i = 0; i < this.trailLen; i++) {
            const v = this.trail[i] >> 1;
            this.targetPhase[v] = this.assign[v];
          }
        }
        this.decisions++;
        // Past 15000 conflicts the easy instances are long
        // solved and the survivors are plateaued, circling at
        // partial depth because phase-guided decisions keep
        // re-entering the same basin: switch to look-ahead
        // branching (see lookAheadDecision). Gated on conflict
        // count so the fast trajectories of the smaller
        // instances, which solve well under the threshold,
        // are untouched.
        let lit;
        if (this.conflicts > 15000) {
          lit = this.lookAheadDecision();
          if (lit === -2) return false;
        } else {
          const v = this.pickVar();
          lit = v === 0 ? 0 : (v << 1) | (this.phase[v] === 1 ? 0 : 1);
        }
        if (lit === 0) {
          this.done = true;
          this.solved = verifyGrid(this.puzzle, this.gridFromAssign());
          return this.solved;
        }
        this.trailLim.push(this.trailLen);
        this.enqueue(lit, 0, -1, -1);
        if (this.work > workCap) return false;
      }
    }
  }

  gridFromAssign() {
    const g = new Int8Array(this.N);
    for (let i = 0; i < this.N; i++) g[i] = this.assign[i + 1] === 1 ? FILLED : EMPTY;
    return g;
  }

  gridText() {
    const rows = [];
    for (let y = 0; y < this.H; y++) {
      let row = '';
      for (let x = 0; x < this.W; x++)
        row += this.assign[y * this.W + x + 1] === 1 ? '#' : '.';
      rows.push(row);
    }
    return rows.join('\n') + '\n';
  }
}

function verifyGrid(puzzle, grid) {
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < puzzle.height; y++) {
    const row = [];
    for (let x = 0; x < puzzle.width; x++) row.push(grid[y * puzzle.width + x] === FILLED);
    if (!same(clueOf(row), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < puzzle.width; x++) {
    const col = [];
    for (let y = 0; y < puzzle.height; y++) col.push(grid[y * puzzle.width + x] === FILLED);
    if (!same(clueOf(col), puzzle.cols[x])) return false;
  }
  return true;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function emptyText(puzzle) {
  const row = '.'.repeat(puzzle.width);
  return Array.from({ length: puzzle.height }, () => row).join('\n') + '\n';
}

function main() {
  const ids = readdirSync(I).sort();
  const items = [];
  for (const id of ids) {
    try {
      const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
      mkdirSync(join(O, id), { recursive: true });
      // Fallback first: a format-valid answer exists for every
      // instance before any solving starts, whatever happens later.
      writeFileSync(join(O, id, 'solution.txt'), emptyText(puzzle));
      items.push({ id, puzzle, area: puzzle.width * puzzle.height, solver: null, solved: false, text: null });
    } catch {
      // Skip unreadable entries; the rest still get answers.
    }
  }
  items.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));

  // Deterministic work budget for the whole set, measured at
  // roughly 80M work per CPU-second on one core: 2.6B work is
  // about 32 CPU-seconds worst case, inside the grader wall
  // limit with margin for a slower grader core, while leaving
  // the large tiers enough conflicts to break through.
  const TOTAL_WORK = 2600000000;
  const SLICE = 75000000;
  let remaining = TOTAL_WORK;

  const writeItem = (item) => {
    try {
      writeFileSync(join(O, item.id, 'solution.txt'), item.text ?? emptyText(item.puzzle));
    } catch {
      // The fallback answer written at the start stands.
    }
  };
  const runSlice = (item, give) => {
    if (give <= 0 || item.solved || remaining <= 0) return;
    try {
      if (!item.solver) item.solver = new Solver(item.puzzle);
      const s = item.solver;
      if (s.done) {
        item.solved = s.solved;
        return;
      }
      const before = s.work;
      const ok = s.solveSlice(before + Math.min(give, remaining));
      remaining -= s.work - before;
      if (ok) {
        item.solved = true;
        item.text = s.gridText();
        // Flush the finished answer now, not only at the end, so
        // completed work is on disk whatever happens later.
        writeItem(item);
        item.solver = null;
      }
    } catch {
      item.solver = null;
    }
  };

  const small = items.filter((it) => it.area <= 2600);
  const big = items.filter((it) => it.area > 2600);

  // Phase A: small instances run to completion. They are cheap, and
  // any unused work rolls forward to the large tiers.
  for (const item of small) {
    runSlice(item, 120000000);
    if (!item.solved && remaining > 0) runSlice(item, 120000000);
    if (item.solver) {
      item.text = item.solver.gridText();
      item.solver = null;
      writeItem(item);
    }
  }

  // Phase B1: every large instance gets one probing slice. The
  // slice runs the level-0 probing and the first thousands of
  // conflicts, after which maxCells (the most cells ever assigned
  // on one trail) is a deterministic progress signal.
  for (const item of big) runSlice(item, 100000000);

  // Phase B2: concentrate the remaining budget on the unsolved
  // large instance with the deepest progress (maxCells), slice
  // after slice, until it solves. Splitting the budget evenly
  // starves every large instance below its breakthrough point;
  // concentration finishes the most tractable one first, then
  // rolls what is left to the next. Two guards keep the
  // concentration honest: a leader whose depth does not improve
  // by a real margin over four slices is parked (it may be
  // plateaued), and a laggard trailing below 60% of the leader's
  // depth is parked too, so hopeless instances stop sipping
  // budget a few cells at a time. When every candidate is
  // parked, all unpark and the ranking restarts — parked is a
  // budget decision, never a verdict.
  for (const item of big) {
    item.lastMax = item.solver ? item.solver.maxCells : 0;
    item.stall = 0;
    item.slices = 0;
    item.parked = false;
  }
  for (;;) {
    if (remaining <= 0) break;
    const cand = big.filter(
      (it) => !it.solved && it.solver && !it.solver.done,
    );
    if (cand.length === 0) break;
    let pool = cand.filter((it) => !it.parked);
    if (pool.length === 0) {
      for (const it of cand) {
        it.parked = false;
        it.stall = 0;
      }
      pool = cand;
    }
    let best = pool[0];
    for (const it of pool) {
      if (
        it.solver.maxCells > best.solver.maxCells ||
        (it.solver.maxCells === best.solver.maxCells && it.area < best.area)
      ) {
        best = it;
      }
    }
    runSlice(best, SLICE);
    if (best.solver) {
      best.slices++;
      // Depth must improve by a real margin to reset the stall
      // counter: trickling a few cells per slice is a plateau
      // wearing a progress costume.
      if (best.solver.maxCells >= best.lastMax + 25) {
        best.lastMax = best.solver.maxCells;
        best.stall = 0;
      } else if (++best.stall >= 4) {
        best.parked = true;
      }
      for (const it of cand) {
        if (it !== best && it.solver.maxCells < 0.6 * best.solver.maxCells) {
          it.parked = true;
        }
      }
    }
  }

  for (const item of items) {
    if (item.solver) {
      try {
        item.text = item.solver.gridText();
      } catch {
        item.text = null;
      }
      item.solver = null;
    }
    writeItem(item);
  }
}

try {
  main();
} catch {
  // Never exit non-zero: fallback answers were written first.
}
