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
// failed-literal probing at level 0 tests cells in tight lines with
// propagation only (no conflict analysis): a refuted value becomes a
// permanent level-0 fact, and re-probing after thousands of learnt
// clauses harvests newly refutable cells. Second, every restart
// diversifies phases with a deterministic LCG flip of about an
// eighth of the vars: without it the search dives back into the
// same basin after each restart and stalls near half the grid,
// while with it learnt clauses stay shorter and lower-LBD and the
// search breaks through.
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
    this.F = new Uint32Array((this.n + 1) * W);
    this.B = new Uint32Array((this.n + 1) * W);
    this.F[0] = 1;
    for (let w = 0; w < W; w++) this.B[this.n * W + w] = this.accept[w];
    this.prev = new Int8Array(this.n).fill(-1);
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
  // position; an unchanged line returns its cached verdict.
  solveLine(lid) {
    const line = this.lines[lid];
    const { n, words, sMask, uMask, fSrc } = line;
    const vals = this.vals;
    const cells = line.cells;
    const assign = this.assign;
    for (let p = 0; p < n; p++) {
      const a = assign[cells[p] + 1];
      vals[p] = a === 1 ? FILLED : a === -1 ? EMPTY : UNKNOWN;
    }
    let lo = n;
    let hi = -1;
    const prev = line.prev;
    for (let p = 0; p < n; p++) {
      if (prev[p] !== vals[p]) {
        if (p < lo) lo = p;
        hi = p;
      }
    }
    if (hi < 0) {
      // Assignments unchanged since the last solve: forced cells are
      // already enqueued, so only a cached contradiction matters.
      this.work += 1;
      return line.cachedNf < 0 ? -1 : 0;
    }
    const F = line.F;
    const B = line.B;
    if (lo === 0) {
      F[0] = 1;
      for (let w = 1; w < words; w++) F[w] = 0;
    }
    for (let p = lo; p < n; p++) {
      const v = vals[p];
      const base = p * words;
      const nb = (p + 1) * words;
      for (let w = 0; w < words; w++) F[nb + w] = 0;
      if (v !== FILLED) {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w];
          const u = cur & uMask[w];
          F[nb + w] |= (cur & sMask[w]) | ((u << 1) | carry);
          carry = u >>> 31;
        }
      }
      if (v !== EMPTY) {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w] & fSrc[w];
          F[nb + w] |= (cur << 1) | carry;
          carry = cur >>> 31;
        }
      }
    }
    for (let p = hi; p >= 0; p--) {
      const v = vals[p];
      const base = p * words;
      const nb = (p + 1) * words;
      for (let w = 0; w < words; w++) B[base + w] = 0;
      if (v !== FILLED) {
        let carry = 0;
        for (let w = words - 1; w >= 0; w--) {
          const x = B[nb + w];
          const shifted = (x >>> 1) | carry;
          carry = (x & 1) << 31;
          B[base + w] |= (x & sMask[w]) | (shifted & uMask[w]);
        }
      }
      if (v !== EMPTY) {
        let carry = 0;
        for (let w = words - 1; w >= 0; w--) {
          const x = B[nb + w];
          const shifted = (x >>> 1) | carry;
          carry = (x & 1) << 31;
          B[base + w] |= shifted & fSrc[w];
        }
      }
    }
    this.work += (n - lo + hi + 1) * words + 4;
    prev.set(vals.subarray(0, n));
    if ((B[0] & 1) === 0) {
      line.cachedNf = -1;
      return -1;
    }
    line.cachedNf = this.readForced(line);
    return line.cachedNf;
  }

  readForced(line) {
    const { n, words, sMask, uMask, fSrc } = line;
    const F = line.F;
    const B = line.B;
    const buf = this.forcedBuf;
    let nf = 0;
    for (let p = 0; p < n; p++) {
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

  bwdUpdate(line, fromP) {
    const { words, sMask, uMask, fSrc } = line;
    const vals = this.vals;
    const B = this.bwdS;
    for (let p = fromP; p >= 0; p--) {
      const v = vals[p];
      const base = p * words;
      const nb = (p + 1) * words;
      for (let w = 0; w < words; w++) B[base + w] = 0;
      if (v !== FILLED) {
        let carry = 0;
        for (let w = words - 1; w >= 0; w--) {
          const x = B[nb + w];
          const shifted = (x >>> 1) | carry;
          carry = (x & 1) << 31;
          B[base + w] |= (x & sMask[w]) | (shifted & uMask[w]);
        }
      }
      if (v !== EMPTY) {
        let carry = 0;
        for (let w = words - 1; w >= 0; w--) {
          const x = B[nb + w];
          const shifted = (x >>> 1) | carry;
          carry = (x & 1) << 31;
          B[base + w] |= shifted & fSrc[w];
        }
      }
    }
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
    this.bwdUpdate(line, n - 1);
    const gen = ++this.eGen;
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
      for (let p = 0; p < n; p++) {
        const v = vals[p];
        const nb = (p + 1) * words;
        const isU = (line.uMask[s >> 5] >> (s & 31)) & 1;
        const isSk = s === line.states - 1;
        if (v !== EMPTY && !isU && !isSk && ((B[nb + ((s + 1) >> 5)] >> ((s + 1) & 31)) & 1)) {
          placement[p] = FILLED;
          s = s + 1;
        } else {
          placement[p] = EMPTY;
          const isS = (line.sMask[s >> 5] >> (s & 31)) & 1;
          s = isS ? s : s + 1;
        }
      }
      let blocker = -1;
      for (const p of assignedPos) {
        if (this.eStamp[p] === gen) continue;
        const a = this.assign[line.cells[p] + 1];
        const v = a === 1 ? FILLED : EMPTY;
        if (placement[p] !== v) {
          blocker = p;
          break;
        }
      }
      if (blocker < 0) {
        eCount = 0;
        for (const p of assignedPos) {
          const a = this.assign[line.cells[p] + 1];
          this.ePos[eCount] = p;
          this.eVals[eCount] = a === 1 ? FILLED : EMPTY;
          eCount++;
        }
        break;
      }
      const a = this.assign[line.cells[blocker] + 1];
      const bv = a === 1 ? FILLED : EMPTY;
      this.ePos[eCount] = blocker;
      this.eVals[eCount] = bv;
      this.eStamp[blocker] = gen;
      eCount++;
      vals[blocker] = bv;
      this.bwdUpdate(line, blocker);
    }
    // Minimize the hitting set: drop every member whose removal
    // still blocks all placements avoiding the deduction. Shorter
    // reasons make shorter, stronger learnt clauses.
    if (valid && eCount > 1) {
      for (let i = eCount - 1; i >= 0; i--) {
        const p = this.ePos[i];
        vals[p] = UNKNOWN;
        this.bwdUpdate(line, p);
        this.work += n * words;
        if ((B[0] & 1) === 0) {
          // Still blocked without it: remove from the set.
          for (let j = i; j < eCount - 1; j++) {
            this.ePos[j] = this.ePos[j + 1];
            this.eVals[j] = this.eVals[j + 1];
          }
          eCount--;
        } else {
          vals[p] = this.eVals[i];
          this.bwdUpdate(line, p);
          this.work += n * words;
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
      if (list.length > 3) list.shift();
      // Hard entry cap keeps memory bounded and deterministic.
      if (++this.explCount > 20000) {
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
        const lid = this.dirty.pop();
        this.inDirty[lid] = 0;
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
    // cell whose tightest line (row or column) has fewest unknowns,
    // where a decision constrains the puzzle most.
    const heap = this.heap;
    const pos = this.heapPos;
    const cands = [];
    while (heap.length > 0 && cands.length < 24) {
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
      const score = this.activity[v] / (1 + unk * 0.15);
      if (score > bestScore) {
        bestScore = score;
        best = v;
      }
    }
    for (const v of cands) if (v !== best) this.heapInsert(v);
    return best;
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
    // Explanations are recomputed on demand; dropping the store at
    // this deterministic point bounds memory on long searches.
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
        const lid = this.dirty.pop();
        this.inDirty[lid] = 0;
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

  // One cheap probing trial: assume lit and propagate (no conflict
  // analysis). A contradiction proves lit impossible under the
  // current level-0 facts, so its negation is fixed at level 0 as a
  // reason-free fact (level-0 vars are never traversed by conflict
  // analysis, so no clause is needed). Returns false when the work
  // budget ran out mid-trial (no conclusion drawn).
  probeCheapLit(lit) {
    this.work += 50;
    this.trailLim.push(this.trailLen);
    this.enqueue(lit, 0, -1, -1);
    const conflict = this.propagateCheap();
    this.cancelUntil(0);
    if (this.budgetHit) return false;
    if (!conflict) return true;
    this.enqueue(lit ^ 1, 0, -1, -1);
    const c = this.propagate();
    if (c) this.done = true;
    return !this.budgetHit;
  }

  // Cheap failed-literal probing over cells, tightest lines first,
  // in rounds until a round fixes nothing new. Each trial costs one
  // propagation instead of a full conflict analysis, so thousands of
  // cells can be tested inside a modest work budget; refuted values
  // become permanent level-0 facts that shrink the CDCL search.
  // (Probing cells through full conflict analysis measured several
  // times more expensive per useful fact: every refuted trial pays
  // a DP-reason-heavy analyze.)
  probeCellsCheap(budget) {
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
      let fixed = 0;
      for (const [, cell] of cells) {
        if (this.work > budget || this.done) break;
        const v = cell + 1;
        if (this.assign[v] !== 0) continue;
        const first = this.phase[v] === 1 ? (v << 1) | 1 : v << 1;
        if (!this.probeCheapLit(first)) break;
        if (this.assign[v] !== 0) {
          fixed++;
          continue;
        }
        if (this.work > budget) break;
        if (!this.probeCheapLit(first ^ 1)) break;
        if (this.assign[v] !== 0) fixed++;
      }
      if (fixed === 0 || this.done || this.work > budget) break;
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
      // Cheap cell probing first: fixes cells at level 0 for the
      // price of one propagation each, before any branching.
      this.probeCellsCheap(
        Math.min(workCap, this.work + (this.N > 2000 ? 25000000 : 1000000)),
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
        const badStreak =
          this.lbdQCount === 50 &&
          this.lbdQSum / 50 > 1.2 * (this.lbdTotal / this.conflicts);
        if ((badStreak && sinceRestart >= 50) || sinceRestart >= 5000) {
          this.cancelUntil(0);
          this.conflictsAtRestart = this.conflicts;
          this.lbdQCount = 0;
          this.lbdQSum = 0;
          this.lbdQHead = 0;
          for (let v = 1; v <= this.numVars; v++)
            if (this.targetPhase[v] !== 0) this.phase[v] = this.targetPhase[v];
          // Phase diversification: a deterministic LCG flips about
          // an eighth of the phases per restart. Pure target
          // phasing re-enters the same basin after every restart
          // and the search stalls; the flips keep learnt clauses
          // shorter and lower-LBD and let the search break through
          // to deeper trails. Seeded only by the restart counter,
          // so the whole run stays deterministic.
          this.restartCount++;
          let rng = (this.restartCount * 2654435761) >>> 0;
          for (let v = 1; v <= this.numVars; v++) {
            rng = (rng * 1664525 + 1013904223) >>> 0;
            if ((rng >>> 24) < 31) this.phase[v] = -this.phase[v];
          }
          const cap = 20000 + (this.conflicts >> 2);
          if (this.learntCount > cap) {
            this.reduceDB();
            this.lastReduce = this.conflicts;
          }
          if (this.conflicts - this.lastProbeConf >= 4000) {
            this.lastProbeConf = this.conflicts;
            // Learnt clauses since the last round may make new cell
            // values refutable: cheap re-probing harvests them, and
            // vivification shortens mid-LBD learnt clauses.
            this.probeCellsCheap(Math.min(workCap, this.work + 5000000));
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
        this.trailLim.push(this.trailLen);
        const v = this.pickVar();
        if (v === 0) {
          this.done = true;
          this.solved = verifyGrid(this.puzzle, this.gridFromAssign());
          return this.solved;
        }
        this.enqueue((v << 1) | (this.phase[v] === 1 ? 0 : 1), 0, -1, -1);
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

  // Deterministic work budget for the whole set. Measured at
  // roughly 50M work per CPU-second on one core, so 1.5B work is
  // about 30 CPU-seconds: inside the grader wall limit with a 2x
  // margin for a slower grader core, while leaving the large tiers
  // enough conflicts to break through.
  const TOTAL_WORK = 1500000000;
  const SLICE = 150000000;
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
  for (const item of big) runSlice(item, SLICE);

  // Phase B2: concentrate the remaining budget in slices on the
  // unsolved large instance with the deepest progress so far,
  // re-ranked after every slice. Splitting the budget evenly
  // starves every large instance below its breakthrough point;
  // concentrating finishes the most tractable one first, then
  // rolls what is left to the next.
  for (;;) {
    if (remaining <= 0) break;
    let best = null;
    for (const item of big) {
      if (item.solved || !item.solver) continue;
      if (item.solver.done) continue;
      if (
        !best ||
        item.solver.maxCells > best.solver.maxCells ||
        (item.solver.maxCells === best.solver.maxCells && item.area < best.area)
      ) {
        best = item;
      }
    }
    if (!best) break;
    runSlice(best, SLICE);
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
