// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// CDCL search (watched literals + binary implication lists, 1-UIP
// learning with clause minimization, VSIDS branching, Glucose-style
// restarts, target phasing, LBD-based clause deletion) over a SAT
// encoding of the puzzle, strengthened by exact line propagation:
// every row and column is also propagated by forward/backward DP over
// a block automaton (arc consistency), and DP deductions enter conflict
// analysis through on-demand explanation clauses (a small set of
// assigned cells that already forces the deduction, found by a
// placement hitting-set search and cached).
//
// The SAT encoding gives each block start variables in an order
// encoding (o[b][p] = "block b starts at >= p", bs[b][p] = "starts
// exactly at p"), ordering clauses between consecutive blocks, and
// channeling clauses to the cells both ways, so learning produces
// compact nogoods about block positions while DP propagation detects
// contradictions after few decisions.
//
// Everything runs under a deterministic work budget (counted
// propagations, DP steps and conflicts, never the clock, no
// randomness), so two executions write identical bytes. Instances are
// solved smallest first in resumable work slices; every instance
// always gets a format-valid answer, and a grid counts as solved only
// after it verifies against every clue.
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
    this.done = false;
    this.solved = false;
    this.conflicts = 0;
    this.decisions = 0;
    this.varInc = 1;
    this.clauseInc = 1;
    this.learntCount = 0;
    this.conflictsAtRestart = 0;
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

    // Variable allocation: cells 1..N, then per line/block order and
    // start variables.
    this.numVars = this.N;
    const enc = [];
    for (const line of this.lines) {
      const n = line.n;
      const k = line.clue.length;
      const suffix = new Array(k + 1).fill(0);
      for (let b = k - 1; b >= 0; b--) suffix[b] = suffix[b + 1] + line.clue[b] + 1;
      const blocks = [];
      let lo = 0;
      for (let b = 0; b < k; b++) {
        const hi = n - line.clue[b] - Math.max(0, suffix[b + 1] - 1);
        const oVars = [];
        for (let p = lo; p <= hi + 1; p++) oVars.push(++this.numVars);
        const bsVars = [];
        for (let p = lo; p <= hi; p++) bsVars.push(++this.numVars);
        blocks.push({ lo, hi, len: line.clue[b], oVars, bsVars });
        lo += line.clue[b] + 1;
      }
      enc.push({ cells: line.cells, blocks });
    }
    const V = this.numVars;
    this.assign = new Int8Array(V + 1);
    this.level = new Int32Array(V + 1);
    this.trailPos = new Int32Array(V + 1).fill(-1);
    this.phase = new Int8Array(V + 1).fill(-1);
    this.activity = new Float64Array(V + 1);
    this.seen = new Uint8Array(V + 1);
    // reasonKind: 0 decision, 1 clause, 2 dp. reasonRef: clause id or
    // line id. reasonPos: forced position in line (dp only).
    this.reasonKind = new Uint8Array(V + 1);
    this.reasonRef = new Int32Array(V + 1).fill(-1);
    this.reasonPos = new Int32Array(V + 1).fill(-1);
    this.trail = new Int32Array(V);
    this.trailLen = 0;
    this.trailLim = [];
    this.qhead = 0;
    this.assignedCells = 0;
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
    // Two VSIDS heaps: structural vars (block starts / order vars) are
    // decided first; cells are decided only once every block is placed.
    this.heaps = [[], []];
    this.heapPoss = [new Int32Array(V + 1).fill(-1), new Int32Array(V + 1).fill(-1)];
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
    this.explCache = new Map();
    this.dirty = [];
    this.inDirty = new Uint8Array(this.lines.length);
    for (let i = 0; i < this.lines.length; i++) this.markDirty(i);

    this.seedPhases();
    this.bsVars = [];
    this.oVars = [];
    this.varLine = new Int32Array(V + 1).fill(-1);
    this.lineUnknowns = new Int32Array(this.lines.length);
    this.lines.forEach((line, li) => {
      this.lineUnknowns[li] = line.n;
    });
    enc.forEach(({ blocks }, li) => {
      for (const blk of blocks) {
        const mid = blk.lo + ((blk.hi - blk.lo) >> 1);
        blk.oVars.forEach((v, i) => {
          this.activity[v] = this.lineScore[li];
          this.phase[v] = blk.lo + i <= mid ? 1 : -1;
          this.oVars.push(v);
          this.varLine[v] = li;
        });
        for (const v of blk.bsVars) {
          this.activity[v] = this.lineScore[li];
          this.phase[v] = -1;
          this.bsVars.push(v);
          this.varLine[v] = li;
        }
      }
    });
    this.probedInit = false;
    this.lastProbeConf = 0;
    for (let v = 1; v <= V; v++) this.heapInsert(v);

    // Encoding clauses.
    const lit = (v, neg) => (v << 1) | (neg ? 1 : 0);
    for (const { cells, blocks } of enc) {
      const n = cells.length;
      for (let b = 0; b < blocks.length; b++) {
        const blk = blocks[b];
        const { lo, len, oVars, bsVars } = blk;
        this.addClause([lit(oVars[0], false)]);
        this.addClause([lit(oVars[oVars.length - 1], true)]);
        for (let i = 1; i < oVars.length; i++)
          this.addClause([lit(oVars[i], true), lit(oVars[i - 1], false)]);
        for (let i = 0; i < bsVars.length; i++) {
          const bs = bsVars[i];
          this.addClause([lit(bs, true), lit(oVars[i], false)]);
          this.addClause([lit(bs, true), lit(oVars[i + 1], true)]);
          this.addClause([lit(oVars[i], true), lit(oVars[i + 1], false), lit(bs, false)]);
        }
        if (b + 1 < blocks.length) {
          const nxt = blocks[b + 1];
          for (let i = 0; i < oVars.length - 1; i++) {
            const q = lo + i + len + 1;
            if (q > nxt.lo) this.addClause([lit(oVars[i], true), lit(nxt.oVars[q - nxt.lo], false)]);
          }
        }
        for (let i = 0; i < bsVars.length; i++) {
          const p = lo + i;
          const bs = bsVars[i];
          for (let t = 0; t < len; t++)
            this.addClause([lit(bs, true), lit(cells[p + t] + 1, false)]);
          if (p > 0) this.addClause([lit(bs, true), lit(cells[p - 1] + 1, true)]);
          if (p + len < n) this.addClause([lit(bs, true), lit(cells[p + len] + 1, true)]);
        }
      }
      for (let t = 0; t < n; t++) {
        const cov = [lit(cells[t] + 1, true)];
        for (const blk of blocks) {
          for (let i = 0; i < blk.bsVars.length; i++) {
            const p = blk.lo + i;
            if (p <= t && t < p + blk.len) cov.push(lit(blk.bsVars[i], false));
          }
        }
        this.addClause(cov);
      }
    }
    // Clauses below this id are the encoding itself; reduceDB must
    // never delete them.
    this.origClauses = this.cOff.length;
  }

  // One-off completion counts per line (automaton DP) to seed phases
  // and initial activities.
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
    this.lineScore = lineScore;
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
    if (v <= this.N) {
      this.assignedCells++;
      const cell = v - 1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      this.lineUnknowns[y]--;
      this.lineUnknowns[this.H + x]--;
      this.markDirty(y);
      this.markDirty(this.H + x);
    }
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
  // adding one assigned cell it disagrees with.
  explain(lid, forcedPos, forcedVal, assignedPos) {
    this.work += 20;
    const line = this.lines[lid];
    const { n, words, accept } = line;
    // Compact exact cache key: one char per assigned position
    // (position*2 + filled bit), prefixed by the deduction identity.
    const codes = [lid + 1, forcedPos + 2, forcedVal + 1];
    for (const p of assignedPos)
      codes.push(p * 2 + (this.assign[line.cells[p] + 1] === 1 ? 1 : 0) + 1);
    const key = String.fromCharCode(...codes);
    const cached = this.explCache.get(key);
    if (cached) return cached;
    const vals = this.vals;
    const B = this.bwdS;
    vals.fill(UNKNOWN, 0, n);
    if (forcedPos >= 0) vals[forcedPos] = forcedVal === FILLED ? EMPTY : FILLED;
    for (let w = 0; w < words; w++) B[n * words + w] = accept[w];
    this.bwdUpdate(line, n - 1);
    const gen = ++this.eGen;
    let eCount = 0;
    const placement = this.placement;
    for (;;) {
      if ((B[0] & 1) === 0) break;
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
    const lits = [];
    if (forcedPos >= 0) {
      const cell = line.cells[forcedPos];
      lits.push(((cell + 1) << 1) | (forcedVal === FILLED ? 0 : 1));
    }
    for (let i = 0; i < eCount; i++) {
      const cell = line.cells[this.ePos[i]];
      lits.push(((cell + 1) << 1) | (this.eVals[i] === FILLED ? 1 : 0));
    }
    // Hard entry cap keeps memory bounded and deterministic.
    if (this.explCache.size > 20000) this.explCache.clear();
    this.explCache.set(key, lits);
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
    if (this.reasonKind[v] === 1) return this.clauseLits(this.reasonRef[v]);
    const lid = this.reasonRef[v];
    const pos = this.reasonPos[v];
    const forcedVal = this.assign[v] === 1 ? FILLED : EMPTY;
    return this.explain(lid, pos, forcedVal, this.assignedPosBefore(lid, this.trailPos[v]));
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
          dpConflict = this.explain(lid, -1, 0, this.assignedPosBefore(lid, Infinity));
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
            dpConflict = this.explain(lid, pos, val, all);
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
  analyze(conflLits) {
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
      if (v <= this.N) {
        this.assignedCells--;
        const cell = v - 1;
        const y = (cell / this.W) | 0;
        const x = cell % this.W;
        this.lineUnknowns[y]++;
        this.lineUnknowns[this.H + x]++;
        this.markDirty(y);
        this.markDirty(this.H + x);
      }
      this.heapInsert(v);
    }
    this.trailLen = target;
    this.qhead = target;
    this.trailLim.length = level;
  }

  heapIdx(v) {
    return v <= this.N ? 0 : 1;
  }

  heapInsert(v) {
    const h = this.heapIdx(v);
    const heap = this.heaps[h];
    const pos = this.heapPoss[h];
    if (pos[v] >= 0) return;
    let i = heap.length;
    heap.push(v);
    pos[v] = i;
    this.heapUp(h, i);
  }

  heapUp(h, i) {
    const heap = this.heaps[h];
    const pos = this.heapPoss[h];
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

  heapDown(h, i) {
    const heap = this.heaps[h];
    const pos = this.heapPoss[h];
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
    const h = this.heapIdx(v);
    const i = this.heapPoss[h][v];
    if (i >= 0) this.heapUp(h, i);
  }

  pickVar() {
    // Structural vars first. Among the top VSIDS candidates, prefer
    // vars of the tightest lines (fewest unknown cells), where a
    // decision constrains the puzzle most.
    const heap = this.heaps[1];
    const pos = this.heapPoss[1];
    const cands = [];
    while (heap.length > 0 && cands.length < 24) {
      const v = heap[0];
      const last = heap.pop();
      if (heap.length > 0) {
        heap[0] = last;
        pos[last] = 0;
        this.heapDown(1, 0);
      }
      pos[v] = -1;
      if (this.assign[v] === 0) cands.push(v);
    }
    if (cands.length > 0) {
      let best = cands[0];
      let bestScore = -1;
      for (const v of cands) {
        const li = this.varLine[v];
        const unk = li >= 0 ? this.lineUnknowns[li] : 99;
        const score = this.activity[v] / (1 + unk * 0.15);
        if (score > bestScore) {
          bestScore = score;
          best = v;
        }
      }
      for (const v of cands) if (v !== best) this.heapInsert(v);
      return best;
    }
    const heapC = this.heaps[0];
    const posC = this.heapPoss[0];
    while (heapC.length > 0) {
      const v = heapC[0];
      const last = heapC.pop();
      if (heapC.length > 0) {
        heapC[0] = last;
        posC[last] = 0;
        this.heapDown(0, 0);
      }
      posC[v] = -1;
      if (this.assign[v] === 0) return v;
    }
    return 0;
  }

  // Delete the worse half of learnt clauses (higher LBD first) and
  // compact the pool. Called only at decision level 0; encoding
  // clauses and clauses reasoning a trail assignment are never
  // deleted.
  reduceDB() {
    const locked = new Uint8Array(this.cOff.length);
    for (let i = 0; i < this.trailLen; i++) {
      const v = this.trail[i] >> 1;
      if (this.reasonKind[v] === 1) locked[this.reasonRef[v]] = 1;
    }
    const ids = [];
    for (let i = this.origClauses; i < this.cOff.length; i++)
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
    this.learntCount = nOff.length - this.origClauses;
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
  }

  // Failed-literal probing at level 0: try placing each block (bs
  // true) and tightening each block range (o vars, both directions);
  // a conflict proves the trial impossible and its negation becomes a
  // permanent level-0 fact via the learnt clause.
  probeBatch(budget) {
    this.cancelUntil(0);
    let confl = this.propagate();
    if (confl) {
      this.done = true;
      return;
    }
    const trials = [];
    for (const v of this.bsVars) if (this.assign[v] === 0) trials.push(v << 1);
    for (const v of this.oVars) {
      if (this.assign[v] !== 0) continue;
      trials.push(v << 1, (v << 1) | 1);
    }
    trials.sort((a, b) => this.activity[b >> 1] - this.activity[a >> 1] || a - b);
    for (const lit of trials) {
      if (this.work > budget || this.done) break;
      if (this.assign[lit >> 1] !== 0) continue;
      this.trailLim.push(this.trailLen);
      this.enqueue(lit, 0, -1, -1);
      const c = this.propagate();
      if (this.budgetHit) {
        this.cancelUntil(0);
        break;
      }
      if (c) {
        this.conflicts++;
        this.work += 30;
        const { learnt, btLevel, lbd } = this.analyze(c);
        this.cancelUntil(btLevel);
        const cid = this.addClause(learnt);
        this.cLbd[cid] = lbd;
        this.learntCount++;
        if (learnt.length > 1) this.enqueue(learnt[0], 1, cid, -1);
        this.cancelUntil(0);
        confl = this.propagate();
        if (confl) {
          this.done = true;
          return;
        }
      } else {
        this.cancelUntil(0);
      }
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
    let improved = 0;
    for (let cid = this.cOff.length - 1; cid >= this.origClauses; cid--) {
      if (this.work > budget || this.done) break;
      if (this.cDel[cid] || locked[cid]) continue;
      if (this.cLen[cid] < 3 || this.cLen[cid] > 40) continue;
      if (this.cLbd[cid] < 3 || this.cLbd[cid] > 12) continue;
      if (this.vivifyClause(cid)) improved++;
    }
    return improved;
  }

  solveSlice(workCap) {
    if (this.done) return this.solved;
    this.workCap = workCap;
    if (!this.probedInit) {
      this.probedInit = true;
      const probeBudget = this.N > 2000 ? 10000000 : 1000000;
      this.probeBatch(Math.min(workCap, this.work + probeBudget));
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
          const cap = 20000 + (this.conflicts >> 2);
          if (this.learntCount > cap) {
            this.reduceDB();
            this.lastReduce = this.conflicts;
          }
          if (this.conflicts - this.lastProbeConf >= 4000) {
            this.lastProbeConf = this.conflicts;
            this.probeBatch(Math.min(workCap, this.work + 2000000));
            if (this.done) return false;
            this.vivifyBatch(Math.min(workCap, this.work + 2000000));
            if (this.done) return false;
          }
        }
        if (this.work > workCap) return false;
      } else {
        if (this.trailLen > this.bestTrail) {
          this.bestTrail = this.trailLen;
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
      writeFileSync(join(O, id, 'solution.txt'), emptyText(puzzle));
      items.push({ id, puzzle, area: puzzle.width * puzzle.height, solver: null, solved: false });
    } catch {
      // Skip unreadable entries; the rest still get answers.
    }
  }
  items.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));

  // Budget: instances in ascending size order each get a share
  // proportional to area^1.25 (small ones solve well inside theirs);
  // unused share rolls forward, and a second pass distributes any
  // leftover among the still-unsolved. Each solver is released as
  // soon as its grid is extracted, so peak memory stays at one
  // solver's footprint.
  const TOTAL_WORK = 300000000;
  let remaining = TOTAL_WORK;
  const runSlice = (item, give) => {
    if (give <= 0 || item.solved) return;
    try {
      if (!item.solver) item.solver = new Solver(item.puzzle);
      const s = item.solver;
      if (s.done) {
        item.solved = s.solved;
        return;
      }
      const before = s.work;
      const ok = s.solveSlice(before + give);
      remaining -= s.work - before;
      if (ok) item.solved = true;
    } catch {
      item.solved = false;
      item.solver = null;
    }
  };
  const finishItem = (item) => {
    try {
      if (item.solver) {
        item.text = item.solver.gridText();
        item.solver = null;
      }
    } catch {
      item.solver = null;
    }
  };
  const weights = items.map((it) => Math.pow(it.area, 1.25));
  // Pass 1: smaller instances get a generous share and run to
  // completion; big instances get only a token slice (enough to solve
  // if they are easy). Every solver is released right after its grid
  // is extracted.
  items.forEach((item, i) => {
    let wLeft = 0;
    for (let j = i; j < items.length; j++) wLeft += weights[j];
    const share = Math.floor((remaining * weights[i]) / wLeft);
    const give =
      item.area <= 2600
        ? Math.min(remaining, Math.max(6000000, share * 3))
        : Math.min(remaining, 8000000);
    runSlice(item, give);
    finishItem(item);
    item.pass1Solved = item.solved;
  });
  // Pass 2: unsolved instances one at a time with a concentrated
  // proportional share of what remains (fresh solver each).
  const unsolved = items.filter((it) => !it.pass1Solved);
  unsolved.forEach((item, i) => {
    if (remaining <= 0) return;
    let wLeft = 0;
    for (let j = i; j < unsolved.length; j++) wLeft += Math.pow(unsolved[j].area, 1.25);
    const share = Math.floor((remaining * Math.pow(item.area, 1.25)) / wLeft);
    item.text = undefined;
    runSlice(item, Math.min(remaining, Math.max(share, 12000000)));
    finishItem(item);
  });

  for (const item of items) {
    try {
      writeFileSync(join(O, item.id, 'solution.txt'), item.text ?? emptyText(item.puzzle));
    } catch {
      // The fallback answer written at the start stands.
    }
  }
}

try {
  main();
} catch {
  // Never exit non-zero: fallback answers were written first.
}
