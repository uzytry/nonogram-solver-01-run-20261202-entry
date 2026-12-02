// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// CDCL search over the cells with an exact line propagator: each row/column
// is solved by forward/backward DP over a block automaton (bitset form),
// which enforces arc consistency on every line. DP deductions carry
// minimized explanations (a small set of assigned cells that already forces
// the deduction, found by a hitting-set search over placements), so CDCL
// conflict analysis learns compact nogoods across lines. VSIDS decisions,
// phase saving with target-phase rephasing, Luby restarts.
//
// Instances run smallest first under a deterministic work budget (counted
// DP/explanation/propagation steps, never the clock). Unsolved instances
// get further passes, including a portfolio variant that adds block-start
// variables with channeling clauses and decides block placements. Every
// instance always gets a format-valid answer; a solved grid is verified
// against all clues before it is accepted.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const EMPTY_RESULT = { forced: [] };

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

// Block automaton for one line, bitset form. State layout per block b:
// [S(b), T(b,1..c-1), U(b)], then S(k). Filled transition: s -> s+1 unless
// s is U(b) or S(k). Empty transition: S(b) -> S(b), U(b) -> S(b+1).
function buildLine(cells, clue) {
  const k = clue.length;
  let total = 1;
  for (const c of clue) total += c + 1;
  const words = Math.max(1, Math.ceil(total / 32));
  const sMask = new Uint32Array(words);
  const uMask = new Uint32Array(words);
  const fSrc = new Uint32Array(words);
  const accept = new Uint32Array(words);
  const setBit = (arr, i) => {
    arr[i >> 5] |= 1 << (i & 31);
  };
  let off = 0;
  const stateS = [];
  const stateU = [];
  for (let b = 0; b < k; b++) {
    setBit(sMask, off);
    setBit(uMask, off + clue[b]);
    stateS.push(off);
    stateU.push(off + clue[b]);
    off += clue[b] + 1;
  }
  setBit(sMask, off);
  setBit(accept, off);
  if (k > 0) setBit(accept, off - 1);
  for (let i = 0; i < total; i++) {
    const isU = (uMask[i >> 5] >> (i & 31)) & 1;
    if (!isU && i !== off) setBit(fSrc, i);
  }
  const transF = new Int16Array(total).fill(-1);
  const transE = new Int16Array(total).fill(-1);
  for (let s = 0; s < total; s++) {
    const isU = (uMask[s >> 5] >> (s & 31)) & 1;
    const isS = (sMask[s >> 5] >> (s & 31)) & 1;
    if (isS) transE[s] = s;
    if (isU) transE[s] = s + 1;
    if (!isU && s !== off) transF[s] = s + 1;
  }
  const acceptArr = new Uint8Array(total);
  for (let s = 0; s < total; s++) acceptArr[s] = (accept[s >> 5] >> (s & 31)) & 1;
  const n = cells.length;
  const F = new Uint32Array((n + 1) * 4);
  const B = new Uint32Array((n + 1) * 4);
  for (let w = 0; w < words; w++) B[n * 4 + w] = accept[w];
  F[0] = 1;
  return {
    cells, clue, n, words, sMask, uMask, fSrc, accept, total, F, B,
    prevVals: new Int8Array(n).fill(-1), hash: 0, cache: new Map(),
    lastResult: null, transF, transE, acceptArr, stateS, stateU,
    fillC: new Float64Array(n), emptyC: new Float64Array(n),
    completions: Infinity, bs: null, eB: null, lB: null,
  };
}

class Solver {
  constructor(puzzle, blockMode, decayFactor) {
    this.decayFactor = decayFactor ?? 1.0526;
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.N = this.W * this.H;
    const N = this.N;
    this.blockMode = blockMode;
    this.lines = [];
    for (let y = 0; y < this.H; y++) {
      const cells = new Int32Array(this.W);
      for (let x = 0; x < this.W; x++) cells[x] = y * this.W + x;
      this.lines.push(buildLine(cells, puzzle.rows[y]));
    }
    for (let x = 0; x < this.W; x++) {
      const cells = new Int32Array(this.H);
      for (let y = 0; y < this.H; y++) cells[y] = y * this.W + x;
      this.lines.push(buildLine(cells, puzzle.cols[x]));
    }
    let nextVar = N + 1;
    const initClauses = [];
    if (blockMode) {
      const lit = (v, neg) => (v << 1) | (neg ? 1 : 0);
      for (const line of this.lines) {
        const clue = line.clue;
        const n = line.n;
        const k = clue.length;
        const cells = line.cells;
        if (k === 0) {
          for (let p = 0; p < n; p++) initClauses.push([lit(cells[p] + 1, true)]);
          continue;
        }
        const eB = [];
        const lB = [];
        let acc = 0;
        for (let b = 0; b < k; b++) {
          eB[b] = acc;
          acc += clue[b] + 1;
        }
        acc = 0;
        for (let b = k - 1; b >= 0; b--) {
          lB[b] = n - acc - clue[b];
          acc += clue[b] + 1;
        }
        const bs = [];
        for (let b = 0; b < k; b++) {
          bs.push(new Map());
          for (let p = eB[b]; p <= lB[b]; p++) bs[b].set(p, nextVar++);
        }
        line.bs = bs;
        line.eB = eB;
        line.lB = lB;
        for (let b = 0; b < k; b++) {
          const vars = [...bs[b].values()];
          initClauses.push(vars.map((v) => lit(v, false)));
          for (let i = 0; i < vars.length; i++)
            for (let j = i + 1; j < vars.length; j++)
              initClauses.push([lit(vars[i], true), lit(vars[j], true)]);
        }
        for (let b = 0; b < k - 1; b++)
          for (const [p, vp] of bs[b])
            for (const [q, vq] of bs[b + 1])
              if (q < p + clue[b] + 1) initClauses.push([lit(vp, true), lit(vq, true)]);
        for (let p = 0; p < n; p++) {
          const cov = [];
          for (let b = 0; b < k; b++)
            for (let q = Math.max(eB[b], p - clue[b] + 1); q <= Math.min(lB[b], p); q++)
              cov.push(bs[b].get(q));
          initClauses.push([lit(cells[p] + 1, true), ...cov.map((v) => lit(v, false))]);
        }
        for (let b = 0; b < k; b++)
          for (const [q, v] of bs[b]) {
            for (let p = q; p < q + clue[b]; p++)
              initClauses.push([lit(v, true), lit(cells[p] + 1, false)]);
            if (q > 0) initClauses.push([lit(v, true), lit(cells[q - 1] + 1, true)]);
            if (q + clue[b] < n)
              initClauses.push([lit(v, true), lit(cells[q + clue[b]] + 1, true)]);
          }
      }
    }
    this.nVars = nextVar - 1;
    const NV = this.nVars;
    this.assign = new Int8Array(NV + 1);
    this.level = new Int32Array(NV + 1);
    this.phase = new Int8Array(NV + 1).fill(1);
    this.activity = new Float64Array(NV + 1);
    this.targetPhase = new Int8Array(NV + 1).fill(1);
    this.bestAssigned = 0;
    this.bestCells = 0;
    this.bestGrid = new Int8Array(N).fill(EMPTY);
    this.seen = new Uint8Array(NV + 1);
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.reasonClause = new Int32Array(NV + 1).fill(-1);
    this.reasonExpl = new Array(NV + 1).fill(null);
    this.clauses = [];
    this.clauseAct = [];
    this.deleted = [];
    this.watchers = [];
    for (let i = 0; i < 2 * (NV + 1); i++) this.watchers.push([]);
    this.varInc = 1;
    this.clauseInc = 1;
    this.conflicts = 0;
    this.decisions = 0;
    this.work = 0;
    this.assignedCells = 0;
    this.heap = [];
    this.heapPos = new Int32Array(NV + 1).fill(-1);
    const maxN = Math.max(this.W, this.H);
    let maxS = 0;
    for (const l of this.lines) maxS = Math.max(maxS, l.total);
    this.vals = new Int8Array(maxN);
    this.bwdS = new Uint32Array((maxN + 1) * 4);
    this.fwdC = new Float64Array((maxN + 1) * maxS);
    this.bwdC = new Float64Array((maxN + 1) * maxS);
    this.placement = new Int8Array(maxN);
    this.forcedScratch = new Int32Array(maxN * 2);
    this.ePos = new Int32Array(maxN);
    this.eVals = new Int8Array(maxN);
    this.eStamp = new Int32Array(maxN);
    this.eGen = 0;
    this.hashC = new Uint32Array(N * 2);
    let s = 0x9e3779b9;
    for (let i = 0; i < N * 2; i++) {
      s = (s + 0x9e3779b9) >>> 0;
      let z = s;
      z = Math.imul(z ^ (z >>> 16), 0x21f0aaad);
      z = Math.imul(z ^ (z >>> 15), 0x735a2d97);
      this.hashC[i] = (z ^ (z >>> 15)) >>> 0;
    }
    this.dirtyQueue = [];
    this.inDirty = new Uint8Array(this.lines.length).fill(1);
    for (let i = 0; i < this.lines.length; i++) this.dirtyQueue.push(i);
    for (let v = N + 1; v <= NV; v++) {
      this.phase[v] = -1;
      this.targetPhase[v] = -1;
    }
    for (let v = 1; v <= N; v++) this.heapInsert(v);
    for (const c of initClauses) this.addClause(c);
    // resumable search state
    this.lubyIdx = 1;
    this.conflictsAtRestart = 0;
    this.restartLimit = 100;
    this.lastReduce = 0;
    this.lastRephase = 0;
    this.rephaseCount = 0;
    this.solved = false;
  }

  litVal(lit) {
    const a = this.assign[lit >> 1];
    if (a === 0) return 0;
    return ((lit & 1) === 0) === (a === 1) ? 1 : -1;
  }

  markDirty(lid) {
    if (!this.inDirty[lid]) {
      this.inDirty[lid] = 1;
      this.dirtyQueue.push(lid);
    }
  }

  enqueue(lit, clauseId, expl, skipLine) {
    const v = lit >> 1;
    const val = (lit & 1) === 0 ? 1 : -1;
    const cur = this.assign[v];
    if (cur !== 0) return cur === val;
    this.assign[v] = val;
    this.level[v] = this.trailLim.length;
    this.reasonClause[v] = clauseId;
    this.reasonExpl[v] = expl;
    this.trail.push(lit);
    if (v <= this.N) {
      this.assignedCells++;
      const cell = v - 1;
      const y = (cell / this.W) | 0;
      const x = cell % this.W;
      const hc = this.hashC[cell * 2 + (val === 1 ? 0 : 1)];
      this.lines[y].hash ^= hc;
      this.lines[this.H + x].hash ^= hc;
      if (y !== skipLine) this.markDirty(y);
      const cl = this.H + x;
      if (cl !== skipLine) this.markDirty(cl);
    }
    return true;
  }

  addClause(lits) {
    const id = this.clauses.length;
    this.clauses.push(lits);
    this.clauseAct.push(0);
    this.deleted.push(0);
    if (lits.length === 1) {
      this.enqueue(lits[0], id, null, -1);
    } else {
      this.watchers[lits[0] ^ 1].push(id, lits[1]);
      this.watchers[lits[1] ^ 1].push(id, lits[0]);
    }
    return id;
  }

  unitPropagate() {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      this.work++;
      const ws = this.watchers[p];
      let i = 0;
      let j = 0;
      while (i < ws.length) {
        const cid = ws[i];
        const blocker = ws[i + 1];
        if (this.deleted[cid]) {
          i += 2;
          continue;
        }
        if (this.litVal(blocker) === 1) {
          ws[j] = cid;
          ws[j + 1] = blocker;
          j += 2;
          i += 2;
          continue;
        }
        const clause = this.clauses[cid];
        if (clause[0] === (p ^ 1)) {
          clause[0] = clause[1];
          clause[1] = p ^ 1;
        }
        const first = clause[0];
        if (this.litVal(first) === 1) {
          ws[j] = cid;
          ws[j + 1] = first;
          j += 2;
          i += 2;
          continue;
        }
        let found = false;
        for (let k = 2; k < clause.length; k++) {
          if (this.litVal(clause[k]) !== -1) {
            const t = clause[1];
            clause[1] = clause[k];
            clause[k] = t;
            this.watchers[clause[1] ^ 1].push(cid, first);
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
        if (this.litVal(first) === -1) {
          while (i < ws.length) {
            ws[j] = ws[i];
            ws[j + 1] = ws[i + 1];
            j += 2;
            i += 2;
          }
          ws.length = j;
          return clause;
        }
        if (!this.enqueue(first, cid, null, -1)) {
          while (i < ws.length) {
            ws[j] = ws[i];
            ws[j + 1] = ws[i + 1];
            j += 2;
            i += 2;
          }
          ws.length = j;
          return clause;
        }
      }
      ws.length = j;
    }
    return null;
  }

  // Recompute F from lo (F[lo] valid) and B from hi (B[hi+1] valid).
  dpUpdate(line, lo, hi) {
    const { n, words, sMask, uMask, fSrc } = line;
    const vals = this.vals;
    const F = line.F;
    const B = line.B;
    if (lo === 0) {
      F[0] = 1;
      for (let w = 1; w < words; w++) F[w] = 0;
    }
    for (let p = lo; p < n; p++) {
      const v = vals[p];
      const base = p * 4;
      const nb = (p + 1) * 4;
      for (let w = 0; w < words; w++) F[nb + w] = 0;
      if (v !== FILLED) {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w];
          const shifted = ((cur & uMask[w]) << 1) | carry;
          carry = (cur & uMask[w]) >>> 31;
          F[nb + w] |= (cur & sMask[w]) | shifted;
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
      const base = p * 4;
      const nb = (p + 1) * 4;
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
    return (B[0] & 1) !== 0;
  }

  dpLine(lid) {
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
    const pv = line.prevVals;
    for (let p = 0; p < n; p++)
      if (pv[p] !== vals[p]) {
        if (p < lo) lo = p;
        hi = p;
      }
    if (hi < 0) {
      this.work += 1;
      return line.lastResult;
    }
    // work units are roughly microseconds of solver time
    const entry = line.cache.get(line.hash);
    if (entry) {
      let same = true;
      const ev = entry.vals;
      for (let p = 0; p < n; p++)
        if (ev[p] !== vals[p]) {
          same = false;
          break;
        }
      if (same) {
        this.work += 1;
        return entry.result;
      }
    }
    this.work += 15;
    const consistent = this.dpUpdate(line, lo, hi);
    pv.set(vals.subarray(0, n));
    let result;
    if (!consistent) {
      const assigned = [];
      for (let p = 0; p < n; p++) if (vals[p] !== UNKNOWN) assigned.push(p);
      result = { conflict: { lid, assigned, forcedPos: -1, forcedVal: 0, lits: null } };
    } else {
      const F = line.F;
      const B = line.B;
      const forcedPos = this.forcedScratch;
      let nf = 0;
      let bad = false;
      for (let p = 0; p < n; p++) {
        if (vals[p] !== UNKNOWN) continue;
        const base = p * 4;
        const nb = (p + 1) * 4;
        let canF = false;
        let canE = false;
        {
          let carry = 0;
          for (let w = 0; w < words; w++) {
            const cur = F[base + w] & fSrc[w];
            const t = ((cur << 1) | carry) & B[nb + w];
            carry = cur >>> 31;
            if (t) {
              canF = true;
              break;
            }
          }
        }
        {
          let carry = 0;
          for (let w = 0; w < words; w++) {
            const cur = F[base + w];
            const t = ((cur & sMask[w]) | (((cur & uMask[w]) << 1) | carry)) & B[nb + w];
            carry = (cur & uMask[w]) >>> 31;
            if (t) {
              canE = true;
              break;
            }
          }
        }
        if (!canF && !canE) {
          bad = true;
          break;
        }
        if (canF && !canE) {
          forcedPos[nf++] = p;
          forcedPos[nf++] = FILLED;
        } else if (canE && !canF) {
          forcedPos[nf++] = p;
          forcedPos[nf++] = EMPTY;
        }
      }
      if (bad) {
        const assigned = [];
        for (let p = 0; p < n; p++) if (vals[p] !== UNKNOWN) assigned.push(p);
        result = { conflict: { lid, assigned, forcedPos: -1, forcedVal: 0, lits: null } };
      } else if (nf === 0) {
        result = EMPTY_RESULT;
      } else {
        const assigned = [];
        for (let p = 0; p < n; p++) if (vals[p] !== UNKNOWN) assigned.push(p);
        const forced = [];
        for (let i = 0; i < nf; i += 2) {
          const p = forcedPos[i];
          const v = forcedPos[i + 1];
          forced.push(cells[p], v, { lid, assigned, forcedPos: p, forcedVal: v, lits: null });
        }
        result = { forced };
      }
    }
    line.lastResult = result;
    if (line.cache.size > 1024) line.cache.clear();
    line.cache.set(line.hash, { vals: Int8Array.from(vals.subarray(0, n)), result });
    return result;
  }

  bwdUpdate(line, fromP) {
    const { words, sMask, uMask, fSrc } = line;
    const vals = this.vals;
    const B = this.bwdS;
    for (let p = fromP; p >= 0; p--) {
      const v = vals[p];
      const base = p * 4;
      const nb = (p + 1) * 4;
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

  // Minimized explanation literals for a DP deduction or line conflict:
  // greedily collect assigned cells that block every placement avoiding
  // the deduction, until none is left.
  explainLits(expl) {
    if (expl.lits) return expl.lits;
    this.work += 30;
    const line = this.lines[expl.lid];
    const { n, words, accept } = line;
    const vals = this.vals;
    const B = this.bwdS;
    const opposite =
      expl.forcedPos >= 0 ? (expl.forcedVal === FILLED ? EMPTY : FILLED) : -1;
    vals.fill(UNKNOWN, 0, n);
    if (expl.forcedPos >= 0) vals[expl.forcedPos] = opposite;
    for (let w = 0; w < words; w++) B[n * 4 + w] = accept[w];
    this.bwdUpdate(line, n - 1);
    let eCount = 0;
    const gen = ++this.eGen;
    const placement = this.placement;
    for (;;) {
      if ((B[0] & 1) === 0) break;
      let s = 0;
      for (let p = 0; p < n; p++) {
        const v = vals[p];
        const nb = (p + 1) * 4;
        const isU = (line.uMask[s >> 5] >> (s & 31)) & 1;
        const isSk = s === line.total - 1;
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
      for (const p of expl.assigned) {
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
        for (const p of expl.assigned) {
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
    if (expl.forcedPos >= 0) {
      const cell = line.cells[expl.forcedPos];
      lits.push(((cell + 1) << 1) | (expl.forcedVal === FILLED ? 0 : 1));
    }
    for (let i = 0; i < eCount; i++) {
      const cell = line.cells[this.ePos[i]];
      lits.push(((cell + 1) << 1) | (this.eVals[i] === FILLED ? 1 : 0));
    }
    expl.lits = lits;
    return lits;
  }

  dpPropagate() {
    while (this.dirtyQueue.length > 0) {
      const lid = this.dirtyQueue.pop();
      this.inDirty[lid] = 0;
      const r = this.dpLine(lid);
      if (r.conflict) return r.conflict;
      const forced = r.forced;
      for (let i = 0; i < forced.length; i += 3) {
        const cell = forced[i];
        const val = forced[i + 1];
        const expl = forced[i + 2];
        const lit = ((cell + 1) << 1) | (val === FILLED ? 0 : 1);
        if (!this.enqueue(lit, -1, expl, lid)) {
          return {
            lid,
            assigned: [...expl.assigned, expl.forcedPos],
            forcedPos: -1,
            forcedVal: 0,
            lits: null,
          };
        }
      }
    }
    return null;
  }

  propagate() {
    for (;;) {
      const confl = this.unitPropagate();
      if (confl) return confl;
      const dconfl = this.dpPropagate();
      if (dconfl) return this.explainLits(dconfl);
      if (this.qhead >= this.trail.length && this.dirtyQueue.length === 0) return null;
    }
  }

  bumpVar(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    this.heapUpdate(v);
  }

  bumpClause(cid) {
    this.clauseAct[cid] += this.clauseInc;
    if (this.clauseAct[cid] > 1e20) {
      for (let i = 0; i < this.clauses.length; i++) this.clauseAct[i] *= 1e-20;
      this.clauseInc *= 1e-20;
    }
  }

  analyze(conflLits) {
    const learnt = [0];
    let idx = this.trail.length - 1;
    let pathC = 0;
    let p = -1;
    const dl = this.trailLim.length;
    let curLits = conflLits;
    do {
      for (let j = p === -1 ? 0 : 1; j < curLits.length; j++) {
        const q = curLits[j];
        const v = q >> 1;
        if (!this.seen[v] && this.level[v] > 0) {
          this.bumpVar(v);
          this.seen[v] = 1;
          if (this.level[v] >= dl) pathC++;
          else learnt.push(q);
        }
      }
      while (idx >= 0 && !this.seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      this.seen[p >> 1] = 0;
      pathC--;
      const v = p >> 1;
      if (this.reasonExpl[v]) curLits = this.explainLits(this.reasonExpl[v]);
      else if (this.reasonClause[v] >= 0) {
        this.bumpClause(this.reasonClause[v]);
        curLits = this.clauses[this.reasonClause[v]];
      } else curLits = [];
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    for (let i = 1; i < learnt.length; i++) this.seen[learnt[i] >> 1] = 0;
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
    return { learnt, btLevel };
  }

  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      const val = this.assign[v];
      this.phase[v] = val;
      this.assign[v] = 0;
      this.reasonClause[v] = -1;
      this.reasonExpl[v] = null;
      if (v <= this.N) this.heapInsert(v);
      if (v <= this.N) {
        this.assignedCells--;
        const cell = v - 1;
        const y = (cell / this.W) | 0;
        const x = cell % this.W;
        const hc = this.hashC[cell * 2 + (val === 1 ? 0 : 1)];
        this.lines[y].hash ^= hc;
        this.lines[this.H + x].hash ^= hc;
        this.markDirty(y);
        this.markDirty(this.H + x);
      }
    }
    this.trail.length = target;
    this.qhead = target;
    this.trailLim.length = level;
  }

  heapInsert(v) {
    if (this.heapPos[v] >= 0) return;
    let i = this.heap.length;
    this.heap.push(v);
    this.heapPos[v] = i;
    this.heapUp(i);
  }

  heapUp(i) {
    const v = this.heap[i];
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (this.activity[this.heap[par]] >= this.activity[v]) break;
      this.heap[i] = this.heap[par];
      this.heapPos[this.heap[i]] = i;
      i = par;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }

  heapDown(i) {
    const v = this.heap[i];
    const n = this.heap.length;
    for (;;) {
      const l = 2 * i + 1;
      const r = l + 1;
      let best = i;
      if (l < n && this.activity[this.heap[l]] > this.activity[this.heap[best]]) best = l;
      if (r < n && this.activity[this.heap[r]] > this.activity[this.heap[best]]) best = r;
      if (best === i) break;
      this.heap[i] = this.heap[best];
      this.heapPos[this.heap[i]] = i;
      i = best;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }

  heapUpdate(v) {
    const i = this.heapPos[v];
    if (i >= 0) this.heapUp(i);
  }

  pickVar() {
    while (this.heap.length > 0) {
      const v = this.heap[0];
      const last = this.heap.pop();
      if (this.heap.length > 0) {
        this.heap[0] = last;
        this.heapPos[last] = 0;
        this.heapDown(0);
      }
      this.heapPos[v] = -1;
      if (this.assign[v] === 0) return v;
    }
    return 0;
  }

  lineCounts(line) {
    this.work += 25;
    const { n, total: S, transF, transE, acceptArr } = line;
    const vals = this.vals;
    for (let p = 0; p < n; p++) {
      const a = this.assign[line.cells[p] + 1];
      vals[p] = a === 1 ? FILLED : a === -1 ? EMPTY : UNKNOWN;
    }
    const fC = this.fwdC;
    const bC = this.bwdC;
    fC.fill(0, 0, (n + 1) * S);
    bC.fill(0, 0, (n + 1) * S);
    fC[0] = 1;
    for (let p = 0; p < n; p++) {
      const v = vals[p];
      const base = p * S;
      const nb = (p + 1) * S;
      for (let s = 0; s < S; s++) {
        const c = fC[base + s];
        if (!c) continue;
        if (v !== FILLED && transE[s] >= 0)
          fC[nb + transE[s]] = Math.min(1e15, fC[nb + transE[s]] + c);
        if (v !== EMPTY && transF[s] >= 0)
          fC[nb + transF[s]] = Math.min(1e15, fC[nb + transF[s]] + c);
      }
    }
    for (let s = 0; s < S; s++) bC[n * S + s] = acceptArr[s] ? 1 : 0;
    for (let p = n - 1; p >= 0; p--) {
      const v = vals[p];
      const base = p * S;
      const nb = (p + 1) * S;
      for (let s = 0; s < S; s++) {
        let c = 0;
        if (v !== FILLED && transE[s] >= 0) c += bC[nb + transE[s]];
        if (v !== EMPTY && transF[s] >= 0) c += bC[nb + transF[s]];
        bC[base + s] = Math.min(1e15, c);
      }
    }
    line.completions = bC[0];
    for (let p = 0; p < n; p++) {
      const base = p * S;
      const nb = (p + 1) * S;
      let f = 0;
      let e = 0;
      for (let s = 0; s < S; s++) {
        const c = fC[base + s];
        if (!c) continue;
        if (transF[s] >= 0) f += c * bC[nb + transF[s]];
        if (transE[s] >= 0) e += c * bC[nb + transE[s]];
      }
      line.fillC[p] = f;
      line.emptyC[p] = e;
    }
  }

  lineFreeCount(line) {
    const { n, words, sMask, uMask, fSrc } = line;
    const F = line.F;
    const B = line.B;
    let free = 0;
    let unknowns = 0;
    for (let p = 0; p < n; p++) {
      if (this.assign[line.cells[p] + 1] !== 0) continue;
      unknowns++;
      const base = p * 4;
      const nb = (p + 1) * 4;
      let canF = false;
      let canE = false;
      {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w] & fSrc[w];
          const t = ((cur << 1) | carry) & B[nb + w];
          carry = cur >>> 31;
          if (t) {
            canF = true;
            break;
          }
        }
      }
      {
        let carry = 0;
        for (let w = 0; w < words; w++) {
          const cur = F[base + w];
          const t = ((cur & sMask[w]) | (((cur & uMask[w]) << 1) | carry)) & B[nb + w];
          carry = (cur & uMask[w]) >>> 31;
          if (t) {
            canE = true;
            break;
          }
        }
      }
      if (canF && canE) free++;
    }
    return { free, unknowns };
  }

  // Block-placement decision: the block with the fewest possible starts,
  // its start scored by perpendicular completion counts.
  pickBlockDecision() {
    this.work += 50;
    const cand = [];
    for (let lid = 0; lid < this.lines.length; lid++) {
      const line = this.lines[lid];
      if (!line.bs) continue;
      const { free, unknowns } = this.lineFreeCount(line);
      if (unknowns > 0) cand.push([free, lid]);
    }
    if (cand.length === 0) return null;
    cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    const options = [];
    const top = Math.min(3, cand.length);
    for (let i = 0; i < top; i++) {
      const lid = cand[i][1];
      const line = this.lines[lid];
      this.lineCounts(line);
      const S = line.total;
      const fC = this.fwdC;
      const bC = this.bwdC;
      const vals = this.vals;
      for (let b = 0; b < line.clue.length; b++) {
        const c = line.clue[b];
        const sS = line.stateS[b];
        const sU = line.stateU[b];
        const starts = [];
        for (let p = line.eB[b]; p <= line.lB[b]; p++) {
          if (fC[p * S + sS] <= 0) continue;
          if (bC[(p + c) * S + sU] <= 0) continue;
          let ok = true;
          for (let q = p; q < p + c; q++)
            if (vals[q] === EMPTY) {
              ok = false;
              break;
            }
          if (!ok) continue;
          if (this.assign[line.bs[b].get(p)] === -1) continue;
          starts.push(p);
        }
        if (starts.length > 0) options.push([starts.length, line.completions, lid, b, starts]);
      }
    }
    if (options.length === 0) return null;
    options.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2] || a[3] - b[3]);
    for (const [, , lid, b, starts] of options) {
      const line = this.lines[lid];
      const c = line.clue[b];
      let placed = false;
      for (const p of starts)
        if (this.assign[line.bs[b].get(p)] === 1) {
          placed = true;
          break;
        }
      if (placed) continue;
      const isRow = lid < this.H;
      const perpCache = new Map();
      const perpCounts = (q) => {
        const plid = isRow ? this.H + q : q;
        if (!perpCache.has(plid)) {
          this.lineCounts(this.lines[plid]);
          perpCache.set(plid, this.lines[plid]);
        }
        return perpCache.get(plid);
      };
      let bestP = -1;
      let bestScore = -Infinity;
      for (const p of starts) {
        let score = 0;
        for (let q = p - 1; q <= p + c; q++) {
          if (q < 0 || q >= line.n) continue;
          const perpLine = perpCounts(q);
          const perpPos = isRow ? lid : lid - this.H;
          const wantFilled = q >= p && q < p + c;
          const fc = perpLine.fillC[perpPos];
          const ec = perpLine.emptyC[perpPos];
          score += Math.log((wantFilled ? fc : ec) + 1);
        }
        if (score > bestScore) {
          bestScore = score;
          bestP = p;
        }
      }
      return line.bs[b].get(bestP) << 1;
    }
    return null;
  }

  reduceDB() {
    const ids = [];
    for (let i = 0; i < this.clauses.length; i++)
      if (!this.deleted[i] && this.clauses[i].length > 2) ids.push(i);
    ids.sort((a, b) => this.clauseAct[a] - this.clauseAct[b]);
    const remove = Math.floor(ids.length / 2);
    for (let i = 0; i < remove; i++) this.deleted[ids[i]] = 1;
  }

  luby(i) {
    let k = 1;
    while ((1 << k) - 1 < i) k++;
    if (i === (1 << k) - 1) return 1 << (k - 1);
    return this.luby(i - (1 << (k - 1)) + 1);
  }

  // Run until solved or this.work reaches workCap. Resumable.
  solve(workCap) {
    if (this.solved) return true;
    for (;;) {
      const confl = this.propagate();
      if (confl) {
        this.conflicts++;
        if (this.trailLim.length === 0) return false;
        const { learnt, btLevel } = this.analyze(confl);
        this.cancelUntil(btLevel);
        const cid = this.addClause(learnt);
        if (learnt.length > 1) this.enqueue(learnt[0], cid, null, -1);
        this.varInc *= this.decayFactor;
        this.clauseInc *= this.decayFactor;
        if (this.conflicts - this.conflictsAtRestart >= this.restartLimit) {
          this.cancelUntil(0);
          this.conflictsAtRestart = this.conflicts;
          this.lubyIdx++;
          this.restartLimit = 100 * this.luby(this.lubyIdx);
          if (this.conflicts - this.lastRephase >= 4000) {
            this.lastRephase = this.conflicts;
            this.rephaseCount++;
            if (this.rephaseCount % 3 === 1) {
              this.phase.set(this.targetPhase);
            } else if (this.rephaseCount % 3 === 2) {
              for (let v = 1; v <= this.nVars; v++) this.phase[v] = -this.targetPhase[v];
            } else {
              this.phase.fill(1);
              for (let v = this.N + 1; v <= this.nVars; v++) this.phase[v] = -1;
            }
          }
        }
        if (this.conflicts - this.lastReduce >= 2000) {
          this.reduceDB();
          this.lastReduce = this.conflicts;
        }
        if (this.work >= workCap) return false;
      } else {
        if (this.trail.length > this.bestAssigned) {
          this.bestAssigned = this.trail.length;
          for (let v = 1; v <= this.nVars; v++)
            if (this.assign[v] !== 0) this.targetPhase[v] = this.assign[v];
        }
        if (this.assignedCells > this.bestCells) {
          this.bestCells = this.assignedCells;
          for (let c = 0; c < this.N; c++)
            this.bestGrid[c] = this.assign[c + 1] === 1 ? FILLED : EMPTY;
        }
        if (this.assignedCells === this.N) {
          this.solved = true;
          return true;
        }
        this.decisions++;
        this.trailLim.push(this.trail.length);
        let decided = false;
        if (this.blockMode) {
          const dec = this.pickBlockDecision();
          if (dec !== null) {
            this.enqueue(dec, -1, null, -1);
            decided = true;
          }
        }
        if (!decided) {
          const v = this.pickVar();
          if (v === 0) {
            this.solved = true;
            return true;
          }
          this.enqueue((v << 1) | (this.phase[v] === 1 ? 0 : 1), -1, null, -1);
        }
        if (this.work >= workCap) return false;
      }
    }
  }

  gridOut() {
    if (this.solved) {
      const g = new Int8Array(this.N);
      for (let i = 0; i < this.N; i++) g[i] = this.assign[i + 1] === 1 ? FILLED : EMPTY;
      return g;
    }
    return this.bestGrid;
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

function gridText(puzzle, grid) {
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++)
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const items = ids.map((id) => {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, puzzle, area: puzzle.width * puzzle.height, solver: null, blockSolver: null, solved: false };
});
items.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));

const TOTAL_WORK = 19000000;
let workUsed = 0;
const runSolver = (item, solver, cap) => {
  const before = solver.work;
  const ok = solver.solve(before + cap);
  workUsed += solver.work - before;
  if (ok && verifyGrid(item.puzzle, solver.gridOut())) item.solved = true;
  else if (ok) solver.solved = false;
  return item.solved;
};

// Pass 1: cell solver, modest caps, smallest first.
for (const item of items) {
  if (workUsed >= TOTAL_WORK) break;
  item.solver = new Solver(item.puzzle, false);
  const cap1 = item.area <= 2500 ? 300000 + item.area * 2600 : 500000 + item.area * 300;
  runSolver(item, item.solver, Math.min(TOTAL_WORK - workUsed, cap1));
}
// Pass 2: continue cell solvers on unsolved instances.
{
  const unsolved = items.filter((it) => !it.solved && it.solver);
  if (unsolved.length > 0 && workUsed < TOTAL_WORK) {
    const share = Math.floor(((TOTAL_WORK - workUsed) * 0.4) / unsolved.length);
    for (const item of unsolved) {
      if (workUsed >= TOTAL_WORK) break;
      runSolver(item, item.solver, Math.min(TOTAL_WORK - workUsed, share));
    }
  }
}
// Pass 3: block-decision portfolio on still-unsolved instances.
{
  const unsolved = items.filter((it) => !it.solved);
  if (unsolved.length > 0 && workUsed < TOTAL_WORK) {
    const share = Math.floor(((TOTAL_WORK - workUsed) * 0.5) / unsolved.length);
    for (const item of unsolved) {
      if (workUsed >= TOTAL_WORK) break;
      item.blockSolver = new Solver(item.puzzle, true);
      runSolver(item, item.blockSolver, Math.min(TOTAL_WORK - workUsed, share));
    }
  }
}
// Pass 4: fresh cell solvers with slower VSIDS decay (portfolio diversity).
{
  const unsolved = items.filter((it) => !it.solved);
  if (unsolved.length > 0 && workUsed < TOTAL_WORK) {
    const share = Math.floor((TOTAL_WORK - workUsed) / unsolved.length);
    for (const item of unsolved) {
      if (workUsed >= TOTAL_WORK) break;
      item.altSolver = new Solver(item.puzzle, false, 1.010101);
      runSolver(item, item.altSolver, Math.min(TOTAL_WORK - workUsed, share));
    }
  }
}
// Pass 5: any leftover work continues the original cell solvers.
{
  const unsolved = items.filter((it) => !it.solved && it.solver);
  if (unsolved.length > 0 && workUsed < TOTAL_WORK) {
    const share = Math.floor((TOTAL_WORK - workUsed) / unsolved.length);
    for (const item of unsolved) {
      if (workUsed >= TOTAL_WORK) break;
      runSolver(item, item.solver, Math.min(TOTAL_WORK - workUsed, share));
    }
  }
}

for (const item of items) {
  let grid;
  if (item.solved && item.solver && item.solver.solved) grid = item.solver.gridOut();
  else if (item.solved && item.blockSolver && item.blockSolver.solved) grid = item.blockSolver.gridOut();
  else if (item.solved && item.altSolver && item.altSolver.solved) grid = item.altSolver.gridOut();
  else if (item.solver) grid = item.solver.gridOut();
  else grid = new Int8Array(item.area).fill(EMPTY);
  mkdirSync(join(O, item.id), { recursive: true });
  writeFileSync(join(O, item.id, 'solution.txt'), gridText(item.puzzle, grid));
}
