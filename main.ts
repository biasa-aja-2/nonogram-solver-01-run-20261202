// Nonogram solver: exact line solving (DP over placements) to a fixed point,
// full probing (trial both values of every unknown cell; a contradiction on
// one side forces the other) to a fixed point, then depth-first backtracking
// with light probing at each node. Fully deterministic: fixed orders, no
// clock, no randomness; the search is bounded by deterministic node/trial
// budgets, so two runs on the same set agree byte for byte.
//
// Usage (as the grader runs it): node main.ts
//   reads  /input/<id>/puzzle.txt  (or $MAKEFUN_INPUT_DIR)
//   writes /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR)
// Local test: MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic search budgets. A node is one DFS branch; a trial is one
// probe of a single cell value. The caps only bite on pathological puzzles.
// Calibrated so a whole set stays well inside the 60 s wall on this machine
// (a trial costs ~0.1 ms, a DFS node ~1-2 ms on the big puzzles).
const MAX_NODES_PER_PUZZLE = 4000;
const MAX_TRIALS_PER_PUZZLE = 120000;
const MAX_NODES_PER_SET = 12000;
const MAX_TRIALS_PER_SET = 250000;
// Puzzles up to this many cells get full probing to a fixed point; larger
// ones get one probe round and cheap DFS only (probing barely bites there).
const FULL_PROBE_MAX_CELLS = 2500;

class Solver {
  constructor(width, height, rows, cols) {
    this.w = width;
    this.h = height;
    this.rows = rows;
    this.cols = cols;
    this.n = width * height;
    this.grid = new Int8Array(this.n);
    this.rowUnknown = new Int16Array(height).fill(width);
    this.colUnknown = new Int16Array(width).fill(height);
    this.nodes = 0;
    this.trials = 0;
    this.nodeCap = MAX_NODES_PER_PUZZLE;
    this.trialCap = MAX_TRIALS_PER_PUZZLE;
    this.aborted = false;
    let maxK = 0;
    let maxC = 0;
    for (const c of [...rows, ...cols]) {
      if (c.length > maxK) maxK = c.length;
      for (const v of c) if (v > maxC) maxC = v;
    }
    this.maxK = maxK;
    this.maxC = maxC;
    this.maxLen = Math.max(width, height);
    this.stateCount = (maxK + 1) * (maxC + 1);
    this.fwd = new Uint8Array((this.maxLen + 1) * this.stateCount);
    this.bwd = new Uint8Array((this.maxLen + 1) * this.stateCount);
    // Reused scratch (propagate/trial never nest, so one set per solver is safe).
    this._rowIn = new Uint8Array(height);
    this._colIn = new Uint8Array(width);
    this._rowCells = new Array(width);
    this._colCells = new Array(height);
    this._changed = [];
    this._rowStack = [];
    this._colStack = [];
  }

  setCell(idx, value) {
    if (this.grid[idx] !== UNKNOWN) return false;
    this.grid[idx] = value;
    this.rowUnknown[(idx / this.w) | 0]--;
    this.colUnknown[idx % this.w]--;
    return true;
  }

  saveState() {
    return {
      grid: this.grid.slice(),
      rowU: this.rowUnknown.slice(),
      colU: this.colUnknown.slice(),
    };
  }

  restoreState(s) {
    this.grid.set(s.grid);
    this.rowUnknown.set(s.rowU);
    this.colUnknown.set(s.colU);
  }

  unknowns() {
    let u = 0;
    for (let i = 0; i < this.n; i++) if (this.grid[i] === UNKNOWN) u++;
    return u;
  }

  // Solve one line exactly. `cells` is an array of grid indices (row or column),
  // `clues` the block lengths. Returns 0 ok, 1 contradiction. `changed` collects
  // indices whose value this call fixed (caller uses them to wake cross lines).
  lineSolve(cells, clues, changed) {
    const n = cells.length;
    const k = clues.length;
    const C = this.maxC;
    const S = this.stateCount;
    const fwd = this.fwd;
    const bwd = this.bwd;
    if (k === 0) {
      for (let i = 0; i < n; i++) {
        const idx = cells[i];
        const g = this.grid[idx];
        if (g === FILLED) return 1;
        if (g === UNKNOWN) {
          this.setCell(idx, EMPTY);
          changed.push(idx);
        }
      }
      return 0;
    }
    const stride = C + 1;
    fwd.fill(0, 0, (n + 1) * S);
    fwd[0] = 1;
    for (let i = 0; i < n; i++) {
      const g = this.grid[cells[i]];
      const canEmpty = g !== FILLED;
      const canFill = g !== EMPTY;
      const base = i * S;
      const next = (i + 1) * S;
      for (let j = 0; j <= k; j++) {
        const cj = j < k ? clues[j] : 0;
        const rowBase = base + j * stride;
        const nextBase = next + j * stride;
        for (let r = 0; r <= cj; r++) {
          if (!fwd[rowBase + r]) continue;
          if (canEmpty) {
            if (r === 0) {
              fwd[nextBase] = 1;
            } else if (r === cj) {
              fwd[next + (j + 1) * stride] = 1;
            }
          }
          if (canFill && j < k && r < cj) {
            fwd[nextBase + r + 1] = 1;
          }
        }
      }
    }
    const accBase = n * S;
    let anyAccept = false;
    for (let s = 0; s < S; s++) {
      const j = (s / stride) | 0;
      const r = s % stride;
      const ok = (j === k && r === 0) || (j === k - 1 && r === clues[k - 1]);
      bwd[accBase + s] = ok && fwd[accBase + s] ? 1 : 0;
      if (bwd[accBase + s]) anyAccept = true;
    }
    if (!anyAccept) return 1;
    for (let i = n - 1; i >= 0; i--) {
      const g = this.grid[cells[i]];
      const canEmpty = g !== FILLED;
      const canFill = g !== EMPTY;
      const base = i * S;
      const next = (i + 1) * S;
      for (let j = 0; j <= k; j++) {
        const cj = j < k ? clues[j] : 0;
        const rowBase = base + j * stride;
        const nextBase = next + j * stride;
        for (let r = 0; r <= cj; r++) {
          let ok = 0;
          if (canEmpty) {
            if (r === 0) {
              if (bwd[nextBase]) ok = 1;
            } else if (r === cj) {
              if (bwd[next + (j + 1) * stride]) ok = 1;
            }
          }
          if (!ok && canFill && j < k && r < cj) {
            if (bwd[nextBase + r + 1]) ok = 1;
          }
          bwd[rowBase + r] = ok;
        }
      }
    }
    if (!bwd[0]) return 1;
    for (let i = 0; i < n; i++) {
      const idx = cells[i];
      if (this.grid[idx] !== UNKNOWN) continue;
      const base = i * S;
      const next = (i + 1) * S;
      let canFill = false;
      let canEmpty = false;
      for (let j = 0; j <= k && !(canFill && canEmpty); j++) {
        const cj = j < k ? clues[j] : 0;
        const rowBase = base + j * stride;
        const nextBase = next + j * stride;
        for (let r = 0; r <= cj; r++) {
          if (!fwd[rowBase + r]) continue;
          if (!canEmpty) {
            if (r === 0) {
              if (bwd[nextBase]) canEmpty = true;
            } else if (r === cj) {
              if (bwd[next + (j + 1) * stride]) canEmpty = true;
            }
          }
          if (!canFill && j < k && r < cj) {
            if (bwd[nextBase + r + 1]) canFill = true;
          }
          if (canFill && canEmpty) break;
        }
      }
      if (!canFill && !canEmpty) return 1;
      if (canFill && !canEmpty) {
        this.setCell(idx, FILLED);
        changed.push(idx);
      } else if (!canFill && canEmpty) {
        this.setCell(idx, EMPTY);
        changed.push(idx);
      }
    }
    return 0;
  }

  // Propagate from the given dirty rows/cols until a fixed point.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(seedRows, seedCols) {
    const w = this.w;
    const h = this.h;
    const rowStack = this._rowStack;
    const colStack = this._colStack;
    const rowIn = this._rowIn;
    const colIn = this._colIn;
    const changed = this._changed;
    const rowCells = this._rowCells;
    const colCells = this._colCells;
    rowStack.length = 0;
    colStack.length = 0;
    rowIn.fill(0);
    colIn.fill(0);
    for (const y of seedRows) {
      if (!rowIn[y]) {
        rowIn[y] = 1;
        rowStack.push(y);
      }
    }
    for (const x of seedCols) {
      if (!colIn[x]) {
        colIn[x] = 1;
        colStack.push(x);
      }
    }
    while (rowStack.length > 0 || colStack.length > 0) {
      while (rowStack.length > 0) {
        const y = rowStack.pop();
        rowIn[y] = 0;
        for (let x = 0; x < w; x++) rowCells[x] = y * w + x;
        changed.length = 0;
        if (this.lineSolve(rowCells, this.rows[y], changed) === 1) return 'contradiction';
        for (const idx of changed) {
          const x = idx % w;
          if (!colIn[x]) {
            colIn[x] = 1;
            colStack.push(x);
          }
        }
      }
      while (colStack.length > 0) {
        const x = colStack.pop();
        colIn[x] = 0;
        for (let y = 0; y < h; y++) colCells[y] = y * w + x;
        changed.length = 0;
        if (this.lineSolve(colCells, this.cols[x], changed) === 1) return 'contradiction';
        for (const idx of changed) {
          const y = (idx / w) | 0;
          if (!rowIn[y]) {
            rowIn[y] = 1;
            rowStack.push(y);
          }
        }
      }
    }
    return this.unknowns() === 0 ? 'solved' : 'stuck';
  }

  // The line (row or column) with the fewest unknowns. Returns
  // { isRow, index, cells: [grid indices of its unknown cells] } or null.
  mostConstrainedLine() {
    let bestCount = Infinity;
    let bestIsRow = true;
    let bestIndex = -1;
    for (let y = 0; y < this.h; y++) {
      const c = this.rowUnknown[y];
      if (c > 0 && c < bestCount) {
        bestCount = c;
        bestIndex = y;
        bestIsRow = true;
        if (c === 1) break;
      }
    }
    for (let x = 0; x < this.w; x++) {
      const c = this.colUnknown[x];
      if (c > 0 && c < bestCount) {
        bestCount = c;
        bestIndex = x;
        bestIsRow = false;
        if (c === 1) break;
      }
    }
    if (bestIndex < 0) return null;
    const cells = [];
    if (bestIsRow) {
      const base = bestIndex * this.w;
      for (let x = 0; x < this.w; x++) {
        if (this.grid[base + x] === UNKNOWN) cells.push(base + x);
      }
    } else {
      for (let y = 0; y < this.h; y++) {
        const idx = y * this.w + bestIndex;
        if (this.grid[idx] === UNKNOWN) cells.push(idx);
      }
    }
    return { isRow: bestIsRow, index: bestIndex, cells };
  }

  // Trial: set `cell` to `value`, propagate from its row+column.
  // Returns { status, fixed } where fixed counts the cells propagation fixed.
  // Restores this solver's state before returning.
  trial(cell, value, wantFixed) {
    this.trials++;
    const saved = this.saveState();
    const y = (cell / this.w) | 0;
    const x = cell % this.w;
    this.setCell(cell, value);
    const status = this.propagate([y], [x]);
    let fixed = 0;
    if (wantFixed && status !== 'contradiction') {
      for (let i = 0; i < this.n; i++) {
        if (saved.grid[i] === UNKNOWN && this.grid[i] !== UNKNOWN) fixed++;
      }
    }
    this.restoreState(saved);
    return { status, fixed };
  }

  // Probe a set of cells (both values each). Forced assignments are appended
  // to `forced` as [cell, value]. `scores` (optional) collects, per probed
  // cell, min(fixedFilled, fixedEmpty) for lookahead branching. Returns -1
  // when the current state is itself contradictory (both values of some cell
  // contradict), else the count forced.
  probeCells(cells, forced, scores) {
    let count = 0;
    for (const cell of cells) {
      if (this.aborted) break;
      if (this.trials >= this.trialCap) {
        this.aborted = true;
        break;
      }
      if (this.grid[cell] !== UNKNOWN) continue;
      const a = this.trial(cell, FILLED, !!scores);
      const b = this.trial(cell, EMPTY, !!scores);
      if (a.status === 'contradiction' && b.status === 'contradiction') return -1;
      if (a.status === 'contradiction') {
        forced.push([cell, EMPTY]);
        count++;
      } else if (b.status === 'contradiction') {
        forced.push([cell, FILLED]);
        count++;
      } else if (scores) {
        scores.push([cell, Math.min(a.fixed, b.fixed)]);
      }
    }
    return count;
  }

  // Apply forced assignments and propagate from their lines.
  // Returns the propagate status.
  applyForced(forced) {
    const rows = [];
    const cols = [];
    const rowSeen = new Uint8Array(this.h);
    const colSeen = new Uint8Array(this.w);
    for (const [cell, value] of forced) {
      if (this.grid[cell] === UNKNOWN) {
        this.setCell(cell, value);
        const y = (cell / this.w) | 0;
        const x = cell % this.w;
        if (!rowSeen[y]) {
          rowSeen[y] = 1;
          rows.push(y);
        }
        if (!colSeen[x]) {
          colSeen[x] = 1;
          cols.push(x);
        }
      } else if (this.grid[cell] !== value) {
        return 'contradiction';
      }
    }
    return this.propagate(rows, cols);
  }

  // Full probing to a fixed point: rounds over all unknown cells, each round
  // restricted to cells in lines that changed (dirty), confirmed by a full
  // round when a restricted round finds nothing. Returns 'solved' |
  // 'stuck' | 'contradiction'.
  probeToFixedPoint() {
    const allCells = () => {
      const cells = [];
      for (let i = 0; i < this.n; i++) if (this.grid[i] === UNKNOWN) cells.push(i);
      return cells;
    };
    let dirtyRows = new Set();
    let dirtyCols = new Set();
    for (let y = 0; y < this.h; y++) dirtyRows.add(y);
    for (let x = 0; x < this.w; x++) dirtyCols.add(x);
    for (let round = 0; round < 500; round++) {
      if (this.aborted) return 'stuck';
      // Cells in dirty lines.
      let cells = [];
      for (const y of dirtyRows) {
        const base = y * this.w;
        for (let x = 0; x < this.w; x++) {
          if (this.grid[base + x] === UNKNOWN) cells.push(base + x);
        }
      }
      for (const x of dirtyCols) {
        for (let y = 0; y < this.h; y++) {
          const idx = y * this.w + x;
          if (this.grid[idx] === UNKNOWN) cells.push(idx);
        }
      }
      cells = [...new Set(cells)];
      const forced = [];
      let n = this.probeCells(cells, forced);
      if (n < 0) return 'contradiction';
      if (n === 0) {
        // Confirm with a full round: restricted rounds can miss a cell whose
        // row/column did not change but whose trial outcome still moved.
        if (cells.length === this.unknowns()) return 'stuck';
        const full = [];
        n = this.probeCells(allCells(), full);
        if (n < 0) return 'contradiction';
        if (n === 0) return 'stuck';
        forced.push(...full);
      }
      const before = this.unknowns();
      const st = this.applyForced(forced);
      if (st === 'solved') return 'solved';
      if (st === 'contradiction') return 'contradiction';
      // Lines that changed in this round are dirty for the next one.
      dirtyRows = new Set();
      dirtyCols = new Set();
      for (const [cell] of forced) {
        dirtyRows.add((cell / this.w) | 0);
        dirtyCols.add(cell % this.w);
      }
      // Also lines whose cells propagation fixed: approximate by re-deriving
      // from the unknown-count delta is not available, so keep dirty as the
      // forced cells' lines plus, every few rounds, a full round. The confirm
      // step above already guarantees the fixed point is real.
      if (this.unknowns() === before && n === 0) return 'stuck';
    }
    return 'stuck';
  }

  // Depth-first search. Returns true when solved.
  search() {
    const allRows = Array.from({ length: this.h }, (_, y) => y);
    const allCols = Array.from({ length: this.w }, (_, x) => x);
    const st = this.propagate(allRows, allCols);
    if (st === 'solved') return true;
    if (st === 'contradiction') return false;
    if (this.n <= FULL_PROBE_MAX_CELLS) {
      const pf = this.probeToFixedPoint();
      if (pf === 'solved') return true;
      if (pf === 'contradiction') return false;
      return this.dfs(true);
    }
    // Large puzzle: probing barely bites here and each trial is dear, so go
    // straight to cheap blind DFS with a small node cap (a lottery ticket).
    return this.dfs(false);
  }

  dfs(lightProbe) {
    if (this.aborted) return false;
    const line = this.mostConstrainedLine();
    if (!line) return true;
    // Light probing on the most constrained line: forced cells are applied,
    // and the trial scores pick the branch cell (lookahead: the cell whose
    // weaker side still fixes the most cells).
    let branchCell = line.cells[0];
    if (lightProbe) {
      const forced = [];
      const scores = [];
      const n = this.probeCells(line.cells, forced, scores);
      if (n < 0) return false;
      if (n > 0) {
        const st = this.applyForced(forced);
        if (st === 'solved') return true;
        if (st === 'contradiction') return false;
        return this.dfs(true);
      }
      let bestScore = -1;
      for (const [cell, score] of scores) {
        if (score > bestScore) {
          bestScore = score;
          branchCell = cell;
        }
      }
    }
    if (this.nodes >= this.nodeCap || this.aborted) {
      this.aborted = true;
      return false;
    }
    const cell = branchCell;
    this.nodes++;
    const saved = this.saveState();
    this.setCell(cell, FILLED);
    const y = (cell / this.w) | 0;
    const x = cell % this.w;
    const st = this.propagate([y], [x]);
    if (st === 'solved') return true;
    if (st !== 'contradiction' && this.dfs(lightProbe)) return true;
    if (this.aborted) return false;
    this.restoreState(saved);
    this.setCell(cell, EMPTY);
    const st2 = this.propagate([y], [x]);
    if (st2 === 'solved') return true;
    if (st2 !== 'contradiction' && this.dfs(lightProbe)) return true;
    if (this.aborted) return false;
    this.restoreState(saved);
    return false;
  }

  gridText() {
    const out = [];
    for (let y = 0; y < this.h; y++) {
      let row = '';
      for (let x = 0; x < this.w; x++) {
        row += this.grid[y * this.w + x] === FILLED ? '#' : '.';
      }
      out.push(row);
    }
    return out.join('\n') + '\n';
  }
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Solve smallest first so the sure points land before the set budget is spent.
const ids = readdirSync(I).sort();
const metas = ids.map((id) => {
  const p = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, p, size: p.width * p.height };
});
metas.sort((a, b) => a.size - b.size || (a.id < b.id ? -1 : 1));
let totalNodes = 0;
let totalTrials = 0;
for (const { id, p } of metas) {
  const solver = new Solver(p.width, p.height, p.rows, p.cols);
  const big = p.width * p.height > FULL_PROBE_MAX_CELLS;
  const nodeCap = big ? 300 : MAX_NODES_PER_PUZZLE;
  const trialCap = big ? 40000 : MAX_TRIALS_PER_PUZZLE;
  solver.nodeCap = Math.min(nodeCap, Math.max(0, MAX_NODES_PER_SET - totalNodes));
  solver.trialCap = Math.min(trialCap, Math.max(0, MAX_TRIALS_PER_SET - totalTrials));
  const solved = solver.search();
  totalNodes += solver.nodes;
  totalTrials += solver.trials;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solver.gridText());
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id}: ${p.width}x${p.height} solved=${solved} nodes=${solver.nodes} trials=${solver.trials} aborted=${solver.aborted}`);
  }
}
