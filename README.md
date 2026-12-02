# Nonogram Solver

A fast, deterministic nonogram (paint-by-numbers) solver in plain Node.js — no
dependencies, no network, no randomness, no clock.

Entry for make.fun's "Build the best nonogram solver, 2 December 2026" bounty
($150 in USDC). It reads each puzzle from `/input/<id>/puzzle.txt` and writes
its answer to `/output/<id>/solution.txt`.

## How it works

1. **Exact line solving.** Each row and column is solved exactly with a
   dynamic program over its block placements (forward/backward reachability):
   a cell is fixed only when every placement consistent with the known cells
   agrees on it. Lines are re-solved from a worklist until a fixed point.
2. **Full probing.** Every unknown cell is tried in both states (filled /
   empty) with propagation; a side that contradicts forces the other value.
   Rounds repeat — restricted to lines that changed, confirmed by a full
   round — until no cell is forced.
3. **Backtracking with lookahead.** When probing stalls, the solver branches
   on the cell of the most constrained line whose weaker trial side still
   fixes the most cells. The search is bounded by deterministic node/trial
   budgets, so two runs agree byte for byte.

Puzzles are solved smallest-first so the sure points land before the set
budget is spent; large (60–70) puzzles get a small bounded DFS. On the
practice set it solves 6 of 10 puzzles (score 600,000) in ~9 s of the 60 s
wall budget, deterministically.

## Run locally

```sh
MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Licence

MIT — see `LICENSE`.
