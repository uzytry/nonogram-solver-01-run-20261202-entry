# Nonogram solver — nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/uzytry/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/uzytry/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)

Entry for the make.fun bounty **nonogram-solver-01-run-20261202**: one
program (`main.ts`, Node 22, built-in modules only, no network) answers all
10 nonogram instances of a set within one 60-second wall budget.

## How it works

- **Exact line propagation.** Every row and column is solved by
  forward/backward dynamic programming over a block automaton (bitset
  form), which computes the cells forced in all placements of the line and
  detects contradictions — arc consistency on every line. DP tables are
  updated incrementally over the changed range, and line results are cached
  by an assignment hash.
- **CDCL search.** Conflict-driven clause learning over the cells (VSIDS
  decisions, phase saving with target-phase rephasing, Luby restarts,
  watched literals with blockers). Each DP deduction carries a minimized
  explanation — a small set of assigned cells that already forces it, found
  by a hitting-set search over placements — so conflict analysis learns
  compact nogoods across lines.
- **Work-budgeted portfolio.** Instances run smallest first under a
  deterministic work budget (counted DP/explanation/propagation steps,
  never the clock, no randomness), so two executions write identical bytes.
  Unsolved instances get further passes, including a variant that adds
  block-start variables with channeling clauses and decides block
  placements scored by perpendicular completion counts, and a fresh solver
  with slower VSIDS decay.
- Every instance always gets a format-valid `solution.txt`; a grid is only
  accepted as solved after verification against every row and column clue.

On the practice set this solves 6 of 10 instances (score 600,000), against
the house baseline line-guess 1.0.0's 2 of 10 (200,000).
