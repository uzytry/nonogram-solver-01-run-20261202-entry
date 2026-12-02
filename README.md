# Nonogram solver — nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/uzytry/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/uzytry/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/competitions/nonogram-solver-01-run-20261202)

Entry for the make.fun bounty **nonogram-solver-01-run-20261202**: one
program (`main.ts`, Node 22, built-in modules only, no network) answers all
10 nonogram instances of a set within one 60-second wall budget.

## How it works

- **SAT encoding with block-start variables.** Each block of each line gets
  order variables (`o[b][p]` = "block b starts at >= p") and start variables
  (`bs[b][p]` = "starts exactly at p"), ordering clauses between consecutive
  blocks, and channeling clauses to the cells both ways (a start fills its
  block and empties the neighbouring cells; a filled cell must be covered by
  a block in its row and in its column). Learning over start variables
  produces compact nogoods about block positions.
- **Exact line propagation.** Every row and column is also propagated by
  forward/backward dynamic programming over a block automaton (bitset form)
  — arc consistency on every line — so contradictions surface after few
  decisions. DP deductions enter conflict analysis through explanation
  clauses (a small set of assigned cells that already forces the deduction,
  found by a placement hitting-set search and kept in a subset cache: an
  explanation stays valid while its literals still hold, so most
  deductions reuse a stored explanation instead of re-deriving one).
- **CDCL search.** Watched literals with binary implication lists, 1-UIP
  learning with clause minimization, VSIDS branching over structural
  variables and cells alike (guided towards the tightest lines),
  Glucose-style restarts, target phasing, LBD-based clause deletion with
  pool compaction, plus failed-literal probing at level 0 — cells in the
  tightest lines first (both values), then block placements and range
  tightenings — and clause vivification. Memory is hard-bounded (capped
  clause database and explanation store), and the program never exits
  non-zero: every instance always gets a format-valid `solution.txt`,
  written first as a fallback and replaced only by a grid verified against
  every clue.
- **Deterministic work budget.** Instances run smallest first under a
  counted work budget (propagations, DP steps and conflicts — never the
  clock, no randomness), so two executions write identical bytes. Small
  instances run to completion first; each large instance then gets one
  concentrated run with a proportional share of everything that remains
  (unused work rolls forward, probing and learnt clauses are never
  discarded), one solver at a time to bound peak memory.

The previous version solved 6 of 10 practice instances (score 600,000),
against the house baseline line-guess 1.0.0's 2 of 10 (200,000), with the
four 60–70 instances unsolved; this version's cell probing, subset-cached
explanations and concentrated budget target exactly that tier.
