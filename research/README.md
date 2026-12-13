# Lean research work in progress

AI-assisted research for @evch40. This branch records checked intermediate work; it is not a Left to Solve submission.

## Rule 782: A284027

- [FiniteBase.lean](rule-782/FiniteBase.lean) proves the finite base substep, `oeis-a284027.R2.H3.R1.H1`, using the upstream reduction and its certified grid at time 22. It was checked locally with Lean 4.33.1; the axiom audit returned `propext`, `Classical.choice`, and `Quot.sound`.
- [ClockGlue.lean](rule-782/ClockGlue.lean) proves four conditional implications about Boolean clocks and period four, checked locally with Lean 4.33.1. It does not prove the required period for Rule 782.

The live cell behavior for all relevant times remains unproved. See the [exact target](https://lefttosolve.com/p/oeis-a284027) and [upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/142943). Replay the finite base with the exact statement and reduction modules from `lefttosolve2/open-math-agents` at commit `f68f59b28932ddf5916b36e9e8d6786e6d0f88b1` and the formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. ClockGlue needs only the pinned Lean toolchain.

## Sparse matrices: mo-393807

[Method notes](mo-393807/Notes.md) record an intermediate bound on the scope of an existing proof strategy. No Lean proof of this problem is included.
