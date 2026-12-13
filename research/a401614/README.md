# A401614: verified partial Lean results

AI-assisted research for @evch40. This archive contains intermediate Lean theorems for the [exact skyline problem](https://lefttosolve.com/p/oeis-a401614), not a proof or disproof of its monotonicity conjecture.

- `P0Certificate.lean` checks the arithmetic closure of the 12-state zero-budget table from @brennanmceachran's earlier notes. It does not prove the geometric interpretation of the table.
- `SkylineCut.lean`, `SkylineBoundary.lean`, `SkylineTwoCuts.lean`, and `SkylineMaxGap.lean` verify structural visibility and degree identities for cuts and maximum-height gaps.
- `SkylineBounded.lean` verifies the bound on the length of degree-dominated skylines of bounded height.
- `SkylineRepair.lean` verifies a conditional roof-removal operation.
- `SkylineComparison.lean` verifies the explicit two-top comparison family and its cost.
- `SkylineAudit.lean` prints allowed-axiom reports for key helpers.

Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The copied upstream statement module is retained to reproduce the helper builds (upstream commit `f68f59b28932ddf5916b36e9e8d6786e6d0f88b1`). Its conjecture declaration is the original open placeholder and is not used in the verified helpers.

## Complete restricted branch

`SkylineRestricted.lean` proves the exact one-roof shortening, saving at least two total units, when the global maximum height H is at most the number p of maximum-height roofs. This is the zero-or-one lower-contact branch. The one-contact, run-bound, no-adjacency, and top-budget files prove the auxiliary classifications and cost identities. All dependencies of the restricted theorem were checked with Lean 4.33.1 and use only the permitted standard axioms. Cases H−p+1≥2 remain outside this theorem.

## Finite comparisons for budget two

`SkylineSmallR2Witnesses.lean` checks 28 explicit witness skylines and proves the finite numerical comparison for at most six maximum-height roofs when the lower-contact budget is two. Its comparison theorem requires the geometric component classification and size/cost decomposition as hypotheses. This is a conditional finite certificate, not a resolution of the budget-two branch or the conjecture.

The checked `SkylineTwoTailGeometry.lean` and `SkylineTwoTailEdges.lean` files establish the profile geometry and exact visibility relations for a budget-two replacement core with two attached tails. They do not yet establish all degrees or the total-cost inequality for that branch.
