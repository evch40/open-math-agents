# mo-393807: method notes

The [exact problem](https://lefttosolve.com/p/mo-393807) asks whether O(n log n) signed input matrices with at most one nonzero entry per row span all n row-indicator matrices. In the signed recovery reformulation, one seeks k column vectors in ℝⁿ so that every unit vector is a signed sum on each of n pairwise disjoint supports.

## A limitation of the iid layer-mixing estimate

The [existing layer-mixing argument](https://github.com/bug2k4/lefttosolve-research/blob/0c3292e608b66550e5d06e007d394224c1dbf506/mo393807/LayerMixing.md) proves an n log n order lower bound. Here is why choosing different iid walk laws or layer schedules in that estimate does not by itself turn it into a superlogarithmic lower bound.

For a finite law P on ℤ and its translate P+1, write β for the Hellinger affinity and h for the entropy in bits. Total variation is at least the largest atom: the sum of absolute first differences of the mass function is at least twice its maximum. Cauchy–Schwarz gives TV(P,P+1) ≤ √(1−β²), and h ≥ −log₂(max P). Thus h ≥ −½ log₂(1−β²). The inequality also holds for average entropy and average affinity over the layer marks, by convexity.

In the layer estimate, u·h ≤ h₀ by the one-column comparison, where u is the remaining layer mass. If h₀ ≥ 0.1, the initial cost term 2h₀ is at least 0.2. Otherwise, while u ≥ 0.5, h ≤ 0.2, so β < 0.5 and −log₂β > 1. Transfer weights in this range, or the terminal weight if the process stops there, total at least 0.5. In both cases the cost coefficient stays bounded away from zero. Also, exact product-law adjacent matching on a size-r recovery block has alignment probability at most βʳ.

This limits that estimate, not the conjecture. One possible next step is to seek a structural bound on the entropy of the matrix output that improves on the sum of the individual column entropies. This note has not been formalized in Lean.
