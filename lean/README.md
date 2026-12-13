# Supporting results in version 0.2

This folder preserves the original five modules and their checks. The [version 0.3 guide](../FINITE-PROOF.md) covers the subsequent proof of both finite bounds and attainment in [FiniteBounds.lean](../FiniteBounds.lean#L3924). Use the project root for the new proof.

The five modules formalize steps from Sections 2 and 3 of the current manuscript. The complete finite theorems are in the [root project](../FINITE-PROOF.md). The results about the optimal diameter and asymptotic behavior in Sections 4 and 5 remain outside the formalization.

## Result on 13 December 2026

The five modules built together under Lean 4.29.0 and [Mathlib v4.29.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.29.0). All 31 listed statements passed with warnings treated as errors. Lean's kernel replay succeeded for every project module using its imports. The [machine-readable record](../evidence/lean.json) includes hashes and versions. The [log](../evidence/lean-log.txt) lists the individual axiom reports.

The first upload, `0585012`, failed to compile the definition `marginal`. Its real exponentiation has no executable implementation in Lean. Marking this definition `noncomputable` resolved the build failure. No inequality statement or proof was changed to obtain the result. The [Python rerun](../evidence/python-recheck.json) reproduced all four saved evidence files using the same solver and enumeration code.

## How the files fit together

| Source | What it checks | What the reader must still verify |
| --- | --- | --- |
| [TreeExtrema.lean](TreeExtrema.lean) | Six real inequalities for increments, moving leaves, balancing degrees and comparing marginal gains. | The graph operations must provide the hypotheses of the inequalities. |
| [SpineGeometry.lean](SpineGeometry.lean) | Endpoint and center distances, existence of a movable branch, a bijection for the move, child labels and eccentricity changes. | Relate the rooted word representation to any preferred definition of a finite simple tree. |
| [CenterProfiles.lean](CenterProfiles.lean) | Parent lists realize the specified counts and preserve two chosen arms. A marked row attains the cap. Eccentricities have the required values for a central vertex or edge. | Compose all levels of the construction into one tree. Derive all admissibility conditions in the reverse direction. |
| [AllocationBounds.lean](AllocationBounds.lean) | For ordered eccentricities, filling each position to capacity first gives an upper bound attained by a feasible list. Balancing child counts gives an attainable lower bound for a level. | Prove that the lists in the finite formulas exhaust all eligible trees, account for all ties and sum the level bounds. |
| [LeafEvaluation.lean](LeafEvaluation.lean) | Given the donor and receiver terms, the number of leaves and a common list for the remaining contributions, the new total is strictly larger. | Establish that the stated decomposition counts each vertex of the graph index exactly once. |

## Representing a tree by words

Root the tree at one endpoint of a longest path. Give the children at each vertex distinct labels. The word for a vertex lists the labels along its unique path from the root. Its length is its depth, and the longest common prefix of two words records their last common ancestor. Removing the last letter gives the parent. The distance is the sum of the two lengths minus twice the length of the common prefix.

In the upper-bound argument, the empty word and the word `r` are the diameter endpoints. The predicate `Diametral V r` asks that the word set contain `r`, be closed under taking prefixes, and have no distance larger than its length. It makes no assumption about eccentricities. The move transfers the children of an off-path vertex to `r`. Interchanging the endpoints gives the orientation used in Section 2 of the manuscript.

For the lower-bound construction, the word starts at the center. With a central edge one Boolean chooses a side. In the parent lists, indices start at zero. When two arms are needed, the first two parents each receive one designated child before the remaining counts are distributed.

## Reproduce the checks

From this directory use Lean 4.29.0 with the committed manifest and Python 3.10 or later.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build TreeExtrema
python check_build.py
```

The Python wrapper calls Lean with warnings treated as errors and checks every listed theorem's `#print axioms` report. It rejects missing or duplicated reports and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The compiler, imports and statements still need to be trusted and examined. Python tests of the report parser use synthetic inputs and are separate from running Lean.

For an additional check, use Lean's own kernel replay tool with explicit target names after the build.

```sh
lake env leanchecker -v TreeExtrema
lake env leanchecker -v SpineGeometry
lake env leanchecker -v CenterProfiles
lake env leanchecker -v AllocationBounds
lake env leanchecker -v LeafEvaluation
```

This replays each module against its imports using the same Lean kernel. An independent reader should compare the formal statements and the paper, especially the assumptions about the remaining terms of the index. See the [Lean validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and the [review checklist](../REVIEW.md).
