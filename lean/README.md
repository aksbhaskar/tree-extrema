# Lean verification plan

**Status on 13 December 2026** — Candidate source only. No Lean compiler or Lake was available in the drafting environment. The files have never been built here. No part of the paper carries a formal verification claim.

[TreeExtrema.lean](TreeExtrema.lean) targets six real inequalities. This is a small first milestone because the inequalities can be stated independently of any graph library. See the [elementary proofs](../INEQUALITIES.md) for their meaning and hypotheses.

| Declaration | Conclusion | Remaining gap |
| --- | --- | --- |
| `increment_lt_double` | $g(e)<2g(D)$ for $e>0$, $e+1\le D\le 2e$, $b>0$ | Derive these hypotheses from a longest path. |
| `endpoint_gain` | The lower estimate for moving $s\ge 1$ leaves is strictly positive. | Construct the new tree and prove that the index gain is at least this estimate. |
| `balance_transfer` | Transferring one child from the larger of two degrees strictly lowers the local cost when the gap exceeds one. | Iterate while respecting a designated maximum-degree vertex, then realize the balanced counts as a tree. |
| `drop_quarter` | The first degree drop is less than $1/4$. | Deduce the bound at every larger integer degree from the transfer inequality. |
| `marginal_degree` | The gain from adding a leaf grows with the degree before the addition. | Sum the gains for changes of arbitrary integer size. |
| `marginal_distance` | The same gain grows with eccentricity. | Show that sorting and then filling the sites proves the global maximum. |

## First build

The project selects Lean and Mathlib v4.29.0. The first build needs Elan, Git, network access and space for Mathlib. See [Lean installation](https://lean-lang.org/install/) and the [Mathlib toolchain at this tag](https://github.com/leanprover-community/mathlib4/blob/v4.29.0/lean-toolchain). From this directory run

```sh
lake update
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build TreeExtrema
python check_build.py
```

Resolve any elaboration or build errors. Keep the theorem statements fixed during repairs unless a reviewer explicitly records a correction. Commit the generated `lake-manifest.json` after the first successful build. On a fresh checkout with a committed manifest, omit `lake update` to preserve dependency revisions.

The [Python wrapper](check_build.py) invokes `lake env lean -DwarningAsError=true TreeExtrema.lean` and checks the six printed dependencies. The parser has been tested with synthetic inputs. It makes no claim about the Lean source until a real build succeeds. A formatting change can also cause the parser to stop, in which case inspect the raw output.

Keep the check results together with the exact source revision. Review all six `#print axioms` results. Only `propext`, `Classical.choice` and `Quot.sound` or a subset are expected. Reject proof placeholders, new axioms and unexpected dependencies. An independent reviewer should compare the elaborated statements to the intended mathematics. The [Lean validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) describes stronger checks, including independent statement comparison.

## What would constitute verification of the finite bounds?

1. Define finite simple trees on $n$ vertices, graph distance in edges, eccentricity, exact maximum degree and the real-valued index. Include the edge and path cases. Have a second reader specify the intended final statement before formalizing its proof.
2. Prove the longest-path distance formula and the center-level description for both diameter parities.
3. Prove the lower bound in both directions. Extract an admissible marked profile from an arbitrary tree. Prove the balancing inequality for entire levels, then construct a tree from every admissible profile with both deep branches and exact maximum degree.
4. Prove the upper bound. Formalize the leaf move, the sorted allocation of leaves, feasibility of the diameter range and attainment. Treat the stronger characterization of every maximizer separately.
5. Combine the results into universal inequalities **and** two existence statements over the same class of trees. Check the printed declarations against independently written specifications and audit their axioms. Save the commit, toolchain, dependency lockfile and build log.

The code implementing the recurrence, the claim about all ties, and the asymptotic results require separate verification if any of those are to be called formally checked.
