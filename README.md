# Sharp bounds for the degree-eccentricity index of trees with prescribed maximum degree

Akshat Bhaskar · 13 December 2026 · Preprint awaiting independent review

**[Full paper](paper/tree-extrema.pdf)** (10 pages) · **[Finite bounds](paper/finite-bounds.pdf)** (3 pages) · [LaTeX sources and build instructions](paper/README.md)

For a tree $T$ with $n$ vertices and maximum degree **equal to** $\Delta$, consider

$$
I_{a,b}(T)=\sum_{v\in V(T)}d(v)^a e(v)^b,\qquad a<0,\quad b>0.
$$

Here $d(v)$ is the degree and $e(v)$ is the greatest distance in edges from $v$ to any vertex. This repository proposes sharp lower and upper bounds for [Casselgren and Masre, Problem 3.1, p. 219](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p212.pdf#page=8).

[Rupnik Poklukar, Theorem 4.6 and Section 7, v1](https://arxiv.org/pdf/2612.16448v1) treats the upper bound for $b\ge1$. The manuscript extends the upper bound to $0<b<1$ and gives the lower bound for all $b>0$. Priority remains unconfirmed.

The [short note](paper/finite-bounds.pdf) gives the two finite bounds and their proofs. Sections 2 and 3 of the [full paper](paper/tree-extrema.pdf) include the constructions, a recurrence and a worked example. Sections 4 and 5 study the optimizing diameter and the asymptotics of the minimum.

## Formal verification

Lean 4.29.0 checked both sharp finite bounds and the existence of a tree attaining each bound. The [main theorem](FiniteBounds.lean#L3924) uses Mathlib’s finite simple trees. A [second file](ReadBack.lean) spells out the sum using Mathlib’s own degrees and eccentricities. See the [proof guide](FINITE-PROOF.md) and [verification record](evidence/finite-verification.json).

The [single-file proof](FiniteBounds.lean) derives the finite formulas from arbitrary trees and constructs extremal trees on $n$ vertices. The 175 public theorems include the main result and the single-edge case. A kernel replay and a separate check of the displayed sum passed. The older [31 supporting statements](lean/README.md) remain available as a historical record. The two counts overlap.

The classification of every equality case, the diameter shortcuts, the asymptotic results and the correctness of the Python implementation remain outside the formal result.

## Arithmetic in the solver

A fixed-precision calculation in the original demonstration solver could select the wrong witness for exponents extremely close to zero. The revised solver accepts exact rational inputs and stops if it cannot safely order two scores. See the [six-vertex example](ARITHMETIC.md#a-six-vertex-regression-case) and the [full scope of the checks](ARITHMETIC.md). The exhaustive twelve-pair results are unchanged.

## Reviewing the results

- Use the [review checklist](REVIEW.md) to examine the claims in order of importance. The asymptotic results can be set aside during the first review.
- Review the [two elementary inequalities](INEQUALITIES.md) in isolation, then inspect [all six sign deductions](check_inequalities.py).
- Compare the [formal result and its hypotheses](FINITE-PROOF.md) with the two proposed finite formulas. The [review checklist](REVIEW.md) separates those claims from the stronger conclusions in the manuscript.
- Review the [solver](tree_bounds.py) and the [independent small-tree tests](tests/test_independent.py).

## Reproduce the evidence

Use Python 3.10 or later with its standard library. From the repository root run

```sh
python -B tree_bounds.py 12 4 --a=-1 --b=1/2 --exact --edges
python -B -m unittest discover -s tests -v
python -B check_inequalities.py
python -B audit_trees.py 12
python -B tree_bounds.py --verify 12
python -B tree_bounds.py --check-diameters 250
python -B tree_bounds.py --verify 20
python -B audit_trees.py 20 --workers 3
```

For the first command, the minimum rounds to 16.951629601947 at diameter 4 and the maximum to 21.452629374907 at diameter 9. The final two commands are the full checks and can take several minutes each.

| Check | Scope | Expected result |
| --- | --- | --- |
| Labelled trees | Prüfer words and all-pairs distances for orders 2 through 7, with $(a,b)=(-1,1),(-2,2)$ | Both extrema agree for 18,248 trees, grouped by order and exact maximum degree. |
| Marked profiles | All 522 admissible marked lists of order at most 12 for $\Delta\ge3$ | Both the single-center and double-center constructions pass, including lists that never minimize the score. |
| Worked example | Order 12, maximum degree 4, $a=-1$, $b=1/2$ | The two witnesses have the radical sums printed in the paper. |
| Local inequalities | Symbolic polynomial identities under ordered-real and power rules | [Six sign deductions](evidence/inequalities.txt) pass. |
| Graph transformations | Through order 20, using the unlabelled enumeration and direct distance measurements | [1,214,184 leaf moves and 46,983 marked profiles](evidence/structure.txt) pass. |
| Unlabelled trees | Orders 2 through 20, twelve exponent pairs | [1,346,023 trees and 16,152,276 comparisons](evidence/checks.txt) with the proposed bounds. |
| Diameter shortcut | $a=-1$, $b=1$, orders 4 through 250 | [30,628 cases](evidence/diameters.txt), including all 46 cases with ties. |

The separate labelled test uses exact integer scaling, a different enumeration and a different distance algorithm. The larger enumeration checks counts against [OEIS A000055](https://oeis.org/A000055), bounds the rounding error on the stated grid and compares radical coefficients when the error intervals overlap. The new solver reproduces all 2,064 pairs of optimal scores using exact expressions. Input decimals are interpreted as rationals. The displayed decimals are rounded. No finite test establishes the universal theorems or the asymptotics.

Run the Python commands from the repository root. Follow the [Lean instructions](FINITE-PROOF.md#how-to-check-the-proof) to verify the finite bounds. The [root manifest](lake-manifest.json) pins the libraries used for this check.

## Python interface in 0.2

The command-line examples above also work with fractional input such as `--a=-1/3 --b=2/5`. The Python function `weights(n, a, b)` now returns an exact expression table and scale 1. Use `str(witness.score)` for an exact expression or `witness.score.rounded(12)` for a decimal. The previous optional `places` argument for fixed-point tables has been retired. A comparison still unresolved after 4,096 binary places raises `UnresolvedComparison`. No result is selected by rounding a tie.

## Review status

This is a research draft. The numerical checks and the formalization have different scopes. No peer review or priority claim is implied. See the [review checklist](REVIEW.md) for the finite results and the separate asymptotic claims.
