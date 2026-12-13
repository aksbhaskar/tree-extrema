# Review checklist

**First review goal** — Compare the exact finite statements in [the formal proof](FiniteBounds.lean#L3924), [the plain graph restatement](ReadBack.lean) and the [manuscript](paper/tree-extrema.pdf) with the published problem. Record the commit, scope, argument or counterexample, and any correction needed. A review of one claim leaves the others open.

## 1. Confirm the target

- [ ] Compare the exact quantifiers with [Casselgren and Masre, Problem 3.1](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p212.pdf#page=8). Both bounds use the same order $n$, maximum degree exactly $\Delta$ and exponents $a<0<b$.
- [ ] Check the edge, paths and stars. Check feasibility of every diameter used in the proposed formulas.
- [ ] Follow the [proof guide](FINITE-PROOF.md). Compare the formulas, exact maximum degree and both attaining trees with the stated problem. Check the finite-distance interpretation of Mathlib’s extended eccentricity and the use of a finite alphabet in the reduction.
- [ ] Compare the maximum and the leaf move with [Rupnik Poklukar, v1](https://arxiv.org/pdf/2612.16448v1), especially Lemma 3.1, Theorem 4.6 and Section 7. Identify precisely which steps are inherited.

## 2. Try to disprove the upper bound

- [ ] Reconstruct the eccentricity formula from a fixed longest path, including two vertices attached at the same path vertex.
- [ ] For a deepest off-path nonleaf, verify that all children are leaves. Move them to one endpoint. Check connectivity, acyclicity, degree exchange and the eccentricities of every affected vertex. In particular, count the far endpoint's gain exactly once.
- [ ] Check the sign for $s=1$, $e=D-1$ and $b$ close to zero. Verify the [elementary increment inequality](INEQUALITIES.md) independently.
- [ ] For a fixed caterpillar diameter, check the argument that only one interior position can be partially filled. Check the strict exchange between unequal eccentricities, the reflected pair of equal eccentricities, and ties between diameters.

## 3. Try to disprove the lower bound

- [ ] Extract the level sizes and a mark from an arbitrary eligible tree. Verify that a noncentral marked vertex with $\Delta-1$ children leaves at least one child for the other arm of a diameter.
- [ ] Prove that balancing the other child counts minimizes the fixed-level cost and terminates. Include zero child counts, several vertices of maximum degree, and a marked single center.
- [ ] Start from an arbitrary admissible list and reassemble the tree. Check both center parities, the two arms, capacity at each level, exact maximum degree, exact diameter, and every eccentricity.
- [ ] Explain why the recurrence can discard parent identities. The solver uses a flag recording that the degree has been attained, and can skip forcing the cap if balancing already attains it. Compare this with the paper's explicit mark.
- [ ] Test the order-six example with $\Delta=4$ and diameter three. Unconstrained balancing at the two centers gives degrees 3 and 3, which is ineligible. The mark gives 4 and 2.

## 4. Test the correction to the implementation

- [ ] Reproduce the [six-vertex case](ARITHMETIC.md#a-six-vertex-regression-case) by hand. The corrected minimum has degree three at the center. Confirm the second regression case by independent enumeration.
- [ ] Check outward rounding in the repeated square roots and products, especially for negative coefficients after subtracting scores. Confirm unresolved comparisons raise an error.
- [ ] Check that a clean run matches the saved [structural](evidence/structure.txt) and [grid](evidence/checks.txt) logs. Repeat the [Lean checks](FINITE-PROOF.md#how-to-check-the-proof) in a trusted environment and compare the formal statements with the paper. Check the correspondence between the Python recurrence and the mathematical optimization independently.

## 5. Review stronger claims separately

- [ ] Distinguish attainment of both bounds, which is formalized, from a classification of every maximizer or minimizer.
- [ ] Check the arithmetic progressions and ties in Proposition 4.1. This is independent of the finite diameter scan.
- [ ] Check the fixed-parameter limits, uniformity of the error terms and the feasible comparison constructions in Proposition 4.2 and Theorem 5.1.
- [ ] Reproduce the tests from a clean clone. Rebuild [both papers](paper/README.md) from the LaTeX sources. Compare the finite theorems in the short note with Theorems 2.4 and 3.2 of the full paper. Keep reviewer notes separate from automated test logs.

## Before a public release

1. Search for newer [versions of the closest preprint](https://arxiv.org/abs/2612.16448), citations to the original paper and results under alternate names for the index. Record search dates, links and the scope of any overlapping theorem. A literature search cannot exclude private or unindexed work.
2. Request independent graph-theory review with the precise scope of the proposed new claims. Resolve objections in versioned changes. Consider separating the finite result from the additional asymptotic claims.
3. Check the policies of any intended venue, the references and the rights to distribute each artifact before public release.
4. If release is appropriate, publish the reviewed snapshot with its limitations and test logs. For a citable version, link the public repository to Zenodo before creating the desired [GitHub release](https://docs.github.com/en/repositories/archiving-a-github-repository/referencing-and-citing-content). A DOI identifies that version and carries no judgment of mathematical correctness.
