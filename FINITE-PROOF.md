# Two sharp finite tree bounds

**Proof addendum 0.3 · 13 December 2026 · Independent review pending**

[Problem 3.1, page 219](https://ajc.maths.uq.edu.au/pdf/88/ajc_v88_p212.pdf#page=8) asks for both bounds when $a<0$ and $b>0$. The key point of the answer is that both extrema can be found using finite lists of numbers that depend on $n$ and $\Delta$. Neither search has to enumerate trees.

## Statement to review first

Read [`TreeExtrema.problem31`](FiniteBounds.lean#L3924) and the [restatement](ReadBack.lean). For every pair of integers $2\le\Delta<n$ and real $a<0<b$, there is a minimizing level profile $p$ and a maximizing diameter $D$. Every finite tree of order $n$ and maximum degree **equal to** $\Delta$ satisfies

$$
L(p) \ \le\ \sum_{v}d(v)^a e(v)^b \ \le\ U(D).
$$

There is a tree on $n$ vertices with maximum degree $\Delta$ attaining $L(p)$, and another attaining $U(D)$. The theorem allows the two witnesses to coincide. The [single edge](FiniteBounds.lean#L3953) is the only tree of maximum degree one, with both bounds equal to 2. The scope is trees with at least two vertices.

The middle expression uses [Mathlib’s graph operations](FiniteBounds.lean#L3830). In particular, `G.maxDegree = Δ` is an equality and `G.IsTree` is Mathlib’s predicate. On finite connected graphs the eccentricities are finite, so taking `.toNat` gives ordinary distances in edges. The [eccentricity proof](FiniteBounds.lean#L3809) establishes the correspondence. The restatement expands the score into the sum above and relies on the original theorem for the inequalities.

## Upper bound

Write $c=\Delta-2$. Scan the integers $D\ge2$ satisfying

$$
D+1+c\le n\le D+1+(D-1)c.
$$

Start with a path of $D$ edges. For each internal position $i$ let $e_i=\max(i,D-i)$. Sort positions by decreasing $e_i$. Distribute the $n-D-1$ extra leaves in this order, placing up to $c$ at each position before moving on. If $t_i$ leaves land at position $i$, the candidate value is

$$
U(D)=2D^b+\sum_{i=1}^{D-1}
\left[(2+t_i)^a e_i^b+t_i(e_i+1)^b\right].
$$

Take the largest of these values. When $\Delta=2$, the only candidate is the path itself. When $\Delta=n-1$, only the star is feasible.

A move from a deepest branch off a longest path increases the score while preserving the largest degree. Iteration reduces the upper problem to trees consisting of a path with leaves attached. An exchange argument then fills positions in the required order. This gives an upper bound for every tree. Building the path and its leaves proves equality is possible.

- [Strict improvement and reduction](FiniteBounds.lean#L1291)
- [Contribution of one position](FiniteBounds.lean#L582) and [filling rule](FiniteBounds.lean#L643)
- [Feasible diameters and candidate formula](FiniteBounds.lean#L1923)
- [Universal bound and attainment](FiniteBounds.lean#L2101)

The diameter move and upper construction for $b\ge1$ are in [Rupnik Poklukar, v1, Lemma 3.1 and Theorem 4.6](https://arxiv.org/pdf/2612.16448v1). The formal proof covers $0<b<1$ as well.

## Lower bound

Put $H=\Delta-1$. Choose $h\ge1$, $\delta\in\{0,1\}$, and level sizes $m_0,\ldots,m_h$ with $m_0=1+\delta$, $m_i\ge2$ for $1\le i\le h$, and $\sum_i m_i=n$. The diameter is $2h+\delta$ and the eccentricity on level $i$ is $h+\delta+i$. Mark one level $j<h$ on which degree $\Delta$ must occur. It may occur elsewhere too.

For $i<h$ write $m=m_i$ and $s=m_{i+1}$. If $s=mq+r$ with $0\le r<m$, put

$$
B(m,s)=(m-r)(1+q)^a+r(2+q)^a.
$$

The following table gives each row’s additional feasibility conditions and degree cost. All rows already have $s\ge2$.

| Row | Additional conditions | $C_i$ |
| --- | --- | --- |
| One center, $m=1$ | $s\le\Delta$, with equality if marked | $s^a$ |
| $m\ge2$, unmarked | $s\le mH$ | $B(m,s)$ |
| $m\ge2$, marked | $H+1\le s\le mH$ | $\Delta^a+B(m-1,s-H)$ |

The lower bound is the smallest feasible value of

$$
L(p)=\sum_{i=0}^{h-1} C_i(h+\delta+i)^b + m_h(2h+\delta)^b.
$$

Balancing child counts minimizes each unmarked row. A marked row with several vertices first reserves $H$ children at one vertex. The requirement $s\ge H+1$ keeps a second arm of the diameter alive. For example, on six vertices with a central edge and four leaves, a split of two leaves at each center gives maximum degree three. To require degree four, the correct split is three and one.

Every tree supplies a feasible marked profile with value at most its score. Conversely, every such profile admits a tree realizing its row costs simultaneously. The proof bounds every entry and the height by $n$ before minimizing.

- [Row costs and admissibility](FiniteBounds.lean#L2131)
- [Profiles and objective](FiniteBounds.lean#L2724)
- [Extraction from trees](FiniteBounds.lean#L2833) and [construction from profiles](FiniteBounds.lean#L3149)
- [Finite minimization](FiniteBounds.lean#L3218) and [attainment](FiniteBounds.lean#L3244)

## Passing between representations

The middle of the proof represents vertices by finite words describing their route from a chosen root. This makes distances, levels and changes of branches explicit. [Sections 15–18](FiniteBounds.lean#L3336) relate the word representation to Mathlib graphs. In particular, [`translate`](FiniteBounds.lean#L3887) applies the bounds to arbitrary trees, and [`realize_graph`](FiniteBounds.lean#L3900) transfers the two witnesses to simple graphs on `Fin n`. The [final statement](FiniteBounds.lean#L3924) has no assumption that the given tree already has such an encoding.

## How to check the proof

Use the repository **root** with Lean 4.29.0, Lake, Git and Python 3.10 or later. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The first command downloads the compiled libraries. The second builds and replays the module, asks the imported module for the dependencies of its 175 public theorems, and checks the separate restatement.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Diam
python -B verify_finite.py
```

To inspect the individual Lean steps without the Python wrapper, run these commands after fetching the libraries.

```sh
lake build FiniteBounds
lake env leanchecker -v FiniteBounds
lake env lean -DwarningAsError=true ReadBack.lean
```

The [verification record](evidence/finite-verification.json) lists file hashes, run times and all reported dependencies. The [raw reports](evidence/finite-axioms.txt) and [expanded definitions](evidence/finite-readback.txt) are available for comparison. Kernel replay checks the project module against its imports using Lean’s kernel. The recorded run reused local copies of the pinned dependencies.

## Limits of this result

The formal result proves the finite bounds and attainment. The manuscript’s stronger descriptions of all equality cases, its shortcuts for particular diameters and its asymptotic analysis need separate review. The Python program implements an optimization strategy. Its equivalence to the formal definitions has not been proved. Library integrity, the kernel, and the match to the published question still merit independent inspection. Verification does not establish priority.
