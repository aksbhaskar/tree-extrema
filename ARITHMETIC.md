# What the checks establish

The paper's finite claims concern **all** real $a<0<b$ and every allowed order and maximum degree. Three different checks probe the proof and implementation. Each has a different scope.

## 1. Local sign deductions

[check_inequalities.py](check_inequalities.py) manipulates integer polynomials in formal variables. A recorded sign means either $P\ge0$ or $P>0$. It multiplies and adds nonnegative quantities, checks exact polynomial identities, permits cancellation of strictly positive factors, and treats a square as nonnegative. A sum is recorded as strict when at least one summand is strict. A product is recorded as strict when every factor is strict.

The checker trusts the ordered-real rules and three facts about $t^r$ on positive inputs. It is positive, it preserves products, and it preserves order for $r>0$ while reversing order for $r<0$. It uses $1^r=1$. Each comparison of products of powers is matched to a previously proved comparison of products of bases in the same exponent family. The code does not implement a formal theory of real numbers or verify its own rules. Its hypotheses and target expressions must be read together with the paper.

| Strict inequality checked | Use |
| --- | --- |
| $g(e)<2g(D)$ under $e>0$ and $e+1\le D\le2e$ | Compare eccentricity increments, including $0<b<1$. |
| Positive gain for the leaf move's lower estimate when $s\ge1$ and $w>0$ | Apply with $w=(s+1)^a$. |
| $(x+1)^a+(y-1)^a<x^a+y^a$ for $x>0$ and $y>x+1$ | Balance child counts while respecting the designated vertex. |
| $M(e+1,t)>M(e,t)$ for $e\ge1$ and $t\ge0$ | Sort larger groups toward the two ends. |
| $M(e,t+1)>M(e,t)$ for $e>0$ and $t\ge0$ | Fill the first partial group before the next one. |
| $2^a-3^a<1/4$ | Bound the first degree-weight drop used in the diameter shortcut. |

The [sign log](evidence/inequalities.txt) reports those six checks. The two monotonicity checks specialize the increment and transfer deductions. For eccentricity monotonicity, a drop below $1/2$ already suffices. The sharper $1/4$ estimate has its own proof.

## 2. Graph transformations through order 20

[audit_trees.py](audit_trees.py) uses the main program's size-centroid enumeration. It recomputes all distances, splits at the eccentricity center for a canonical parenthesis encoding, rejects duplicate codes, and matches the count at each order with [OEIS A000055](https://oeis.org/A000055). The separate Prüfer test in [tests](tests/test_independent.py) uses a different enumeration.

For the upper bound, it selects one longest path in each non-path tree. When there is an off-path nonleaf, it selects a deepest such vertex, moves its leaf children to one endpoint and measures the resulting graph again. It verifies the full degree swap, exact diameter increase, unchanged or increased eccentricities of unmoved vertices, and eccentricities of the endpoints and moved leaves. When all off-path vertices are leaves, it sorts the counts, concentrates them, checks the equality case up to reflection and checks coverage of the feasible diameters.

For the lower bound, it enumerates every admissible marked list, constructs a witness and independently validates the assigned degrees by repeatedly giving a child to a currently least-loaded parent. In the designated group it first fills the designated parent. For each actual tree it then tries every possible marked *level*, checking that legal unit transfers lead to precisely these target degrees. Finally it checks that every admissible marked list was encountered.

[The full log](evidence/structure.txt) covers 19 paths, 131,820 other caterpillars, and 1,214,184 trees requiring a move. Among the caterpillars there is exactly one canonical tree per feasible triple $(n,\Delta,D)$ up to isomorphism, for 706 triples. The lower check covers 46,983 distinct marked profiles and 1,954,962 tree/mark combinations. The graph audit samples no exponents. Its finite coverage does not imply the result for larger orders.

## 3. Comparing rational exponents without false ties

The default solver in [tree_bounds.py](tree_bounds.py) accepts integers, ratios, decimals and scientific notation. An input such as `1/3` means that exact rational number. A finite decimal denotes the exact decimal entered.

Factor both degree and eccentricity into primes. Each prime has exponent $a v_p(d)+b v_p(e)$. Move its integer part into a rational coefficient. A score becomes a sum of rational coefficients times products of $p^r$ with $0<r<1$. Identical products are grouped. Matching all coefficients **proves** equality. Different lists of coefficients alone never establish inequality.

For a comparison, subtract these lists and enclose the remaining products in rational intervals. At precision $k$, put $S=2^k$ and write $r=\sum_{i=1}^k r_i 2^{-i}+\varepsilon$ with $r_i\in\{0,1\}$ and $0\le\varepsilon<2^{-k}$. Starting with $p$, repeated square roots bound $p^{2^{-i}}$. If $L\le Sx\le H$ for $x>0$, then

$$
\lfloor\sqrt{LS}\rfloor\le S\sqrt{x}\le \lceil\sqrt{HS}\rceil.
$$

All endpoints use integer square roots. Multiply by the factors whose bits are one and round outwards. The remaining factor $p^\varepsilon$ lies between 1 and $p^{2^{-k}}$. Multiplication by a negative coefficient reverses the interval endpoints.

The solver accepts a strict comparison only if the difference is separated from zero. It doubles precision from 64 to 4,096 binary places and stops with an explicit error if still undecided. This strategy needs no conjecture about linear independence of radicals. Printing a decimal also requires both endpoints to round to exactly the same value.

### A six-vertex regression case

Set $n=6$, $\Delta=3$, $a=-1$ and $b=10^{-65}$. The old fixed-point method rounded distinct scores to the same value. It chose a tree with the degree-three vertex next to the center. The corrected tree puts that vertex at the center. Both have diameter four.

| Tree | Degree and eccentricity pairs, with repetitions |
| --- | --- |
| Earlier choice | $(2,2),(3,3),(2,3),(1,4),(1,4),(1,4)$ |
| Corrected minimum | $(3,2),(2,3),(2,3),(1,3),(1,4),(1,4)$ |

Subtracting the second score from the first gives

$$
(4^b-3^b)-\frac{3^b-2^b}{6}=g(3)-\frac{g(2)}6>0
$$

by the increment bound $g(2)<2g(3)$. The gap is approximately $2.2010455443\cdot10^{-66}$. The two scores print identically at twelve places. For this example the tests also enumerate all eligible trees to verify global optimality. A second regression case has $n=7$, $\Delta=3$, $a=-10^{-65}$ and $b=10^{-65}$. The maximizing diameter is five, while the old calculation selected four.

```sh
python tree_bounds.py 6 3 --a=-1 --b=1e-65 --edges
python tree_bounds.py 7 3 --a=-1e-65 --b=1e-65 --edges
python -B -m unittest discover -s tests -v
```

The twelve-pair exhaustive grid uses a separate method. It floors scaled square roots with an explicit error bound, resolves overlap by matching radical coefficients and now checks that the new optimizer and the grid witnesses have exactly matching radical sums. The six- and seven-vertex regressions lie outside that grid.

## Limits

The checks test reproducibility and the stated local deductions. The [Lean proof](FINITE-PROOF.md) covers both finite bounds and attainment. The statements and their interpretation still require independent review.
