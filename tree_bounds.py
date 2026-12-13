"""Sharp bounds for the general degree-eccentricity index of trees.

Standard library only, Python 3.10+.  Examples:
  python tree_bounds.py 12 4 --a=-1 --b=0.5
  python tree_bounds.py 20 3 --a=-1 --b=1 --edges
  python tree_bounds.py --verify 16
  python tree_bounds.py --check-diameters 250

The first two positional arguments are the order and the EXACT maximum
degree.  The default exponents are -1 and 1.  Rational exponents can be entered as
integers, fractions, decimals or scientific notation. The ordinary solver
uses exact expressions with certified comparison bounds and refuses to guess
if its precision limit is reached. Pass --exact to print the expressions.
The independent --verify grid uses a separate integer and radical-sum check.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache, total_ordering
from math import isqrt, lcm
from typing import NamedTuple


class Witness(NamedTuple):
    score: int | PowerSum
    diameter: int
    edges: tuple[tuple[int, int], ...]


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def _ceil_div(a, b):
    return -((-a) // b)


@lru_cache(maxsize=16384)
def _fractional_power(p, r, bits):
    """Enclose 2**bits * p**r using only integer arithmetic, 0 < r < 1.

    Read the binary expansion of r. After k digits the unprocessed factor
    lies between 1 and p**(1/2**k). Enclose every such root by successive
    square roots and round every product outwards.
    """
    check(p >= 2 and 0 < r < 1 and bits > 0, "bad fractional power")
    unit = 1 << bits
    lo = hi = unit
    left = right = p * unit
    rem, den = r.numerator, r.denominator
    for _ in range(bits):
        left = isqrt(left * unit)
        right = isqrt(right * unit - 1) + 1
        bit, rem = divmod(2 * rem, den)
        if bit:
            lo = lo * left // unit
            hi = _ceil_div(hi * right, unit)
        if rem == 0:
            return lo, hi
    return lo, _ceil_div(hi * right, unit)


@lru_cache(maxsize=32768)
def _monomial_bounds(key, bits):
    unit = 1 << bits
    lo = hi = unit
    for p, r in key:
        x, y = _fractional_power(p, r, bits)
        lo = lo * x // unit
        hi = _ceil_div(hi * y, unit)
    return lo, hi


def _bounds(terms, bits):
    """Outer bounds on a signed linear combination, scaled by 2**bits."""
    low = high = Fraction(0)
    for key, coefficient in terms.items():
        left, right = _monomial_bounds(key, bits)
        if coefficient < 0:
            left, right = right, left
        low += coefficient * left
        high += coefficient * right
    return low, high


@lru_cache(maxsize=None)
def _factors(n):
    """Prime factorization of a positive integer."""
    check(n >= 1, "positive integer expected")
    parts = []
    k = 2
    while k * k <= n:
        if n % k == 0:
            count = 0
            while n % k == 0:
                n //= k
                count += 1
            parts.append((k, count))
        k += 1
    if n > 1:
        parts.append((n, 1))
    return tuple(parts)


def _term(d, e, a, b):
    """Separate integral prime powers from the fractional residual factors."""
    powers = {}
    for base, exponent in ((d, a), (e, b)):
        for p, multiplicity in _factors(base):
            powers[p] = powers.get(p, 0) + multiplicity * exponent
    coefficient = Fraction(1)
    key = []
    for p, r in sorted(powers.items()):
        q, frac = divmod(r, 1)
        coefficient *= Fraction(p) ** q
        if frac:
            key.append((p, frac))
    return PowerSum({tuple(key): coefficient})


# Comparison is deliberately partial at the resource limit. Failure must
# never be interpreted as a tie. Precision is measured in binary places.
_PRECISIONS = (64, 128, 256, 512, 1024, 2048, 4096)


class UnresolvedComparison(ArithmeticError):
    """Even the final enclosing intervals overlap. No decision was made."""


@total_ordering
class PowerSum:
    """Exact sum of rational multiples of products of rational prime powers."""
    __slots__ = ("terms",)

    def __init__(self, terms):
        self.terms = {key: c for key, c in terms.items() if c}

    @staticmethod
    def _as_terms(value):
        if isinstance(value, PowerSum):
            return value.terms
        if isinstance(value, (int, Fraction)):
            return {(): Fraction(value)} if value else {}
        return NotImplemented

    def __add__(self, other):
        rhs = self._as_terms(other)
        if rhs is NotImplemented:
            return NotImplemented
        terms = self.terms.copy()
        for key, c in rhs.items():
            terms[key] = terms.get(key, 0) + c
        return PowerSum(terms)

    __radd__ = __add__

    def __mul__(self, factor):
        if not isinstance(factor, (int, Fraction)):
            return NotImplemented
        return PowerSum({key: c * factor for key, c in self.terms.items()})

    __rmul__ = __mul__

    def compare(self, other):
        rhs = self._as_terms(other)
        if rhs is NotImplemented:
            return NotImplemented
        if self.terms == rhs:
            return 0
        diff = self.terms.copy()
        for key, c in rhs.items():
            diff[key] = diff.get(key, 0) - c
        diff = {key: c for key, c in diff.items() if c}
        if not diff:
            return 0
        if all(c > 0 for c in diff.values()):
            return 1
        if all(c < 0 for c in diff.values()):
            return -1
        for bits in _PRECISIONS:
            low, high = _bounds(diff, bits)
            if low > 0:
                return 1
            if high < 0:
                return -1
        raise UnresolvedComparison(
            f"Overlapping bounds at {_PRECISIONS[-1]} bits. No optimum certified.")

    def __lt__(self, other):
        result = self.compare(other)
        return NotImplemented if result is NotImplemented else result < 0

    def __eq__(self, other):
        result = self.compare(other)
        return NotImplemented if result is NotImplemented else result == 0

    def rounded(self, places=12):
        """Print a decimal only after both rational endpoints round alike."""
        scale = 10 ** places
        for bits in _PRECISIONS:
            low, high = _bounds(self.terms, bits)
            a = round(low * scale / (1 << bits))
            b = round(high * scale / (1 << bits))
            if a == b:
                sign = "-" if a < 0 else ""
                q, r = divmod(abs(a), scale)
                return f"{sign}{q}.{r:0{places}d}" if places else sign + str(q)
        raise UnresolvedComparison("Could not certify the requested decimal rounding.")

    def __str__(self):
        parts = []
        for key, c in sorted(self.terms.items()):
            factors = [f"{p}^({r})" for p, r in key]
            if c != 1 or not factors:
                factors.insert(0, str(c))
            parts.append("*".join(factors))
        return " + ".join(parts) if parts else "0"


def weights(n, a, b):
    """Return a table of exact expressions and scale 1. Use str for decimals."""
    a, b = Fraction(str(a)), Fraction(str(b))
    if not a < 0 < b:
        raise ValueError("Use rational exponents a < 0 and b > 0.")
    w = [[0] * n for _ in range(n)]
    for d in range(1, n):
        for e in range(1, n):
            w[d][e] = _term(d, e, a, b)
    return w, 1


def _grid_weights(n, p, q, places=48):
    """Floor table for --verify only, with a separate interval/tie audit."""
    scale2 = 10 ** (2 * places)
    w = [[0] * n for _ in range(n)]
    for d in range(1, n):
        den = d**p
        for e in range(1, n):
            w[d][e] = isqrt((scale2 * e**q) // den)
    return w


def measure(n, edges):
    """Obtain every eccentricity directly by a separate breadth-first search."""
    check(len(edges) == n - 1, "wrong number of edges")
    adj = [[] for _ in range(n)]
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v, "bad edge")
        adj[u].append(v)
        adj[v].append(u)
    ecc = []
    for root in range(n):
        dist = [-1] * n
        dist[root] = 0
        queue = [root]
        for u in queue:
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        check(len(queue) == n, "disconnected graph")
        ecc.append(max(dist))
    return tuple((len(adj[i]), ecc[i]) for i in range(n))


def score(profile, w):
    return sum(w[d][e] for d, e in profile)


def caterpillar(n, delta, D):
    """Internal spine positions are filled from the two ends inward."""
    edges = [(j, j + 1) for j in range(D)]
    nxt = D + 1
    for i in sorted(range(1, D), key=lambda i: min(i, D - i)):
        take = min(n - nxt, delta - 2)
        edges.extend((i, v) for v in range(nxt, nxt + take))
        nxt += take
        if nxt == n:
            break
    check(nxt == n, "infeasible diameter")
    return tuple(edges)


def upper(n, delta, w):
    if delta <= 2:
        return path(n, w)
    c = delta - 2
    best, best_D = -1, None
    for D in range((n + 2*c - 1) // (c + 1), n - delta + 2):
        remaining = n - D - 1
        value = 2 * w[1][D]
        for j in range(1, D):
            e = D - (j + 1) // 2
            take = min(c, remaining)
            value += w[2 + take][e] + take * w[1][e + 1]
            remaining -= take
        check(remaining == 0, "insufficient spine capacity")
        if value > best:
            best, best_D = value, D
    return Witness(best, best_D, caterpillar(n, delta, best_D))


def path(n, w):
    edges = tuple((i, i + 1) for i in range(n - 1))
    return Witness(score(measure(n, edges), w), n - 1, edges)


def balanced_cost(m, s, e, w):
    q, r = divmod(s, m)
    value = (m - r) * w[1 + q][e]
    return value + (r * w[2 + q][e] if r else 0)


def balanced(m, s):
    q, r = divmod(s, m)
    return [q + 1] * r + [q] * (m - r)


def realize(D, delta, steps):
    """Build two deepest paths first, then place the remaining children.

    steps lists pairs (next level size, whether a cap was forced).
    The first two parents and children on every noncentral level continue
    the two paths, so neither side of the diameter disappears.
    """
    odd = D % 2
    edges = [(0, 1)] if odd else []
    start, m = 0, 1 + odd
    for s, force in steps:
        if m == 1:
            counts = [s]
        elif force:
            counts = [delta - 1] + balanced(m - 1, s - delta + 1)
        else:
            counts = balanced(m, s)
        nxt = start + m
        for j in (0, 1):
            parent = j if m > 1 else 0
            check(counts[parent] > 0, "missing diameter continuation")
            counts[parent] -= 1
            edges.append((start + parent, nxt + j))
        child = nxt + 2
        for idx, count in enumerate(counts):
            for _ in range(count):
                edges.append((start + idx, child))
                child += 1
        check(child == nxt + s, "child count error")
        start, m = nxt, s
    return tuple(edges)


def lower(n, delta, w):
    """Minimize over center levels. Store one linked path per surviving state."""
    if delta <= 2:
        return path(n, w)
    cap = delta - 1
    best = None
    # A degree-delta vertex leaves at least delta-2 vertices off any diameter.
    for D in range(2, n - delta + 2):
        h, odd = divmod(D, 2)
        radius = h + odd
        width = 1 + odd
        states = {(width, width, False): (0, None)}
        for i in range(h):
            e = radius + i
            after = h - i - 1
            new = {}
            for (used, m, hit), (base, history) in states.items():
                max_s = min(n - used - 2*after, delta if m == 1 else m * cap)
                min_s = n - used if after == 0 else 2
                for s in range(min_s, max_s + 1):
                    if m == 1:
                        choices = [(w[s][e], s == delta, False)]
                    else:
                        has_cap = s > (cap - 1) * m
                        choices = [(balanced_cost(m, s, e, w), hit or has_cap, False)]
                        if not hit and not has_cap and s >= cap + 1:
                            cost = w[delta][e] + balanced_cost(m - 1, s - cap, e, w)
                            choices.append((cost, True, True))
                    for cost, reached, force in choices:
                        key = used + s, s, reached
                        val = base + cost
                        if key not in new or val < new[key][0]:
                            new[key] = val, (history, (s, force))
            states = new
            if not states:
                break
        for (used, m, hit), (val, history) in states.items():
            if used == n and hit:
                val += m * w[1][D]
                if best is None or val < best[0]:
                    best = val, D, history
    check(best is not None, "no feasible tree")
    value, D, history = best
    steps = []
    while history is not None:
        history, step = history
        steps.append(step)
    return Witness(value, D, realize(D, delta, reversed(steps)))


def solve(n, delta, w):
    if not ((n, delta) == (2, 1) or n >= 3 and 2 <= delta < n):
        raise ValueError("Require n >= 3 and 2 <= degree < n, or (n,degree) = (2,1).")
    pair = lower(n, delta, w), upper(n, delta, w)
    for witness in pair:
        p = measure(n, witness.edges)
        check(max(d for d, e in p) == delta, "maximum degree mismatch")
        check(max(e for d, e in p) == witness.diameter, "diameter mismatch")
        check(score(p, w) == witness.score, "witness score mismatch")
    check(pair[0].score <= pair[1].score, "extrema reversed")
    return pair


# Independent enumeration by size centroids. This does not use any assumption
# about eccentricity centers, balanced levels, caterpillars or optimality.
@lru_cache(maxsize=None)
def rooted(n):
    return tuple(forests(n - 1, n - 1))


def forests(total, max_size, first=0):
    """Multisets of rooted branches, ordered by size and then type."""
    if total == 0:
        yield ()
        return
    for size in range(min(total, max_size), 0, -1):
        pool = rooted(size)
        for j in range(first if size == max_size else 0, len(pool)):
            for tail in forests(total - size, size, j):
                yield (pool[j],) + tail


def free_trees(n):
    """Each unlabelled tree has one size centroid or two equal halves."""
    def edges_from(forest):
        edges = []
        def put(children, parent):
            for branch in children:
                v = len(edges) + 1
                edges.append((parent, v))
                put(branch, v)
        put(forest, 0)
        return tuple(edges)
    for branches in forests(n - 1, (n - 1) // 2):
        yield edges_from(branches)
    if n % 2 == 0:
        halves = rooted(n // 2)
        for i, left in enumerate(halves):
            for j in range(i, len(halves)):
                yield edges_from(left + (halves[j],))


@lru_cache(maxsize=None)
def radical_term(d, e, p, q):
    """sqrt(e**q/d**p) as a rational coefficient times sqrt(squarefree)."""
    den = d**p
    v = e**q * den
    outside, k = 1, 2
    # All prime factors of v divide d or e.
    while k <= max(d, e):
        while v % (k*k) == 0:
            v //= k*k
            outside *= k
        k += 1
    return v, Fraction(outside, den)


def signature(profile, p, q):
    result = Counter()
    for d, e in profile:
        key, coefficient = radical_term(d, e, p, q)
        result[key] += coefficient
    return result


# Values from https://oeis.org/A000055 for orders 0 through 20.
COUNTS = (1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
          3159, 7741, 19320, 48629, 123867, 317955, 823065)
GRID = ((1, 1), (2, 1), (4, 1), (8, 1), (1, 2), (2, 2),
        (4, 2), (8, 2), (1, 3), (2, 3), (2, 4), (6, 6))


def verify(limit):
    """Compare the two witnesses against all free trees on the test grid.

    Each scaled summand is rounded down with error strictly below one.
    A difference >= n is therefore conclusive. For closer comparisons the
    radical coefficients must match exactly, or the test stops with an error.
    """
    total = cases = 0
    for n in range(2, limit + 1):
        tables, bounds = [], {}
        for p, q in GRID:
            w = _grid_weights(n, p, q)
            exact, _ = weights(n, Fraction(-p, 2), Fraction(q, 2))
            tables.append((p, q, w))
            for delta in ([1] if n == 2 else range(2, n)):
                low, high = solve(n, delta, w)
                labels = tuple(signature(measure(n, tree.edges), p, q)
                               for tree in (low, high))
                certified = solve(n, delta, exact)
                check(labels == tuple(signature(measure(n, tree.edges), p, q)
                                      for tree in certified),
                      ("exact and grid optimizers differ", n, p, q, delta))
                bounds[p, q, delta] = (low.score, high.score, *labels)
                cases += 1
        count = 0
        for edges in free_trees(n):
            profile = measure(n, edges)
            delta = max(d for d, e in profile)
            count += 1
            for p, q, w in tables:
                lo, hi, lo_sig, hi_sig = bounds[p, q, delta]
                val = score(profile, w)
                if val < lo + n:
                    check(signature(profile, p, q) == lo_sig,
                          ("lower bound or precision failure", n, p, q, edges))
                if val > hi - n:
                    check(signature(profile, p, q) == hi_sig,
                          ("upper bound or precision failure", n, p, q, edges))
        check(count == COUNTS[n], ("enumeration count", n, count))
        total += count
        print(f"n={n:2d}   {count:8,d} trees   pass", flush=True)
    print(f"{total:,} trees, {total * len(GRID):,} tree/parameter comparisons,"
          f" {cases:,} pairs of sharp bounds certified.")
    print(f"Exact optimizer and integer-grid witnesses agree on all {cases:,} pairs.")


def quadratic_choices(first, last, step, value):
    """Pick the feasible indices adjacent to each quadratic's maximum.

    All input values must be in a common integer scale. The second
    difference is negative on the arithmetic progression of step 2c.
    """
    for d0 in range(first, min(last + 1, first + step)):
        end = (last - d0) // step
        if end < 2:
            yield d0
            if end:
                yield d0 + step
            continue
        v, u, w = (value(d0 + j * step) for j in range(3))
        second = w - 2*u + v
        check(second < 0, "quadratic lost strict concavity")
        # The vertex in units of step is 1/2 - (u-v)/second.
        j = (2*(u - v) - second) // (-2*second)
        yield d0 + step * max(0, min(end, j))
        if 0 <= j < end:
            yield d0 + step * (j + 1)


def check_diameters(limit):
    """Exact independent check for a=-1, b=1, including tied diameters."""
    if limit < 4:
        raise ValueError("The diameter test starts at order four.")
    tested = ties = direct = 0
    for delta in range(3, limit):
        c = delta - 2
        unit = lcm(*range(1, delta + 1))
        inv = [0] + [unit // d for d in range(1, delta + 1)]
        extra = [s * unit + inv[s + 2] - inv[2] for s in range(c + 1)]
        for n in range(delta + 1, limit + 1):
            start = (n + 2*c - 1) // (c + 1)
            end = n - delta + 1
            def value(D):
                q, r = divmod(n - D - 1, c)
                base = 2*D*unit + inv[2]*(D*(D-1) - D*D//4)
                return (base + extra[c]*(q*D - (q+1)**2//4)
                        + extra[r]*(D - (q+2)//2) + (n - D - 1)*unit)
            all_vals = {D: value(D) for D in range(start, end + 1)}
            if n <= 60:
                for D, val in all_vals.items():
                    # Count each vertex on the spine and every added leaf.
                    counts = [0] * (D + 1)
                    for u, v in caterpillar(n, delta, D)[D:]:
                        check(v > D, "unexpected leaf label")
                        counts[u] += 1
                    total = 2*D*unit
                    for i in range(1, D):
                        e, t = max(i, D - i), counts[i]
                        total += inv[2+t]*e + unit*t*(e+1)
                    check(total == val, ("diameter formula", n, delta, D))
                    direct += 1
            m = max(all_vals.values())
            maxima = {D for D, v in all_vals.items() if v == m}
            candidates = set(quadratic_choices(start, end, 2*c, value))
            check(len(candidates) <= 4*c and maxima <= candidates,
                  ("lost maximizing diameter", n, delta, maxima, candidates))
            tested += 1
            ties += len(maxima) > 1
    print(f"{tested:,} (n, degree) cases passed through n={limit}, "
          f"including {ties:,} with ties. {direct:,} direct summation checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("delta", type=int, nargs="?")
    parser.add_argument("--a", default="-1", help="negative rational, default -1")
    parser.add_argument("--b", default="1", help="positive rational, default 1")
    parser.add_argument("--exact", action="store_true", help="also print exact expressions")
    parser.add_argument("--edges", action="store_true", help="print both trees with 0-based labels")
    parser.add_argument("--verify", type=int, metavar="MAX_N", choices=range(2, 21))
    parser.add_argument("--check-diameters", type=int, metavar="MAX_N")
    args = parser.parse_args()
    if args.check_diameters is not None:
        check_diameters(args.check_diameters)
        return
    if args.verify:
        verify(args.verify)
        return
    if args.n is None or args.delta is None or args.n < 2:
        parser.error("provide n and delta, or --verify MAX_N")
    try:
        w, _ = weights(args.n, args.a, args.b)
        pair = solve(args.n, args.delta, w)
        displayed = [t.score.rounded() for t in pair]
    except (ValueError, ZeroDivisionError, UnresolvedComparison) as exc:
        parser.error(str(exc))
    print(f"n={args.n}, maximum degree={args.delta}, a={args.a}, b={args.b}")
    for label, result, value in zip(("Minimum", "Maximum"), pair, displayed):
        leaves = sum(d == 1 for d, e in measure(args.n, result.edges))
        print(f"{label}  {value}   "
              f"diameter={result.diameter}   leaves={leaves}")
        if args.exact:
            print("  " + str(result.score))
        if args.edges:
            print("  " + "  ".join(f"{u}-{v}" for u, v in result.edges))
    print("Comparisons certified for these rational inputs. Decimals rounded to 12 places.")


if __name__ == "__main__":
    main()
