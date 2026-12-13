"""Small, exact checks of the finite bounds, separate from the paper's search.

The oracle uses labelled trees and Floyd-Warshall distances. It calls none
of the solver's generation, measurement, scoring or rounding routines.
Run from the repository root with python -m unittest discover -s tests -v.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
import unittest

import tree_bounds as tb


def decode(word):
    """Decode a Prüfer word on 0,...,n-1 by removing the least leaf."""
    n = len(word) + 2
    degree = [1] * n
    for v in word:
        degree[v] += 1
    for v in word:
        leaf = degree.index(1)
        degree[leaf] = 0
        degree[v] -= 1
        yield (leaf, v)
    u, v = (i for i, d in enumerate(degree) if d)
    yield (u, v)


def inspect_tree(n, edges):
    """Check the witness and compute all degrees and eccentricities."""
    inf = n + 1
    dist = [[inf] * n for _ in range(n)]
    deg = [0] * n
    for i in range(n):
        dist[i][i] = 0
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n) or dist[x][y] != inf:
            raise AssertionError(("bad or repeated edge", x, y))
        dist[x][y] = dist[y][x] = 1
        deg[x] += 1
        deg[y] += 1
    if sum(deg) != 2 * (n - 1):
        raise AssertionError("edge count does not equal n - 1")
    for k in range(n):
        for row in dist:
            for j, via in enumerate(dist[k]):
                candidate = row[k] + via
                if candidate < row[j]:
                    row[j] = candidate
    ecc = list(map(max, dist))
    if max(ecc) >= inf:
        raise AssertionError("disconnected witness")
    return list(zip(deg, ecc))


def level_sizes(budget):
    """All possibly empty sequences with entries >= 2 and sum <= budget."""
    yield ()
    for k in range(2, budget + 1):
        for suffix in level_sizes(budget - k):
            yield (k,) + suffix


def profiles(limit):
    """Enumerate the marked lists in Section 2, including redundant marks."""
    for parity in (0, 1):
        for tail in level_sizes(limit - 1 - parity):
            sizes = (1 + parity,) + tail
            for delta in range(3, sum(sizes)):
                for mark in range(len(tail)):
                    for i, (m, s) in enumerate(zip(sizes, tail)):
                        cap = delta if m == 1 else (delta - 1) * m
                        if s > cap or (i == mark and s < delta):
                            break
                    else:
                        yield sizes, delta, mark


class IndependentChecks(unittest.TestCase):
    def test_all_labelled_trees(self):
        """Compare both extrema for all 18,248 labelled trees through n=7."""
        total = 0
        for n in range(2, 8):
            unit = lcm(*range(1, n))
            expected = {}
            for word in product(range(n), repeat=n - 2):
                data = inspect_tree(n, decode(word))
                delta = max(d for d, _ in data)
                for power in (1, 2):
                    value = sum((e * (unit // d)) ** power for d, e in data)
                    key = delta, power
                    lo, hi = expected.get(key, (value, value))
                    expected[key] = min(lo, value), max(hi, value)
                total += 1
            self.assertEqual(len(expected), 2 * max(1, n - 2))
            for (delta, power), pair in expected.items():
                # The whole score is scaled by unit**power. No floating point.
                table = [[0] * n] + [
                    [(e * unit // d) ** power for e in range(n)]
                    for d in range(1, n)
                ]
                for bound, tree in zip(pair, tb.solve(n, delta, table), strict=True):
                    data = inspect_tree(n, tree.edges)
                    self.assertEqual(max(d for d, _ in data), delta)
                    self.assertEqual(max(e for _, e in data), tree.diameter)
                    self.assertEqual(tree.score, bound, (n, delta, power))
                    self.assertEqual(sum(table[d][e] for d, e in data), bound)
        self.assertEqual(total, 18248)

    def test_every_marked_profile_through_12(self):
        """Check the construction even for profiles the optimum would skip."""
        seen = Counter()
        for sizes, delta, mark in profiles(12):
            n = sum(sizes)
            h = len(sizes) - 1
            parity = sizes[0] - 1
            radius = h + parity
            diameter = 2 * h + parity
            steps = [(s, i == mark) for i, s in enumerate(sizes[1:])]
            data = inspect_tree(n, tb.realize(diameter, delta, steps))
            self.assertEqual(max(d for d, _ in data), delta)
            self.assertEqual(max(e for _, e in data), diameter)
            self.assertEqual(Counter(e for _, e in data),
                             {radius + i: m for i, m in enumerate(sizes)})
            for i, m in enumerate(sizes):
                degrees = [d for d, e in data if e == radius + i]
                if i == mark:
                    self.assertIn(delta, degrees)
                    degrees.remove(delta)
                if degrees:
                    self.assertLessEqual(max(degrees) - min(degrees), 1)
            seen[parity] += 1
        self.assertEqual(seen, {0: 298, 1: 224})

    def test_paper_example(self):
        """Reconstruct the two radical expressions without a decimal tolerance."""
        table, _ = tb.weights(12, -1, "0.5")
        low, high = tb.solve(12, 4, table)
        self.assertEqual((low.diameter, high.diameter), (4, 9))

        def coefficients(tree):
            # Eccentricities in this example are <= 9.
            parts = Counter()
            for d, e in inspect_tree(12, tree.edges):
                root = 3 if e == 9 else (2 if e % 4 == 0 else 1)
                parts[e // (root * root)] += Fraction(root, d)
            return dict(parts)

        self.assertEqual(coefficients(low),
                         {1: 14, 2: Fraction(1, 4), 3: Fraction(3, 2)})
        self.assertEqual(coefficients(high),
                         {1: 12, 2: Fraction(3, 2), 5: 1, 6: 1, 7: 1})


if __name__ == "__main__":
    unittest.main()
