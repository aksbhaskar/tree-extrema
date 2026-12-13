"""Positive and negative controls for arithmetic proof steps and score ordering."""
from fractions import Fraction
from math import isqrt
from unittest import TestCase, mock

import audit_trees as audit
import check_inequalities as ci
import tree_bounds as tb


class SignChecks(TestCase):
    def test_all_goals(self):
        for proof, goals in ((ci.gain, ("increment", "endpoint gain")),
                             (ci.balance, ("transfer",)),
                             (ci.eccentricity_step, ("eccentricity step",)),
                             (ci.load_step, ("load step",)),
                             (ci.drop_quarter, ("quarter",))):
            obj = proof()
            for name in goals:
                self.assertTrue(obj.facts[name].strict)

    def test_reject_bad_algebra(self):
        x = ci.var("x")
        c = ci.Check({"x": (x, False)})
        with self.assertRaises(ValueError):
            c.add("wrong expansion", x * x - 1, ("x", "x"), "one")
        with self.assertRaises(ValueError):
            c.cancel("bad division", 1, "x", "x")
        with self.assertRaises(ValueError):
            c.match("x", x, strict=True)
        with self.assertRaises(ValueError):
            c.power("undefined", "x", "h")

    def test_reject_bad_lifts(self):
        c = ci.Check({})
        c.add("two", 2, "one", "one")
        h1 = c.power("h1", "one", "h")
        h2 = c.power("h2", "two", "h")
        c.power("f2", "two", "f")
        with self.assertRaises(ValueError):
            c.lift("mixed", "one", ["h1"], ["f2"])
        with self.assertRaises(ValueError):
            c.lift("reversed", "one", ["h2"], ["h1"])
        c.lift("valid", "one", ["h1"], ["h2"])
        c.match("valid", h1 - h2)
        with self.assertRaises(ValueError):
            c.match("valid", h2 - h1)

    def test_reject_missing_gap(self):
        e, D = ci.var("e"), ci.var("D")
        c = ci.Check({"e": (e, True), "gap": (D - e, False),
                      "half": (2 * e - D, False)})
        with self.assertRaises(ValueError):
            ci.increments(c, e, D)


class CertifiedComparisons(TestCase):
    def test_enclose_fractional_powers_by_integer_powering(self):
        # A check independent of the repeated-square-root implementation.
        for p in (2, 3, 5, 7, 11, 19):
            for denominator in range(2, 19):
                for numerator in range(1, denominator):
                    r = Fraction(numerator, denominator)
                    for bits in (3, 13, 64, 128):
                        low, high = tb._fractional_power(p, r, bits)
                        target = p ** numerator * (1 << (bits * denominator))
                        self.assertLessEqual(low ** denominator, target)
                        self.assertGreaterEqual(high ** denominator, target)

    def test_six_vertex_false_tie(self):
        # In the original implementation the root at 0 had degree 2.
        # Its excess equals (4^b - 3^b) - (3^b - 2^b)/6, strictly positive.
        old = ((0, 1), (0, 2), (1, 3), (2, 4), (1, 5))
        w, _ = tb.weights(6, "-1", "1e-65")
        low, _ = tb.solve(6, 3, w)
        former = tb.score(tb.measure(6, old), w)
        self.assertEqual(former.rounded(), low.score.rounded())
        self.assertGreater(former, low.score)
        self.assertEqual(sorted(tb.measure(6, low.edges)),
                         [(1, 3), (1, 4), (1, 4), (2, 3), (2, 3), (3, 2)])
        # Check the decision by scanning every eligible tree.
        eligible = [tb.measure(6, t) for t in tb.free_trees(6)]
        self.assertEqual(low.score, min(tb.score(t, w) for t in eligible
                                        if max(d for d, e in t) == 3))

    def test_seven_vertex_false_tie(self):
        w, _ = tb.weights(7, "-1e-65", "1e-65")
        low, high = tb.solve(7, 3, w)
        self.assertEqual(low.score.rounded(), high.score.rounded())
        self.assertLess(low.score, high.score)
        self.assertEqual(high.diameter, 5)
        values = [tb.score(t, w) for t in map(lambda x: tb.measure(7, x), tb.free_trees(7))
                  if max(d for d, e in t) == 3]
        self.assertEqual((low.score, high.score), (min(values), max(values)))

    def test_never_guess_at_limit(self):
        w, _ = tb.weights(6, "-1", "1e-65")
        with mock.patch.object(tb, "_PRECISIONS", (32,)):
            with self.assertRaises(tb.UnresolvedComparison):
                _ = w[1][2] < w[1][3]

    def test_exact_ties(self):
        w, scale = tb.weights(13, "-1/2", "1/2")
        self.assertEqual(scale, 1)
        self.assertEqual(w[3][12], 2)
        self.assertEqual(w[2][1] * 2, w[1][2])
        self.assertEqual(w[1][2] + w[1][8], 3 * w[1][2])
        self.assertEqual(w[3][6], w[1][2])

    def test_reference_grid_by_direct_nth_root(self):
        # Independent floors for e^(q/k)/d^(p/k) using binary search.
        scale = 10 ** 32
        def root(p, q, k, d, e):
            z = e ** q * scale ** k // d ** p
            if k == 2:
                return isqrt(z)
            lo, hi = 0, 1 << ((z.bit_length() + k - 1) // k)
            while hi - lo > 1:
                m = (lo + hi) // 2
                if m ** k > z:
                    hi = m
                else:
                    lo = m
            return lo
        for p, q, k in ((1, 2, 3), (3, 1, 4), (2, 7, 5), (4, 9, 7), (1, 3, 2)):
            for n in range(4, 11):
                w, _ = tb.weights(n, Fraction(-p, k), Fraction(q, k))
                floor = {(d, e): root(p, q, k, d, e)
                         for d in range(1, n) for e in range(1, n)}
                for (d, e), z in floor.items():
                    self.assertGreaterEqual(w[d][e] * scale, z)
                    self.assertLess(w[d][e] * scale, z + 1)
                pool = [tb.measure(n, edges) for edges in tb.free_trees(n)]
                for delta in range(2, n):
                    pair = tb.solve(n, delta, w)
                    eligible = [t for t in pool if max(d for d, e in t) == delta]
                    values = [tb.score(t, w) for t in eligible]
                    self.assertEqual((pair[0].score, pair[1].score),
                                     (min(values), max(values)))
                    sums = [sum(floor[v] for v in t) for t in eligible]
                    for witness, extreme in zip(pair, [min(sums), max(sums)]):
                        value = sum(floor[v] for v in tb.measure(n, witness.edges))
                        self.assertLess(abs(value - extreme), n)


class StructuralChecks(TestCase):
    def test_audit_through_10(self):
        rows = [audit.audit_order(n)[1] for n in range(2, 11)]
        self.assertEqual(sum(r["trees"] for r in rows), 200)
        self.assertEqual(sum(r["profiles"] for r in rows), 150)
        self.assertEqual(sum(r["moves"] for r in rows), 49)
        self.assertEqual(sum(r["spines"] for r in rows), 142)

    def test_invalid_edges(self):
        with self.assertRaises(AssertionError):
            audit.distances(4, [(0, 1), (1, 2), (2, 0)])

    def test_invalid_rebalancing(self):
        # Deliberately drop the force flag. Some trees lose the required cap.
        original = tb.realize
        def broken(diameter, delta, steps):
            return original(diameter, delta, [(s, False) for s, _ in steps])
        with mock.patch.object(tb, "realize", broken):
            with self.assertRaises(AssertionError):
                audit.validate_constructions(6)
