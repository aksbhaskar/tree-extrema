"""Checks of the audit code. These tests do not run Lean."""
import unittest

from verify_finite import MAIN, ROOT, audit, listed


class FiniteAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = (ROOT / "FiniteBounds.lean").read_text(encoding="utf-8")

    def test_list_matches_public_theorems(self):
        names = listed(self.source)
        self.assertEqual(names[-2:], MAIN)
        self.assertEqual(len(names), 175)
        self.assertIn("TreeExtrema.Graph.translate", names)
        self.assertIn("TreeExtrema.Graph.realize_graph", names)

    def test_missing_and_unchecked_inputs(self):
        for change in [self.source.replace("#print axioms " + MAIN[0] + "\n", ""),
                       self.source.replace("theorem problem31 ", "theorem changed "),
                       self.source + "\naxiom extra : False\n",
                       self.source + "\ntheorem extra : False := by sorry\n"]:
            with self.assertRaises(ValueError):
                listed(change)

    def test_dependencies(self):
        first = f"'{MAIN[0]}' does not depend on any axioms"
        last = f"'{MAIN[1]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        good = first + "\n" + last
        self.assertEqual(audit(good, MAIN)[MAIN[0]], [])
        self.assertEqual(len(audit(good, MAIN)[MAIN[1]]), 3)
        for text in [first, last, last + "\n" + first, good + "\n" + last,
                     good.replace("propext", "sorryAx"), good.replace("Quot.sound", "unverified"),
                     good + "\n'unlisted' does not depend on any axioms"]:
            with self.assertRaises(ValueError):
                audit(text, MAIN)


if __name__ == "__main__":
    unittest.main()
