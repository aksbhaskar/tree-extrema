"""Test the dependency-log parser with synthetic fixtures only.

These tests never run Lean. Their success is not evidence for a Lean theorem.
"""
import unittest
from pathlib import Path
import re

from lean.check_build import NAMES, audit


class LeanLogTests(unittest.TestCase):
    @staticmethod
    def sample():
        return "\n".join(
            f"'TreeExtrema.{n}' depends on axioms: [propext, Classical.choice,\n Quot.sound]"
            for n in NAMES
        )

    def test_coverage(self):
        text = (Path(__file__).parents[1] / "lean/TreeExtrema.lean").read_text(encoding="utf8")
        declarations = re.findall(r"^theorem (\w+)", text, flags=re.MULTILINE)
        reports = re.findall(r"^#print axioms TreeExtrema\.(\w+)", text, flags=re.MULTILINE)
        self.assertEqual(tuple(reports), NAMES)
        self.assertEqual(set(declarations), set(NAMES))
        self.assertEqual(len(audit(self.sample())), 6)

    def test_reject_incomplete_reports(self):
        with self.assertRaises(ValueError):
            audit(self.sample().replace("endpoint_gain", "other_name"))
        with self.assertRaises(ValueError):
            audit(self.sample() + "\n" + self.sample())

    def test_reject_unsupported_axiom(self):
        for ax in ("sorryAx", "MyNewAxiom", "Lean.ofReduceBool"):
            with self.subTest(axiom=ax):
                with self.assertRaises(ValueError):
                    audit(self.sample().replace("propext", ax, 1))
