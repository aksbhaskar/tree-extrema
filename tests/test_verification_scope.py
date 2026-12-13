"""Regression checks for the list of audited Lean declarations."""
from pathlib import Path
import re
import unittest

from lean.check_build import MODULES, audit


class VerificationScope(unittest.TestCase):
    def test_module_coverage(self):
        directory = Path(__file__).resolve().parents[1] / "lean"
        self.assertEqual({p.stem for p in directory.glob("*.lean")}, set(MODULES))
        for module, (namespace, names) in MODULES.items():
            with self.subTest(module=module):
                source = (directory / (module + ".lean")).read_text(encoding="utf8")
                expected = [namespace + "." + name for name in names]
                self.assertEqual(re.findall(r"^#print axioms (\S+)", source, re.M), expected)
                self.assertEqual(set(re.findall(r"^theorem (\w+)", source, re.M)), set(names))
                self.assertNotRegex(source, r"\b(sorry|admit|axiom|native_decide)\b")

    def test_reject_missing_and_extra_dependencies(self):
        for namespace, names in MODULES.values():
            reports = [
                f"'{namespace}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in names
            ]
            self.assertEqual(len(audit("\n".join(reports), namespace, names)), len(names))
            for bad in (reports[1:], [*reports, reports[0]],
                        [reports[0].replace("propext", "sorryAx"), *reports[1:]]):
                with self.assertRaises(ValueError):
                    audit("\n".join(bad), namespace, names)


if __name__ == "__main__":
    unittest.main()
