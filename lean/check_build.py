"""Run on a Lean-enabled machine, in the lean directory, after lake build.

This wrapper checks the printed declarations. It assumes a trusted compiler,
imports and source tree. A reviewer must still examine the theorem statements.
"""
from pathlib import Path
import re
import subprocess
import sys

NAMES = ("increment_lt_double", "endpoint_gain", "balance_transfer",
         "drop_quarter", "marginal_degree", "marginal_distance")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "TreeExtrema": ("TreeExtrema", NAMES),
    "SpineGeometry": ("TreeExtrema.Geometry", (
        "eccentricity_eq", "center_level_eq", "leaf_branch_exists", "move_bijection",
        "moved_diameter", "child_exchange", "retained_nondecrease",
        "branch_eccentricity", "endpoint_eccentricities")),
    "CenterProfiles": ("TreeExtrema.Profiles", (
        "parent_in_range", "single_root", "two_arms", "split_feasible", "marked_feasible", "unmarked_links",
        "marked_links", "even_center", "odd_center")),
    "AllocationBounds": ("TreeExtrema.Allocation", (
        "merge_sites", "packed_upper", "packed_attained", "balanced_lower",
        "balanced_attained")),
    "LeafEvaluation": ("TreeExtrema.LeafEvaluation", ("rest_le", "leaf_move_strict")),
}


def audit(output, namespace="TreeExtrema", names=NAMES):
    results = {}
    for short in names:
        name = namespace + "." + short
        pattern = (r"'" + re.escape(name) + r"'\s+"
                   r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
        matches = list(re.finditer(pattern, output))
        if len(matches) != 1:
            raise ValueError(f"Expected exactly one dependency report for {name}.")
        contents = matches[0].group(1)
        deps = {v.strip() for v in contents.split(",")} if contents else set()
        if deps - ALLOWED:
            raise ValueError(f"{name} has unexpected dependencies {sorted(deps - ALLOWED)}")
        results[name] = sorted(deps)
    return results


def main():
    here = Path(__file__).resolve().parent
    declared = {}
    for module, (namespace, names) in MODULES.items():
        command = ["lake", "env", "lean", "-DwarningAsError=true", module + ".lean"]
        job = subprocess.run(command, cwd=here, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        print(job.stdout)
        if job.returncode:
            return job.returncode
        try:
            declared.update(audit(job.stdout, namespace, names))
        except ValueError as error:
            print(error, file=sys.stderr)
            return 1
    print(f"Inspected dependencies of {len(declared)} declarations in {len(MODULES)} modules.")
    print("Both full extremal theorems remain outside this check.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
