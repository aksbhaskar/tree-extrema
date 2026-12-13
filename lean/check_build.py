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


def audit(output):
    results = {}
    for short in NAMES:
        name = "TreeExtrema." + short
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
    command = ["lake", "env", "lean", "-DwarningAsError=true", "TreeExtrema.lean"]
    job = subprocess.run(command, cwd=here, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(job.stdout)
    if job.returncode:
        return job.returncode
    try:
        declared = audit(job.stdout)
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    print(f"Inspected dependencies of {len(declared)} local inequalities.")
    print("The global graph theorems are outside this check.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
