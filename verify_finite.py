"""Rebuild the finite bounds, replay the module and check its public statements.

Requires Python 3.10 or later, Lean and Lake. Run at the repository root.
The Lean files and the Lake manifest are the only project inputs.
"""
from __future__ import annotations

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
LAKE = ["lake", "--no-ansi"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = ["TreeExtrema.problem31", "TreeExtrema.problem31_edge"]
MATHLIB = "8a178386ffc0f5fef0b77738bb5449d50efeea95"
HEADER = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
)


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def listed(source: str) -> list[str]:
    """Cross-check the explicit list against this file's namespace structure."""
    forbidden = re.search(
        r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern)\b",
        source,
    )
    if forbidden:
        raise ValueError(f"Unexpected token {forbidden.group()}")
    names = []
    namespaces = []
    for line in source.splitlines():
        if match := re.fullmatch(r"namespace ([.\w]+)", line):
            namespaces.append(match[1])
        elif match := re.fullmatch(r"end ([.\w]+)", line):
            require(bool(namespaces) and namespaces.pop() == match[1], "Namespace mismatch")
        elif match := re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\w+)", line):
            names.append(".".join(namespaces + [match[1]]))
    require(not namespaces, "Unclosed namespace")
    require(len(set(names)) == len(names) == 175, "Unexpected public theorem list")
    require(names[-2:] == MAIN, "Missing main theorems")
    reports = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(reports == names, "The dependency reports and the theorem list differ")
    return names


def audit(text: str, expected: list[str]) -> dict[str, list[str]]:
    checked = {}
    for line in text.splitlines():
        match = HEADER.fullmatch(line.strip())
        if not match:
            if "axioms" in line or "sorryAx" in line:
                raise ValueError(f"Unrecognized report {line}")
            continue
        name, raw = match.groups()
        require(name not in checked, f"Duplicate report for {name}")
        deps = [word.strip() for word in raw.split(",")] if raw else []
        require(set(deps) <= ALLOWED, f"Unapproved dependency for {name} {deps}")
        checked[name] = deps
    require(list(checked) == expected, "Missing, additional or out-of-order dependency reports")
    return checked


def run(*args: str) -> str:
    print("Running lake", *args, flush=True)
    result = subprocess.run(LAKE + list(args), cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    if result.returncode != 0:
        print(result.stdout, file=sys.stderr)
        raise ValueError(f"Lake stopped with exit code {result.returncode}")
    return result.stdout


def fingerprint() -> dict[str, str]:
    files = ("FiniteBounds.lean", "ReadBack.lean", "lakefile.toml", "lean-toolchain",
             "lake-manifest.json")
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in files}


def main() -> int:
    before = fingerprint()
    text = (ROOT / "FiniteBounds.lean").read_text(encoding="utf-8")
    names = listed(text)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    revisions = [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"]
    require(revisions == [MATHLIB], "Unexpected Mathlib revision")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.29.0",
            "Unexpected toolchain pin")
    version = run("env", "lean", "--version")
    require("Lean (version 4.29.0," in version, "Unexpected Lean version")
    run("build", "FiniteBounds")
    replay = run("env", "leanchecker", "-v", "FiniteBounds")
    require("replaying FiniteBounds" in replay.splitlines(), "No FiniteBounds replay reported")
    # Ask Lean about the imported declarations, even when Lake reused a saved build.
    with TemporaryDirectory(dir=ROOT / ".lake") as directory:
        checks = Path(directory) / "Dependencies.lean"
        body = "import FiniteBounds\n" + "".join(f"#print axioms {name}\n" for name in names)
        checks.write_text(body, encoding="utf-8", newline="\n")
        reports = run("env", "lean", "-DwarningAsError=true", str(checks.relative_to(ROOT)))
    audited = audit(reports, names)
    restatement = run("env", "lean", "-DwarningAsError=true", "ReadBack.lean")
    other = audit(restatement, MAIN + ["restated"])
    require(all(other[n] == audited[n] for n in MAIN), "Read-back reports disagree")
    require(before == fingerprint(), "Inputs changed during verification")
    print("PASS. Lean 4.29.0 built and replayed FiniteBounds.")
    print(f"Verified dependencies for {len(audited)} public theorems and the separate restatement.")
    print("FiniteBounds.lean SHA-256", before["FiniteBounds.lean"])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(f"Verification stopped. {error}")
