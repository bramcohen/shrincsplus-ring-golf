"""Regenerate the Alias29 fee search cell lists and keep their original checks."""
from __future__ import annotations

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintCost"
BASE = "Alias29Cost"
IMPORT = f"import {HELPER}\n"
VECTOR = re.compile(r"def v(\d+) : List Nat := (\[\d+(?:, \d+)*\])")
CHILD = r"(?:tips|\(full 200 v\d+\))"
PROOF = re.compile(
    rf"theorem lev(\d+) : lev (\d+) (\d+) (\d+) ({CHILD}) ({CHILD}) v(\d+) = true ∧ "
    r"(\d+) < \(full 200 v(\d+)\).length := by decide \+kernel"
)


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def source(i: int) -> str:
    return (ROOT / f"{BASE}{i}.lean").read_text(encoding="utf8")


def generate(i: int, audit: bool = False) -> tuple[str, str]:
    """Take parameters only from the lev statements, never from the old lists."""
    original = source(i)
    lines = original.splitlines()
    require(lines[0] == "import Alias29SearchCost", "unexpected import")
    tips = re.fullmatch(r"def tips := List.replicate (\d+) S", lines[6])
    require(tips is not None, "expected tips")
    bounds = {"tips": int(tips[1]) - 1}
    rebuilt = lines.copy()
    comparisons = []
    for j, line in enumerate(lines):
        vector = VECTOR.fullmatch(line)
        if not vector:
            continue
        h = PROOF.fullmatch(lines[j+1])
        require(h is not None, f"missing next lev proof in {BASE}{i} at {j+2}")
        key, z, b, c, l, r, out, cap, bound = h.groups()
        require(key == vector[1] == out == bound == str(len(bounds)), "index mismatch")
        left, right = (x.removeprefix("(full 200 ").removesuffix(")") for x in (l, r))
        require(bounds[left] == bounds[right] == int(c), "inconsistent child bound")
        bounds[f"v{key}"] = int(cap)
        rebuilt[j] = f"def v{key} : List Nat := s9_cost% {z} {b} {c} {cap} {left} {right}"
        comparisons.append(f"example : v{key} = {vector[2]} := rfl")
    count = len(comparisons)
    require(0 < count == original.count("def v") == original.count("theorem lev"),
            "unexpected table count")
    require(original.count("by decide +kernel") == count + 2, "unexpected proof count")
    if audit:
        # Compile in a separate directory. All definitions keep the original
        # local names and each one is compared with its published list.
        defs = [s for s in rebuilt if s.startswith("def v")]
        out = [*rebuilt[:7], "set_option Elab.async false", *defs, *comparisons, rebuilt[-1]]
        return HELPER + f"Audit{i}", IMPORT + "\n".join(out) + "\n"
    require([line for line in lines if not line.startswith("def v")] ==
            [line for line in rebuilt if not line.startswith("def v")], "proof changed")
    return BASE + str(i), IMPORT + "\n".join(rebuilt) + "\n"


def overlay(indices=range(8), audit: bool = False) -> dict[str, str]:
    helper = (ROOT / f"{HELPER}.lean").read_text(encoding="utf8")
    return {HELPER: helper, **dict(generate(i, audit) for i in indices)}

if __name__ == "__main__":
    from Uniform2754ChainFootprintBatch import emit
    emit(__doc__, 8, overlay)
