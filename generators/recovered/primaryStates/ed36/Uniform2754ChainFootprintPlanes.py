"""Generate Dense plane slots from the alphabet and check all published literals."""
from __future__ import annotations

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
GRID = "Uniform2754ChainFootprintGrid"
HELPER = "Uniform2754ChainFootprintPlanes"
BASE = "Uniform2754SmallPlane"
IMPORT = f"import {HELPER}\n"
ENTRY = re.compile(r"(?m)^  \| (\d+), (\d+) => (0x[0-9a-f]+)$")
SIZES = (9, 8, 8, 8, 10, 9)


def source(i: int) -> str:
    return (ROOT / f"{BASE}{i}.lean").read_text(encoding="utf8")


def generate(i: int, audit: bool = False) -> tuple[str, str]:
    original = source(i)
    size = SIZES[i]
    entries = {}

    def candidate(m: re.Match) -> str:
        x, y = int(m[1]), int(m[2])
        if x >= size or y >= size or (x, y) in entries:
            raise ValueError(f"invalid plane key {i} {x} {y}")
        entries[x, y] = m[3]
        return f"  | {x}, {y} => s9_plane% {i} {x} {y}"

    result = ENTRY.sub(candidate, original)
    if not entries or "0x" in result or result.count("  | ") != len(entries)+1 or \
            result.count("  | _, _ => 0\n") != 1:
        raise ValueError("unexpected plane definition")
    if audit:
        # Include all omitted keys, which are zero in the published default branch.
        lines = ["set_option Elab.async false", "set_option maxRecDepth 24000"]
        for x in range(size):
            for y in range(size):
                old = entries.get((x, y), "0")
                lines.append(f"example : (s9_plane% {i} {x} {y}) = ({old}:Nat) := rfl")
        return HELPER + f"Audit{i}", IMPORT + "\n".join(lines) + "\n"
    return BASE + str(i), IMPORT + result


def overlay(indices=range(6), audit: bool = False) -> dict[str, str]:
    modules = {m: (ROOT / f"{m}.lean").read_text(encoding="utf8") for m in (GRID, HELPER)}
    modules.update(generate(i, audit) for i in indices)
    return modules


if __name__ == "__main__":
    from Uniform2754ChainFootprintBatch import emit
    emit(__doc__, 6, overlay)
