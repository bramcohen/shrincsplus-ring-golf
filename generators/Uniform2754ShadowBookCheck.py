"""Emit a separate kernel proof per (cube, row, arrival count) to limit memory."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "src" / "Uniform2754ChainWarmProofTraceShadowBookCheck.lean"


def generate():
    yield """-- Regenerate with python3 generators/Uniform2754ShadowBookCheck.py
-- Inputs are the two width-16 books and stored cubes imported by ShadowBookData.
import Uniform2754ChainWarmProofTraceShadowBookData

namespace WarmCore.Intake.Shadow
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
"""
    for first in ("true", "false"):
        for row in range(10):
            names = []
            for u in range(row + 1):
                name = f"block_{first}_{row}_{u}"
                names.append(name)
                yield f"private theorem {name} : check16Block {first} {row} {u} = true := by decide +kernel"
            yield f"private theorem row_{first}_{row} : check16 {first} {row} = true := by"
            yield f"  change {list(range(row + 1))}.all (check16Block {first} {row}) = true"
            yield "  simp only [List.all_cons, List.all_nil, Bool.and_self,"
            for i in range(0, len(names), 4):
                yield "    " + ", ".join(names[i:i + 4]) + ("," if i + 4 < len(names) else "]")
            yield ""
    yield "theorem check16_all (first : Bool) (l : Nat) (hl : l ≤ 9) : check16 first l = true := by"
    yield "  cases first"
    for first in ("false", "true"):
        yield "  · match l with"
        for row in range(10):
            yield f"    | {row} => exact row_{first}_{row}"
        yield "    | n+10 => omega"
    yield "\n#print axioms check16_all\nend WarmCore.Intake.Shadow"


if __name__ == "__main__":
    TARGET.write_text("\n".join(generate()) + "\n")
