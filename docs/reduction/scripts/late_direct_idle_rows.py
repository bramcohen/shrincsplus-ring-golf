"""Discharge zero input rows by proof in the first three families."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_prefix import generate as prefix
from late_direct_pooled import generate as pool


def generate(kind, f):
    if f not in (1, 2, 3) or kind not in ("Prefix", "Pool"):
        raise ValueError("Expected Prefix or Pool and a family from 1 to 3")
    pooled = kind == "Pool"
    text = (pool if pooled else prefix)(f)
    preamble, *blocks = text.split("\ntheorem ")
    out = [preamble.replace("import LateDirectTables", "import LateDirectTables\nimport LateDirectIdle")]
    replaced = 0
    for block in blocks:
        name = block.split()[0]
        if name.endswith("_true"):
            j = int(name.split("_")[1])
            if pooled:
                proof = (f"by\n  rw [Bool.and_eq_true]\n"
                         f"  exact ⟨Idle.pooled _ (by decide : 1 ≤ {f} ∧ {f} ≤ 3) _ _,\n"
                         f"    Idle.pooled _ (by decide : 1 ≤ {f} ∧ {f} ≤ 3) _ _⟩")
            else:
                proof = (f"\n  Idle.passes _ (fun l => Idle.prefixTest _ "
                         f"(by decide : 1 ≤ {f} ∧ {f} ≤ 3) {j} l) _")
            assert block.count("by decide +kernel") == 1
            block = block.replace(" by decide +kernel", (" " if pooled else "") + proof)
            replaced += 1
        out.append(block)
    assert replaced == (29 if pooled else 11)
    return "\ntheorem ".join(out)


if __name__ == "__main__":
    print(generate(sys.argv[1], int(sys.argv[2])), end="")
