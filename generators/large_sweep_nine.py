"""Emit the nine-bracket reference prices and check their room in the old budget."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import large_sweep_budget as budget


def numerators():
    sweep = budget.sweep
    original = sweep.EXITS
    try:
        sweep.EXITS = (1, 2, 3, 4, 5, 8, 13, 20, 29)
        return budget.numerators()
    finally:
        sweep.EXITS = original


def render(columns):
    return """import Uniform2752LargeSweepBudget

/-!
# Room for upward error in the nine-bracket sweep evaluation

Regenerate with `python3 -IB generators/large_sweep_nine.py`. The script uses
the same books and directed rates as large_sweep_budget.py and inserts
the extra cap 4. The kernel compares the resulting reference prices with
the eight-bracket allowances. The directed evaluation still needs its own
certificate. It may overestimate the reference by one part in a thousand.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
noncomputable section

private def nineNumerators : List (List ℕ) := [
""" + ",\n".join("  [" + ",\n   ".join(map(str, c)) + "]" for c in columns) + """]

def ninePrice (k : Fin 3) (q : ℕ) : ℚ :=
  let n := (nineNumerators.getD k.val []).getD (q-46) 0
  (n : ℚ) / ((2^176 * (16 * 2^k.val)^q : ℕ) : ℚ)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem nine_checked : ∀ k : Fin 3, ∀ i : Fin 28, 46+i.val < edgeCut k →
    1001 / 1000 * ninePrice k (46+i.val) ≤ sweepBound k (46+i.val) := by
  decide +kernel

theorem nine_room (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) :
    1001 / 1000 * ninePrice k q ≤ sweepBound k q := by
  have top : ∀ j : Fin 3, edgeCut j ≤ 74 := by decide +kernel
  let i : Fin 28 := ⟨q-46,by have := top k; omega⟩
  have eq : 46+i.val = q := Nat.add_sub_of_le lo
  simpa only [eq] using nine_checked k i (by rw [eq]; exact hi)

#print axioms nine_room
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
"""


if __name__ == "__main__":
    (budget.ROOT / "src/Uniform2752LargeSweepNine.lean").write_text(render(numerators()))
