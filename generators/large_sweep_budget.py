"""Emit the retained sweep numerators from the directed block contraction."""

from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "docs/reduction/scripts"))
import Uniform2754WorkerThreeEarlySweep as sweep


def numerators():
    result = []
    for k, stop in enumerate((69, 73, 74)):
        u = 16 << k
        column = []
        for q in range(46, stop):
            value = sweep.bound(u, q, False) - sweep.spill(u, q)
            numerator = Fraction(value) * (2**176 * u**q)
            if numerator.denominator != 1 or numerator < 0:
                raise ValueError((u, q, numerator))
            column.append(numerator.numerator)
        result.append(column)
    return result


def render(columns):
    return """import Uniform2752LargePortTotals
import Uniform2752MarkedSweep
import Amount

/-!
# Directed sweep budgets for the 78 live rows

Regenerate with `python3 -IB generators/large_sweep_budget.py`. The input is
the directed recurrence in docs/reduction/scripts/Uniform2754WorkerThreeEarlySweep.py
and its imported books and rates. Each numerator excludes the spill.
The kernel checks the entire row budget. The comparison between the
retained event and its numerator is a separate probability estimate.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)
noncomputable section

private def sweepNumerators : List (List ℕ) := [
""" + ",\n".join("  [" + ",\n   ".join(map(str, c)) + "]" for c in columns) + """]

def sweepBound (k : Fin 3) (q : ℕ) : ℚ :=
  let n := (sweepNumerators.getD k.val []).getD (q-46) 0
  (n : ℚ) / ((2^176 * (16 * 2^k.val)^q : ℕ) : ℚ)

private def fastCharge (k : Fin 3) (q : ℕ) : ℚ :=
  let u := MiddleBand.width k
  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +
    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15

private theorem charge_eq (k : Fin 3) (q : ℕ) :
    MiddleBand.sweepCharge k q = fastCharge k q := by
  unfold MiddleBand.sweepCharge fastCharge
  simp_rw [fastEq]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ k : Fin 3, ∀ i : Fin 28, 46+i.val < edgeCut k →
    W k (46+i.val) * (fastCharge k (46+i.val) + sweepBound k (46+i.val)) ≤
      sweepTicks k (46+i.val) := by
  decide +kernel

theorem sweep_budget (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) :
    W k q * (MiddleBand.sweepCharge k q + sweepBound k q) ≤ sweepTicks k q := by
  have top : ∀ j : Fin 3, edgeCut j ≤ 74 := by decide +kernel
  let i : Fin 28 := ⟨q-46,by have := top k; omega⟩
  have eq : 46+i.val = q := Nat.add_sub_of_le lo
  rw [charge_eq]
  simpa only [eq] using checked k i (by rw [eq]; exact hi)

#print axioms sweep_budget
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
"""


if __name__ == "__main__":
    target = ROOT / "src/Uniform2752LargeSweepBudget.lean"
    target.write_text(render(numerators()))
