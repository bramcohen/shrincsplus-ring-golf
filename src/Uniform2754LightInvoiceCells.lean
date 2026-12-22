import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. Use the same scaling and multiplication order as
ThreeFold.cellBound. A certificate only prices served cells. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

abbrev CellUnits := Fin 28 → Fin 44 → Fin 3 → ℕ

def unitTotal (u : CellUnits) : ℕ := ∑ i, ∑ j, ∑ k, u i j k

theorem totalCost_of_cells (X : Quote) (u : CellUnits)
    (cells : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      10^6 * Load.commonPrice k i * X j k i ≤ (u i j k : ℚ) / 10^12) :
    totalCost X ≤ (unitTotal u : ℚ) / 10^12 := by
  unfold totalCost unitTotal
  simp only [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [cost, mul_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc, served]
  split
  · rename_i h
    exact cells i j k h.1 h.2
  · rw [mul_zero]
    positivity

#print axioms totalCost_of_cells
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
