import Uniform2754ChainLateProofDpPooledCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

private theorem occurrenceNN (A : Occurrence) (k : Fin 3) (n : ℕ) :
    0 ≤ occurrenceCost A k n := by
  unfold occurrenceCost avg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro a _
  apply mul_nonneg (Load.capPos _) (div_nonneg _ (Nat.cast_nonneg _))
  apply sum_nonneg
  intro r _
  exact ite_nonneg zero_le_one le_rfl

/-- For the small loads we can reuse an allowance for the entire cell. -/
theorem direct_le_charge (k : Fin 3) (i : Fin 28) :
    acrossDates direct k i ≤ ∑ p, PooledRows.charge k i p := by
  have sc : 0 ≤ scale k i := by unfold scale Load.commonPrice Load.common; positivity
  unfold acrossDates PooledRows.charge
  apply sum_le_sum
  intro p _
  split
  · rw [splitCell]
    refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
    · unfold projected
      exact sum_nonneg fun m _ => ite_nonneg le_rfl (mul_nonneg sc (occurrenceNN ..))
    · unfold incomplete
      exact ite_nonneg (mul_nonneg sc (occurrenceNN ..)) le_rfl
  exact le_rfl

#print axioms direct_le_charge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
