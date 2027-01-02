import Uniform2754ChainLateProofDpDirectFees
import Uniform2754ChainLateProofDirectCharge
import Uniform2754ChainLateProofDpPooled

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem weightedDirect
    (lo : ∀ k (i : Fin 28), 3 ≤ i.val+1 → i.val+1 ≤ 6 →
      (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ))
    (hi : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      acrossDates direct k i ≤ directFee k i (directNumerator k i)) :
    pooled direct ≤ 723609753 := by
  refine (pooled_le direct directTicks ?_).trans ?_
  · intro k i h
    by_cases u : i.val+1 ≤ 6
    · exact (direct_le_charge k i).trans (lo k i h u)
    exact (hi k i (by omega)).trans (directAmounts k i (by omega))
  rw [directTotals, Nat.cast_ofNat]

#print axioms weightedDirect
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
