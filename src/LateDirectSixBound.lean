import LateDirectSixFees
import Uniform2754ChainLateProofDpDirectBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
open Finset
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000

theorem early : ∀ k (i : Fin 28), i.val+1 ≤ 6 → directTicks k i = ticks k i := by
  decide +kernel

theorem weightedDirect
    (lo : ∀ k (i : Fin 28), 3 ≤ i.val+1 → i.val+1 ≤ 6 →
      (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ))
    (hi : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      acrossDates direct k i ≤ directFee k i (numerator k i)) :
    pooled direct ≤ 723609753 := by
  refine (pooled_le direct ticks ?_).trans ?_
  · intro k i h
    by_cases u : i.val+1 ≤ 6
    · rw [← early k i u]
      exact (direct_le_charge k i).trans (lo k i h u)
    exact (hi k i (by omega)).trans (amounts k i (by omega))
  rw [totals]
  norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
