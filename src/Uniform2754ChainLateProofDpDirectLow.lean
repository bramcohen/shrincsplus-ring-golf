import Uniform2754ChainLateProofDpDirectBound
import Uniform2754ChainPrefixProofLeanOnly5U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly5U64QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U64QuickTotal
import Uniform2754ChainPrefixProofMiddle5U16Total
import Uniform2754ChainPrefixProofRollFour
import Uniform2754ChainPrefixProofSimple4U32Total
import Uniform2754ChainPrefixProofSimple4U64Total
import Uniform2754ChainPrefixProofTrace3U16Total
import Uniform2754ChainPrefixProofTrace3U32Total
import Uniform2754ChainPrefixProofTrace3U64Total

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

/-- The twelve whole-cell bounds have exactly the small-load entries
of the direct tick table. No tail allowance is needed here. -/
theorem lowLoads (k : Fin 3) (i : Fin 28) (lo : 3 ≤ i.val+1) (hi : i.val+1 ≤ 6) :
    (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ) := by
  have loads : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have widths : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases loads with rfl | rfl | rfl | rfl <;> rcases widths with rfl | rfl | rfl
  · rw [show directTicks 0 2 = 78 by decide +kernel, Nat.cast_ofNat]
    exact PooledRows.totalTrace3U16 16
  · rw [show directTicks 1 2 = 6 by decide +kernel, Nat.cast_ofNat]
    exact PooledRows.totalTrace3U32 16
  · rw [show directTicks 2 2 = 1 by decide +kernel, Nat.cast_one]
    exact PooledRows.totalTrace3U64 16
  · rw [show directTicks 0 3 = 745299 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalRoll4U16 16
  · rw [show directTicks 1 3 = 39544 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalSimple4U32 16
  · rw [show directTicks 2 3 = 320 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalSimple4U64 16
  · rw [show directTicks 0 4 = 3870819 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalMiddle5U16 16
  · rw [show directTicks 1 4 = 596996 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalLeanOnly5U32 16
  · rw [show directTicks 2 4 = 8515 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalLeanOnly5U64 16
  · rw [show directTicks 0 5 = 8189112 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalRollSix 16
  · rw [show directTicks 1 5 = 2774833 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalLeanOnly6U32 16
  · rw [show directTicks 2 5 = 109062 by decide +kernel, Nat.cast_ofNat]
    exact Ordered.Census.totalLeanOnly6U64 16

/-- Only the direct census for loads seven through twenty-eight remains. -/
theorem weightedDirect_of_high
    (hi : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      acrossDates direct k i ≤ directFee k i (directNumerator k i)) :
    pooled direct ≤ 723609753 :=
  weightedDirect lowLoads hi

#print axioms lowLoads
#print axioms weightedDirect_of_high
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
