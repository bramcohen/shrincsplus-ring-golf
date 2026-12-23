import Uniform2754LightIncompletePrice
import Uniform2754IncompleteD1PaidBill

/-! UNTESTED. Apply the D1 comparison after the physical cutoff.
No weighted estimate is required below the major threshold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

theorem paid_active (p : Bills)
    (check : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      Major.threshold k.val j.val ≤ i.val+1 →
      weighted p i j k ≤ (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8) :
    totalCost gapRows ≤ 50813 / 100 := by
  let plans : Plans := fun j k i => (p j k i).plan
  have soundRows := sound (exactPaid plans)
  apply gap_of_active_cells
  intro i j k hj lo active
  refine le_trans ?_ (check i j k hj lo active)
  unfold weighted
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  refine (soundRows j hj k i lo).trans ?_
  unfold incompleteQuote
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply NNRat.cast_le.mpr
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact sum_le_sum fun s _ => (p j k i).bound _ lo i.isLt (Nat.succ_pos _)
    (Nat.succ_le_succ hj.2) _

#print axioms paid_active
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
