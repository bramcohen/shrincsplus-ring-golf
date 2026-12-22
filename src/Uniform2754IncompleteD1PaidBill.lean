import Uniform2754IncompleteD1Bill
import Uniform2754IncompleteD1Direct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

abbrev Bills := (j : Fin 44) → (k : Fin 3) → (i : Fin 28) →
  Bill (j.val+1) (i.val+1) (Layout.minAge k (j.val+1))

def weighted (p : Bills) (i : Fin 28) (j : Fin 44) (k : Fin 3) : ℚ :=
  Load.commonPrice k i * (Load.unitCap k *
    ((2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      (p j k i).atLength (moments j k i) (s+1) : ℚ≥0) : ℚ)) * 10^6

theorem paidBills (p : Bills) (check : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3),
    inRange j → 4 ≤ i.val+1 →
      weighted p i j k ≤ (_root_.Uniform2754.D1.cells i j k : ℚ) / 10^8) :
    totalCost gapRows ≤ 50813 / 100 := by
  apply direct (fun j k i => (p j k i).plan)
  intro i j k rangeJ lo
  refine le_trans ?_ (check i j k rangeJ lo)
  unfold weighted incompleteQuote
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have le : (2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
      ((p j k i).plan.row (moments j k i)).atLength (i.val+1) (s+1) : ℚ≥0) ≤
      2 * ∑ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        (p j k i).atLength (moments j k i) (s+1) := by
    apply mul_le_mul_of_nonneg_left _ zero_le
    exact sum_le_sum fun s _ => (p j k i).bound _ lo i.isLt (Nat.succ_pos _)
      (Nat.succ_le_succ rangeJ.2) _
  exact NNRat.cast_le.mpr le

#print axioms paidBills
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
