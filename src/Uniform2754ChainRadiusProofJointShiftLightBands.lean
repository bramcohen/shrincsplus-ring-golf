import Uniform2754ChainRadiusProofJointShiftLightHotCap
import Uniform2754ChainRadiusProofJointShiftLightCaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk



def upperSolo (s A : ℕ) :=
  let p := 1-s
  sumTo (fun t =>
    if t ≤ A ∧ p+A ≤ 3-s+t then
      sumTo (fun k =>
        let h := 1+A-t-k
        17^(3-s-A) *
          (17^A * rates s (t-1) h +
           17^A * rates s t h)) 3
    else 0) (p+1)


theorem upperSoloLe (d : Fin 4) (w : Window) :
    leanSolo d w ≤ upperSolo w.k w.x := by
  simp only [leanSolo,upperSolo,sumTo_eq]
  refine sum_le_sum fun t _ => ?_
  split
  · exact sum_le_sum fun k _ =>
      Nat.mul_le_mul (coldLe _ _ _ _) (Nat.add_le_add (Nat.mul_le_mul_right _ (hotLe _ _ _ _ _))
        (Nat.mul_le_mul_right _ (hotLe _ _ _ _ _)))
  exact le_rfl

theorem rowAgeBudget : ∀ s : Fin 2, ∀ A : Fin 4, s.val+A.val ≤ 3 →
    upperSolo s A * (if s.val=0 then 10^17 else 10^14) ≤ gridUnit := by
  decide +kernel

#print axioms upperSoloLe
#print axioms rowAgeBudget
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
