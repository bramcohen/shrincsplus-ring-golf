import Uniform2754ChainRadiusProofJointShiftLightOnlyMask
import Uniform2754ChainRadiusProofJointShiftLightChoice
import Uniform2754ChainRadiusProofJointShiftLightRates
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


def leanSolo (d : Fin 4) (w : Window) :=
  let p := 1-w.k
  sumTo (fun t =>
    if t ≤ w.x ∧ p+w.x ≤ 3-w.k+t then
      sumTo (fun k =>
        let h := 1+w.x-t-k
        coldLane 3 d w (p-t) (2-k) *
          (hotLane 3 d w t k false * rates w.k (t-1) h +
           hotLane 3 d w t k true * rates w.k t h)) 3
    else 0) (p+1)

theorem leanSoloEq (d : Fin 4) (w : Window) (hw : w.k≤1) :
    soloThree gridUnit d w = leanSolo d w := by
  simp only [soloThree,leanSolo,admissibleAges,sumTo_eq,← sum_filter]
  refine sum_congr rfl fun t ht => sum_congr rfl fun k _ => ?_
  obtain ⟨ht,hx,hu⟩ := mem_filter.mp ht
  rw [mem_range] at ht
  have hh : 1+w.x-t-k ≤ 3 := by omega
  simp only [coldEq,hotEq,quietEq,prices w.k (t-1) _ hw (by omega) hh,
    prices w.k t _ hw (by omega) hh]

#print axioms leanSoloEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
