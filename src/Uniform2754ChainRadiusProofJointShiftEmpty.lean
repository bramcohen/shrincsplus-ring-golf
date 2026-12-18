import Uniform2754ChainRadiusProofJointShiftWild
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



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ


theorem noRate (u : ℕ) (z : Bool) :
    lanes shelf (2^500) u 0 ∅ 0 0 0 0 z = 0 := by
  have e := priceEq shelf (2^500) u 6 ⟨0,0,0,0,0,0,0⟩ z 0
  rw [RootRates.paid _ _ _ _ (by decide) (by decide)] at e
  refine e.symm.trans ?_
  have a : wordLimb (RootRates.digits 0 z) 0 = 0 := by cases z <;> decide
  rw [a,Nat.cast_zero,zero_div]

theorem emptyEvent (u q : ℕ) (hq : q ≤ 28) (E : Evt) :
    singleCost u q (lanes shelf (2^500) u) E 7 (initialMark 0) = E 0 (initialMark 0) := by
  rw [show (7:ℕ)=6+1 by decide,singleCost]
  change pairedStep (initialMark 0) q 26 (current u 0)
    (lanes shelf (2^500) u 0 ∅ 0) _ + E 0 (initialMark 0) = _
  rw [add_eq_right]
  unfold pairedStep
  rw [rootHead]
  · simp only [initialMark,if_pos (by decide : 0 < 26),Nat.add_zero,Nat.zero_add,sum_range_one,noRate,zero_mul,zero_add]
  intro n hn fit
  split
  · apply sum_eq_zero
    intro j hj
    change j ∈ range (0+n+1) at hj
    rw [mem_range] at hj
    rw [Narrow.Root.noRootArrivals _ _ 0 n 0 j ∅ false (by omega) hn (by omega) (by omega),
      Narrow.Root.noRootArrivals _ _ 0 n 0 j ∅ true (by omega) hn (by omega) (by omega)]
    simp
  exact rfl
#print axioms emptyEvent
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
