import Uniform2754ChainRadiusProofJointShiftLightSixSum
/-!
UNTESTED (not built by the author).

Broad-price aggregation of `SmallLane.collectAt` above five lanes: the mask sum factors into one full-coefficient weight per
`t` times `P r 0 + 4 * P r 1 + 11 * P r 2` (the sixteen masks grouped by `min card 2`).
No `sorry`.
-/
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




open Paired.Duty.Numeric

namespace SmallLane

/-- UNTESTED.  The sixteen masks, grouped by `min card 2`: one of weight `0`, four of `1`, eleven of `2`. -/
theorem sum_mask_min2 (f : ℕ → ℕ) :
    ∑ m : Mask, f (min m.card 2) = f 0 + 4 * f 1 + 11 * f 2 := by
  have h := Finset.sum_powerset_apply_card (fun n => f (min n 2)) (x := (Finset.univ : Finset (Fin 4)))
  rw [Finset.powerset_univ] at h
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [h]
  norm_num [Nat.choose, smul_eq_mul] <;> ring

/-- UNTESTED.  Above five lanes the lane weight does not depend on the mask `m`. -/
theorem laneWeight_wide (i : Fin 3) (k e l s : ℕ) (t m : Mask) (h : ¬ e+l ≤ 5) :
    laneWeight i k e l s t m = laneWeight i k e l s t ∅ := by
  unfold laneWeight
  simp only [if_neg h]

/-- UNTESTED.  Above five lanes the collected price is one full-coefficient weight per mask `t`
times the three grouped panel prices `P r 0`, `4 * P r 1`, `11 * P r 2`. -/
theorem collectAt_wide (i : Fin 3) (P : Panel) (k e l : ℕ) (off : Bool) (h : ¬ e+l ≤ 5) :
    collectAt i P k e l off = sumTo (fun s => ∑ t : Mask,
      if s+t.card ≤ k+e+l ∧ 2*t.card ≤ e+l ∧ ¬(t.card=0 ∧ off=true) then
        laneWeight i k e l s t ∅ * (P t.card 0 (k+e+l) s + 4 * P t.card 1 (k+e+l) s +
          11 * P t.card 2 (k+e+l) s)
      else 0) (k+e+l+1) := by
  unfold collectAt
  congr 1
  funext s
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  unfold accountAt
  dsimp only
  split
  · next hc =>
    simp only [laneWeight_wide i k e l s t _ h]
    rw [← mul_sum, sum_mask_min2 (fun n => P t.card n (k+e+l) s)]
  · simp

#print axioms sum_mask_min2
#print axioms collectAt_wide
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
