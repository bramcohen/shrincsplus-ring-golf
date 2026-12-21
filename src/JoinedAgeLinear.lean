import Uniform2754ChainRadiusProofJointShiftLightTotal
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

open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)

open Paired.Duty.Numeric

open _root_.AgeWords

open Paired.RapidRank

namespace Later

abbrev fourFees (F : Fin 4 → Paired.Duty.Numeric.Kernel) : Paired.Duty.Numeric.Kernel :=
  fun i j w => ∑ d, F d i j w

private theorem sumFourCost (w : Window) (n : ℕ)
    (g : Fin 4 → ℕ → Bool → Fin 4 → ℕ) :
    (∑ d, ∑ s ∈ range (w.k+n+1), ∑ h, ∑ t, g d s h t) =
      ∑ s ∈ range (w.k+n+1), ∑ h, ∑ t, ∑ d, g d s h t := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_comm

theorem vectorCost_four (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Fin 4 → Paired.Duty.Numeric.Kernel) (n : ℕ) :
    (∑ d, vectorCost C u b q w i j M (F d) n) = vectorCost C u b q w i j M (fourFees F) n := by
  unfold vectorCost
  by_cases ok : w.k+w.x+n ≤ q
  · simp only [if_pos ok]
    rw [← mul_sum]
    rw [sumFourCost w n]
    simp only [fourFees, mul_sum]
  · simp only [if_neg ok, sum_const_zero]

theorem slicedCost_four (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Fin 4 → Paired.Duty.Numeric.Kernel) (n : ℕ) :
    (∑ d, slicedCost C u b q w i j M (F d) n) = slicedCost C u b q w i j M (fourFees F) n := by
  unfold slicedCost
  by_cases ok : w.k+w.x+n ≤ q
  · simp only [if_pos ok]
    rw [← mul_sum]
    rw [sumFourCost w n]
    simp only [fourFees, mul_sum]
  · simp only [if_neg ok, sum_const_zero]

theorem walk_four (C u q : ℕ) (F : Fin 4 → Paired.Duty.Numeric.Kernel) (m : ℕ) :
    fourFees (fun d => walk C u q (F d) m) = walk C u q (fourFees F) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i j w
    simp only [fourFees, walk]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [vectorCost_four C u _ q w i j _ (fun d => walk C u q (F d) m), ih]

def fourFast (R : ℕ) (i : Fin 3) (q : ℕ) : Paired.Duty.Numeric.Kernel :=
  fourFees (fun d h _ w => fast 5 R i q d h false w)

theorem finalRoot_four (R : ℕ) (i : Fin 3) (q l : ℕ) :
    (∑ d, finalRoot R i q d l) =
      walk 5 (Event.width i) q (fourFast R i q) 7 false false (Paired.Duty.start (origin l)) :=
  congrFun (congrFun (congrFun
    (walk_four 5 (Event.width i) q (fun d h _ w => fast 5 R i q d h false w) 7) false) false) _

theorem slicedWalk_four (R : ℕ) (i : Fin 3) (q b : ℕ) (w : Window) (M : ℕ → ℕ) (n : ℕ) :
    (∑ d, slicedCost 5 (Event.width i) b q w false false M
      (walk 5 (Event.width i) q (fun h _ v => fast 5 R i q d h false v) (7-(b+1))) n) =
      slicedCost 5 (Event.width i) b q w false false M
        (walk 5 (Event.width i) q (fourFast R i q) (7-(b+1))) n := by
  rw [slicedCost_four 5 _ _ _ _ _ _ _
    (fun d => walk 5 (Event.width i) q (fun h _ v => fast 5 R i q d h false v) (7-(b+1)))]
  rw [walk_four 5 _ _ (fun d h _ v => fast 5 R i q d h false v)]
  rfl

/-- Apply to an ungrouped stage with `w s = start (young s)` and
    `M s = incomingWord u b q (start s)`. -/
theorem ungrouped_four (R : ℕ) (i : Fin 3) (q b : ℕ) (S : Finset Marked)
    (v : Marked → ℕ) (w : Marked → Window) (M : Marked → ℕ → ℕ) :
    (∑ d, ∑ s ∈ S, v s * ∑ n ∈ range (q+1),
      slicedCost 5 (Event.width i) b q (w s) false false (M s)
        (walk 5 (Event.width i) q (fun h _ z => fast 5 R i q d h false z) (7-(b+1))) n) =
    ∑ s ∈ S, v s * ∑ n ∈ range (q+1),
      slicedCost 5 (Event.width i) b q (w s) false false (M s)
        (walk 5 (Event.width i) q (fourFast R i q) (7-(b+1))) n := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_comm]
  exact congrArg (v s * ·) (sum_congr rfl fun n _ => slicedWalk_four R i q b (w s) (M s) n)

theorem rootSum_four (R : ℕ) (i : Fin 3) (q : ℕ) :
    (∑ d, ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) * finalRoot R i q d l)) =
    ∑ l ∈ range (q+1), q.choose l * ((Event.width i-1)^(q-l) *
      walk 5 (Event.width i) q (fourFast R i q) 7 false false (Paired.Duty.start (origin l))) := by
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum, ← mul_sum, finalRoot_four]

#print axioms ungrouped_four
#print axioms rootSum_four
#print axioms walk_four
#print axioms finalRoot_four
#print axioms slicedWalk_four
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
