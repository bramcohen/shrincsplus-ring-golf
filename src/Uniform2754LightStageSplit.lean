import Uniform2754ChainRadiusProofJointShiftLightTotal
import Uniform2754LightWalkFees
import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainRadiusProofJointShiftLightStore
import Uniform2754ChainRadiusProofJointShiftLightStage
import Uniform2754ChainRadiusProofJointShiftLightVector
import Uniform2754ChainRadiusProofJointShiftArrHorner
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
/-- UNTESTED.  Four-fold sum swap used to pull a finite combination out of the bill sums. -/
theorem swap4 (S : Finset Marked) (R : Finset ℕ) (g : Marked → ℕ → Bool → Fin 4 → ℕ) :
    ∑ s' ∈ R, ∑ h : Bool, ∑ t : Fin 4, ∑ s ∈ S, g s s' h t =
      ∑ s ∈ S, ∑ s' ∈ R, ∑ h : Bool, ∑ t : Fin 4, g s s' h t := by
  calc ∑ s' ∈ R, ∑ h : Bool, ∑ t : Fin 4, ∑ s ∈ S, g s s' h t
      = ∑ s' ∈ R, ∑ h : Bool, ∑ s ∈ S, ∑ t : Fin 4, g s s' h t :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ s' ∈ R, ∑ s ∈ S, ∑ h : Bool, ∑ t : Fin 4, g s s' h t :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- UNTESTED.  The sliced bill is linear in the incoming word. -/
theorem slicedBill_sum (C u b q : ℕ) (w : Window) (i j : Bool) (S : Finset Marked) (c : Marked → ℕ)
    (M : Marked → ℕ → ℕ) (n s : ℕ) (h : Bool) (t : Fin 4) :
    slicedBill C u b q w i j (fun r => ∑ x ∈ S, c x * M x r) n s h t =
      ∑ x ∈ S, c x * slicedBill C u b q w i j (M x) n s h t := by
  unfold slicedBill
  simp only [sum_mul, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_)
  ring

/-- UNTESTED.  The sliced cost is linear in the incoming word. -/
theorem slicedCost_sum (C u b q : ℕ) (w : Window) (i j : Bool) (S : Finset Marked) (c : Marked → ℕ)
    (M : Marked → ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :
    slicedCost C u b q w i j (fun r => ∑ x ∈ S, c x * M x r) F n =
      ∑ x ∈ S, c x * slicedCost C u b q w i j (M x) F n := by
  by_cases hc : w.k+w.x+n ≤ q
  · unfold slicedCost
    simp only [if_pos hc]
    simp only [slicedBill_sum C u b q w i j S c M]
    have key : ∑ s' ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        (∑ x ∈ S, c x * slicedBill C u b q w i j (M x) n s' h t) *
          F h true (Paired.Duty.fullStep w q (w.k+n) s' (if s'=w.k+n then 0 else t.val)) =
        ∑ x ∈ S, c x * ∑ s' ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
          slicedBill C u b q w i j (M x) n s' h t *
            F h true (Paired.Duty.fullStep w q (w.k+n) s' (if s'=w.k+n then 0 else t.val)) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact swap4 S (range (w.k+n+1)) (fun x s' h t => c x * (slicedBill C u b q w i j (M x) n s' h t *
        F h true (Paired.Duty.fullStep w q (w.k+n) s' (if s'=w.k+n then 0 else t.val))))
    rw [key, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  · simp [slicedCost, hc]

/-- UNTESTED.  One age class of the terminal stage: the cost of the grouped incoming word is the
`v`-weighted sum over the members `s` of the class of the cost of the member's own incoming word,
all computed at the class window. -/
theorem stage_group (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (v V : Marked → ℕ)
    (hq : q ≤ 28) (hb : b.val ≤ 7) (hg : Guard (Event.width i) b.val 14) (hs : Stored q v V)
    (y : Marked) (hy : y ∈ (allMarked q).image young) (n : ℕ) :
    vectorCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
        (incoming q (Event.width i) b.val 14 y (V y))
        (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n =
      ∑ s ∈ (allMarked q).filter (fun s => young s = y), v s *
        slicedCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
          (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n := by
  have hI : incoming q (Event.width i) b.val 14 y (V y) =
      groupedWord (Event.width i) b.val q (allMarked q) v y := by
    rw [incomingEq q (Event.width i) b.val 14 y v V hq hy hg hs]
    exact packedInputRead (Event.width i) b.val q v y hy
  have hm : ∀ r, incoming q (Event.width i) b.val 14 y (V y) r ≤ 2^590 :=
    incomingSmall q (Event.width i) b.val y (V y) hq hy
  rw [vectorCostEq 5 (Event.width i) b.val q _ false false _ _ n (by decide) hb hq hm]
  have e : incoming q (Event.width i) b.val 14 y (V y) = fun r =>
      ∑ s ∈ (allMarked q).filter (fun s => young s = y),
        v s * incomingWord (Event.width i) b.val q (Paired.Duty.start s) r := by
    rw [hI]; rfl
  rw [e]
  exact slicedCost_sum 5 (Event.width i) b.val q _ false false _ v
    (fun s => incomingWord (Event.width i) b.val q (Paired.Duty.start s)) _ n

/-- UNTESTED.  The terminal stage `b` (`p = 7 - b`, `p = 1 .. 6`) with the encoded weights `v` is the
ungrouped sum over all marked states `s` of `v s` times the per-load cost of the state's own incoming
word, computed at the window of its age class.  This undoes the grouping of `finalStage`. -/
theorem finalStage_ungrouped (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (v : Marked → ℕ)
    (hq : q ≤ 28) (hb : b.val ≤ 7) (hg : Guard (Event.width i) b.val 14)
    (hs : Stored q v (encodeYoung q v)) :
    finalStage R i q d b (encodeYoung q v) =
      ∑ s ∈ allMarked q, v s * ∑ n ∈ range (q+1),
        slicedCost 5 (Event.width i) b.val q (Paired.Duty.start (young s)) false false
          (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n := by
  unfold finalStage
  dsimp only
  have step : ∀ y ∈ (allMarked q).image young,
      ∑ n ∈ range (q+1), vectorCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
        (incoming q (Event.width i) b.val 14 y (encodeYoung q v y))
        (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n =
      ∑ s ∈ (allMarked q).filter (fun s => young s = y), v s * ∑ n ∈ range (q+1),
        slicedCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
          (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n := by
    intro y hy
    calc _ = ∑ n ∈ range (q+1), ∑ s ∈ (allMarked q).filter (fun s => young s = y), v s *
          slicedCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
            (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
            (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n :=
          sum_congr rfl fun n _ => stage_group R i q d b v _ hq hb hg hs y hy n
      _ = ∑ s ∈ (allMarked q).filter (fun s => young s = y), ∑ n ∈ range (q+1), v s *
          slicedCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
            (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
            (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n :=
          sum_comm
      _ = _ := sum_congr rfl fun s _ => (mul_sum _ _ _).symm
  rw [sum_congr rfl step]
  calc ∑ y ∈ (allMarked q).image young, ∑ s ∈ (allMarked q).filter (fun s => young s = y), v s *
        ∑ n ∈ range (q+1), slicedCost 5 (Event.width i) b.val q (Paired.Duty.start y) false false
          (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n
      = ∑ y ∈ (allMarked q).image young, ∑ s ∈ (allMarked q).filter (fun s => young s = y), v s *
        ∑ n ∈ range (q+1), slicedCost 5 (Event.width i) b.val q (Paired.Duty.start (young s)) false false
          (incomingWord (Event.width i) b.val q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-(b.val+1))) n :=
        sum_congr rfl fun y _ => sum_congr rfl fun s hs' => by rw [(mem_filter.mp hs').2]
    _ = _ := sum_fiberwise_of_maps_to (fun s hs' => mem_image_of_mem _ hs') _

/-- UNTESTED.  The stage `7 - p`, `p = 1 .. 6`, with the stored encoding of the prescribed weights: the
guard holds (`gateBound`), so `finalStage_ungrouped` applies at every terminal stage of the ticket. -/
theorem finalStage_ungrouped_p (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (p : ℕ) (hp1 : 1 ≤ p) (hp6 : p ≤ 6)
    (v : Marked → ℕ) (hq : q ≤ 28) (hs : Stored q v (encodeYoung q v)) :
    finalStage R i q d ⟨7-p, by omega⟩ (encodeYoung q v) =
      ∑ s ∈ allMarked q, v s * ∑ n ∈ range (q+1),
        slicedCost 5 (Event.width i) (7-p) q (Paired.Duty.start (young s)) false false
          (incomingWord (Event.width i) (7-p) q (Paired.Duty.start s))
          (walk 5 (Event.width i) q (fun k _ w => fast 5 R i q d k false w) (7-((7-p)+1))) n := by
  have hg : Guard (Event.width i) (7-p) 14 := by
    simpa only [show 7-p-1+1 = 7-p by omega] using gateBound i (7-p-1) (by omega)
  have := finalStage_ungrouped R i q d ⟨7-p, by omega⟩ v hq (show 7-p ≤ 7 by omega) hg hs
  exact this

#print axioms slicedBill_sum
#print axioms slicedCost_sum
#print axioms stage_group
#print axioms finalStage_ungrouped
#print axioms finalStage_ungrouped_p
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
