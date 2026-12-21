import Uniform2754LightCost
import Uniform2754ChainRadiusProofJointShiftSliced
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

open Paired.RapidRank

/-- UNTESTED.  The light `sumTo` is the sum over `range`. -/
theorem lightSumTo_eq (f : ℕ → ℕ) (n : ℕ) :
    _root_.Uniform2754.LightCost.sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [_root_.Uniform2754.LightCost.sumTo]
  | succ n ih => rw [_root_.Uniform2754.LightCost.sumTo, ih, sum_range_succ]

theorem lightBoolSum (g : Bool → ℕ) : ∑ h : Bool, g h = g false + g true := by
  rw [Fintype.sum_bool, Nat.add_comm]

theorem lightFinFour (g : Fin 4 → ℕ) : ∑ t : Fin 4, g t = g 0 + g 1 + g 2 + g 3 :=
  Fin.sum_univ_four g

theorem lightRangeTwo (g : ℕ → ℕ) : ∑ i ∈ range 2, g i = g 0 + g 1 := by
  simp [sum_range_succ]

theorem lightRangeFour (g : ℕ → ℕ) : ∑ i ∈ range 4, g i = g 0 + g 1 + g 2 + g 3 := by
  simp [sum_range_succ]

/-- UNTESTED.  The heavy sliced transition cost is the Init-only `costN` on the packed word `slicedWord`, the
arrival weights `M` and the continuation `F` at the stepped window. -/
theorem slicedCost_eq_costN (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :
    slicedCost C u b q w i j M F n =
      _root_.Uniform2754.LightCost.costN (den u b) (16*radix b) q w.k w.x n M
        (fun e l s hb t => slicedWord C u b w.k e l s i j (decide (hb = 1))
          ⟨t % 4, Nat.mod_lt _ (by decide)⟩)
        (fun hb s hit => F (decide (hb = 1)) true (Paired.Duty.fullStep w q (w.k+n) s hit)) := by
  unfold slicedCost _root_.Uniform2754.LightCost.costN
  by_cases hc : w.k + w.x + n ≤ q
  · rw [if_pos hc, if_pos hc]
    refine congrArg (fun z : ℕ => (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * z) ?_
    rw [lightSumTo_eq]
    refine sum_congr rfl fun s _ => ?_
    simp only [lightSumTo_eq, lightRangeTwo, lightRangeFour, lightBoolSum, lightFinFour,
      _root_.Uniform2754.LightCost.billN, slicedBill]
    rfl
  · rw [if_neg hc, if_neg hc]

#print axioms slicedCost_eq_costN
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
