import Uniform2754ChainRadiusProofJointShiftLightSmallMenus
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




open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)


open WideFinal


def merged (F : Charge) : Charge := fun i _ h j w => ∑ d, F i d h j w

theorem vectorSum (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Fin 4 → Paired.Duty.Numeric.Kernel) (n : ℕ) :
    vectorCost C u b q w i j M (∑ d, F d) n =
      ∑ d, vectorCost C u b q w i j M (F d) n := by
  unfold vectorCost
  by_cases h : w.k+w.x+n ≤ q
  · simp only [if_pos h,Finset.sum_apply,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
  simp only [if_neg h,sum_const_zero]

theorem walkSum (C u q : ℕ) (F : Fin 4 → Paired.Duty.Numeric.Kernel) (m : ℕ) :
    walk C u q (∑ d, F d) m = ∑ d, walk C u q (F d) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i j w
    simp only [walk,ih,vectorSum,Finset.sum_apply]
    rw [sum_comm]

theorem mergedBase (F : Charge) (i : Fin 3) (d : Fin 4) :
    (fun h (_ : Bool) w => merged F i d h false w) =
      ∑ t, (fun h (_ : Bool) w => F i t h false w : Paired.Duty.Numeric.Kernel) := by
  funext h j w
  simp only [Finset.sum_apply,merged]

theorem mergedRoot (F : Charge) (i : Fin 3) (q l : ℕ) (d : Fin 4) :
    pricedRoot (merged F) i q d l = ∑ t, pricedRoot F i q t l := by
  unfold pricedRoot
  rw [mergedBase,walkSum]
  simp only [Finset.sum_apply]

theorem mergedStage (F : Charge) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :
    pricedStage (merged F) i q d b V = ∑ t, pricedStage F i q t b V := by
  simp only [pricedStage,mergedBase,walkSum,vectorSum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]

theorem mergedTicket (D : Books) (F : Charge) (i : Fin 3) (q e t : ℕ) (p : ℕ) :
    pricedTicket D (merged F) i q e t 0 p = ∑ d, pricedTicket D F i q e t d p := by
  unfold pricedTicket
  by_cases a : p=7
  · simp only [if_pos a,mergedRoot,mul_sum,Nat.cast_sum,sum_div]
    rw [sum_comm]
  by_cases b : p=0
  · simp only [if_neg a,if_pos b,merged,mul_sum,Nat.cast_sum,sum_div]
    rw [sum_comm]
  simp only [if_neg a,if_neg b,mergedStage,Nat.cast_sum,sum_div]

#print axioms mergedTicket
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

