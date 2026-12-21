import Uniform2754ChainRadiusProofJointShiftLightSixWide
import Uniform2754ChainRadiusProofJointShiftLightSixCollect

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

/-- A wide charge pays all sixteen mask prices. The empty due mask has
    multiplicity four and is suppressed when the live term is off. -/
def widePanel (P : Panel) (off : Bool) : Panel := fun r _ c s =>
  if r=0 ∧ off=true then 0 else
    (if r=0 then 4 else 1) * (P r 0 c s + 4 * P r 1 c s + 11 * P r 2 c s)

def wideTally (P : Panel) (k e l : ℕ) (off : Bool) :=
  sumTo (fun s => ∑ t : Mask, due (widePanel P off) k e l s t) (k+e+l+1)

private theorem wideDue (i : Fin 3) (P : Panel) (k e l s : ℕ) (off : Bool)
    (t : Mask) (h : ¬ e+l ≤ 5) :
    (if s+t.card ≤ k+e+l ∧ 2*t.card ≤ e+l ∧ ¬(t.card=0 ∧ off=true) then
      laneWeight i k e l s t ∅ * (P t.card 0 (k+e+l) s + 4 * P t.card 1 (k+e+l) s +
        11 * P t.card 2 (k+e+l) s)
    else 0) = due (widePanel P off) k e l s t := by
  have coeff (v : Bool) :
      fullCoeff (Event.width i) 7 k (Paired.lanes e l) t v s =
        fullCoeff 16 7 k (Paired.lanes e l) t v s := by rfl
  have factor : (if t.Nonempty then (1:ℕ) else 4) = (if t.card=0 then 4 else 1) := by
    by_cases ht : t.Nonempty
    · rw [if_pos ht,if_neg (Nat.ne_of_gt (card_pos.mpr ht))]
    have z : ¬ 0 < t.card := fun hp => ht (card_pos.mp hp)
    rw [if_neg ht,if_pos (show t.card=0 by omega)]
  simp only [due,widePanel,max_self,laneWeight,if_neg h,coeff,factor]
  by_cases cap : s+t.card ≤ k+e+l ∧ 2*t.card ≤ e+l
  · rw [if_pos cap]
    by_cases skip : t.card=0 ∧ off=true
    · have out : ¬ (s+t.card ≤ k+e+l ∧ 2*t.card ≤ e+l ∧ ¬(t.card=0 ∧ off=true)) :=
        fun a => a.2.2 skip
      rw [if_neg out,if_pos skip,mul_zero]
    rw [if_pos (And.intro cap.1 (And.intro cap.2 skip)),if_neg skip,mul_assoc,mul_left_comm]
  have out : ¬ (s+t.card ≤ k+e+l ∧ 2*t.card ≤ e+l ∧ ¬(t.card=0 ∧ off=true)) :=
    fun a => cap ⟨a.1,a.2.1⟩
  rw [if_neg out,if_neg cap]

/-- Exact wide billing with the same full-coefficient evaluator as the
    narrow due terms. No separate live table or zero-price premise is needed. -/
theorem collectAt_eq_wideTally (i : Fin 3) (P : Panel) (k e l : ℕ)
    (off : Bool) (h : ¬ e+l ≤ 5) :
    collectAt i P k e l off = wideTally P k e l off := by
  rw [collectAt_wide i P k e l off h]
  simp only [wideTally,sumTo_eq]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  exact wideDue i P k e l s off t h

#print axioms collectAt_eq_wideTally
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
