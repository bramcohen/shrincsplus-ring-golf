import Uniform2754ChainRadiusProofJointShiftLightCaps
import Uniform2754ChainRadiusProofJointShiftLightSubtotal
import Uniform2754ChainRadiusProofJointShiftLightPrune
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

open WideFinal

def oneTerm (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :=
  let E := x%4
  let L := x/4
  let z := WideFinal.advance w E L
  let H := fun t : Bool => if t then L else E
  if w.k+w.x+E+L ≤ 3 ∧ z.k≤1 then
    rowWeight 3 (Event.width i) w x *
      (WideFinal.weight 5 (Event.width i) w.k H 3 (3-z.k) (E+L) z.k ∅ {d} * leanSolo d z)
  else 0

theorem oneTermLe (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :
    rowWeight 3 (Event.width i) w x * contracted 5 gridUnit i 3 d false false w (x%4) (x/4)
      ≤ oneTerm i d w x := by
  by_cases legal : w.k+w.x+x%4+x/4 ≤ 3
  · refine (Nat.mul_le_mul_left _ (oneMaskLe gridUnit i d w (x%4) (x/4) (by omega))).trans ?_
    unfold oneTerm WideFinal.oneMask
    dsimp only
    by_cases low : (WideFinal.advance w (x%4) (x/4)).k ≤ 1
    · rw [if_pos low,if_pos ⟨legal,low⟩,leanSoloEq d _ low]
    · rw [if_neg low,mul_zero]
      exact Nat.zero_le _
  · have e : rowWeight 3 (Event.width i) w x = 0 := if_neg legal
    rw [e,zero_mul]
    exact Nat.zero_le _

def fastThree (i : Fin 3) (d : Fin 4) : EndPrice :=
  fun h j w => if h || j then 0 else sumTo (oneTerm i d w) 16

theorem fastThreeLe (i : Fin 3) (d : Fin 4) (h j : Bool) (w : Window) :
    fast 5 gridUnit i 3 d h j w ≤ fastThree i d h j w := by
  by_cases high : h=true ∨ j=true
  · rw [noDuePrice _ _ _ _ _ high]
    exact Nat.zero_le _
  have f : h=false := by cases h <;> simp_all
  have g : j=false := by cases j <;> simp_all
  subst h j
  change _ ≤ sumTo _ _
  rw [sumTo_eq]
  exact sum_le_sum fun x _ => oneTermLe i d w x

#print axioms fastThreeLe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
