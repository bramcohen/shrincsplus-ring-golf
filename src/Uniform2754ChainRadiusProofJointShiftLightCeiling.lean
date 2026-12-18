import Uniform2754ChainRadiusProofJointShiftLightMax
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


def ceilingTerm (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :=
  let E := x%4
  let L := x/4
  let z := WideFinal.advance w E L
  if w.k+w.x+E+L ≤ 3 ∧ z.k≤1 then
    rowWeight 3 (Event.width i) w x * (8 * looseMask w.k E L * leanSolo d z)
  else 0

theorem maxOneTerm (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :
    oneTerm i d w x ≤ ceilingTerm i d w x := by
  unfold oneTerm ceilingTerm
  dsimp only
  split
  · next h =>
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (topMaskBound _ _ _ _ _ h.2))
  exact le_rfl

def ceilingThree (i : Fin 3) (d : Fin 4) : EndPrice :=
  fun h j w => if h || j then 0 else sumTo (ceilingTerm i d w) 16

theorem applyCeiling : Billed ceilingThree 3 := by
  intro i d h j w
  refine (fastThreeLe _ _ _ _ _).trans ?_
  unfold fastThree ceilingThree
  split
  · exact le_rfl
  simp only [sumTo_eq]
  exact sum_le_sum fun x _ => maxOneTerm i d w x

theorem ceilingProbe :
    let x := ceilingThree 0 0 false false ⟨0,0,0,0,0,0,0⟩
    0 < x ∧ x * 10^14 ≤ rowUnit gridUnit 3 := by decide +kernel

#print axioms applyCeiling
#print axioms ceilingProbe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
