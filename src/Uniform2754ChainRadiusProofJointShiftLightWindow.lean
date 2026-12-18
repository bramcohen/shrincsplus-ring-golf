import Uniform2754ChainRadiusProofJointShiftLightCeiling
import Uniform2754ChainRadiusProofJointShiftLightBands
import Uniform2754ChainRadiusProofJointShiftLightSums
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

def upperEntry (w : Window) (x : ℕ) :=
  let E := x%4
  let L := x/4
  let s := w.k+E+L
  if w.k+w.x+E+L ≤ 3 ∧ s≤1 then
    rowWeight 3 16 w x * (8 * looseMask w.k E L * upperSolo s w.x)
  else 0

theorem upperEntryLe (i : Fin 3) (d : Fin 4) (w : Window) (x : ℕ) :
    ceilingTerm i d w x ≤ upperEntry w x := by
  unfold ceilingTerm upperEntry
  dsimp only [WideFinal.advance]
  split
  · have g := upperSoloLe d (WideFinal.advance w (x%4) (x/4))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)
  exact le_rfl

def restricted (w : Window) := upperEntry w 0 + upperEntry w 1 + upperEntry w 4

theorem restrictThree (i : Fin 3) (d : Fin 4) (w : Window) :
    ceilingThree i d false false w ≤ restricted w := by
  change sumTo _ _ ≤ _
  rw [sumTo_eq]
  refine le_trans (sum_le_sum (fun x _ => upperEntryLe i d w x)) ?_
  have e : ({0,1,4} : Finset ℕ) ⊆ range 16 := by decide
  rw [← sum_subset e (f:=upperEntry w) (by
    intro x _ h
    simp only [mem_insert,mem_singleton] at h
    unfold upperEntry
    dsimp only
    rw [if_neg (by omega)])]
  simp [restricted,add_assoc]

def taggedCap (k : ℕ) :=
  if k=0 then rowUnit gridUnit 3 / 10^15 else
  if k=1 then rowUnit gridUnit 3 / 10^14 else 0

#print axioms restrictThree
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
