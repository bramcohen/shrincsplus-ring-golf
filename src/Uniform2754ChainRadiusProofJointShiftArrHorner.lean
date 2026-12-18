import Uniform2754ChainRadiusProofJointShiftHorner
import Uniform2754ChainRadiusProofJointShiftAgeFiber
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






def spareWord (u b R q : ℕ) := 1 + num u b * R + num u b * R^(q+1)

theorem oldFormula (u b R q : ℕ) (y : Marked) (z t : ℕ)
    (ht : t ≤ min z 1) :
    oldTerm u b R q (Paired.Duty.start (withOld y z t)) =
      gateWord u b R q 3 1 ^ (z-t) * gateWord u b R q 3 2 ^ t *
        spareWord u b R q ^ (ageLimit q y-z) := by
  have et : t ≠ 3 := by omega
  simp only [oldTerm,Paired.Duty.start,withOld,Paired.Duty.erased,Paired.Duty.eraseThree,
    Paired.palette,Paired.Duty.RefinedGate.trim,spareWord,ageLimit,if_neg et]
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
  · simp
  · simp [min_eq_left (show 1≤z by omega)]

def packedInput (u b q : ℕ) (v : Marked → ℕ) (y : Marked) (R : ℕ) :=
  yellowTerm u b R q (Paired.Duty.start y) *
    ageHorner (gateWord u b R q 3 1) (gateWord u b R q 3 2) (spareWord u b R q)
      (fun z t => v (withOld y z t)) (ageLimit q y)

theorem packedInputEq (u b q : ℕ) (v : Marked → ℕ) (y : Marked) (R : ℕ)
    (hy : y ∈ (allMarked q).image young) :
    gatheredAge u b q (allMarked q) v y R = packedInput u b q v y R := by
  rw [gatheredAge,ageFiber q y hy,packedInput,hornerEq]
  refine congrArg (_ * ·) (sum_congr rfl fun z _ => sum_congr rfl fun t ht => ?_)
  rw [oldFormula _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp ht))]

theorem packedInputRead (u b q : ℕ) (v : Marked → ℕ) (y : Marked)
    (hy : y ∈ (allMarked q).image young) :
    let R := packedInput u b q v y 1 + 1
    _root_.Alias29.Radix.unpack R (packedInput u b q v y R) = groupedWord u b q (allMarked q) v y := by
  simpa only [packedInputEq u b q v y _ hy] using ageRead u b q (allMarked q) v y
#print axioms packedInputRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
