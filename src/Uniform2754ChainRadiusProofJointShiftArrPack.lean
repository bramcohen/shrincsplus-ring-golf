import Uniform2754ChainRadiusProofJointShiftArrPoly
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




open Polynomial Paired.Duty.RefinedGate

def arrivalSum (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) (R : ℕ) :=
  ∑ s ∈ I.filter (fun s => young s = y),
    v s * Paired.Duty.RefinedGate.integerBlock (Paired.Duty.start s) u b q R (R^(q+1))

theorem groupRead (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) (R r : ℕ)
    (h : arrivalSum u b q I v y 1 < R) :
    _root_.Alias29.Radix.unpack R (arrivalSum u b q I v y R) r = groupedWord u b q I v y r := by
  let P : Polynomial ℕ := ∑ s ∈ I.filter (fun s => young s = y),
    Polynomial.C (v s) * arrivalPoly (Paired.Duty.start s) u b q
  have e (x : ℕ) : P.eval x = arrivalSum u b q I v y x := by
    simp only [P,eval_finsetSum,eval_mul,eval_C,arrivalEval,arrivalSum]
  rw [←e] at h ⊢
  rw [readEval _ _ _ h]
  simp only [P,finsetSum_coeff,coeff_C_mul,groupedWord,incomingWord,arrivalRead]

def arrivalBase (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) :=
  arrivalSum u b q I v y 1 + 1

theorem groupPack (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) :
    let R := arrivalBase u b q I v y
    _root_.Alias29.Radix.unpack R (arrivalSum u b q I v y R) = groupedWord u b q I v y := by
  intro R
  funext r
  exact groupRead u b q I v y _ _ (Nat.lt_succ_self _)
#print axioms groupPack
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
