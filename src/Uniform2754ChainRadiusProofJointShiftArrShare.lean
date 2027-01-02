import Uniform2754ChainRadiusProofJointShiftArrPoly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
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
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
section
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
end

def gateWord (u b R q a t : ℕ) :=
  1 + rateUnit u b false a t * R + rateUnit u b true a t * R^(q+1)

def yellowTerm (u b R q : ℕ) (w : Window) :=
  Paired.palette (Paired.Duty.erased w).ty w.y
    (fun c => gateWord u b R q 2 (Paired.Duty.RefinedGate.trim w 2 c))

def oldTerm (u b R q : ℕ) (w : Window) :=
  Paired.palette (Paired.Duty.erased w).tz w.z
    (fun c => gateWord u b R q 3 (Paired.Duty.RefinedGate.trim w 3 c)) *
      (1 + num u b * R + num u b * R^(q+1))^(q-w.k-w.x-w.y-w.z)

theorem factorTerm (u b R q : ℕ) (w : Window) :
    Paired.Duty.RefinedGate.integerBlock w u b q R (R^(q+1)) =
    yellowTerm u b R q w * oldTerm u b R q w := by
  simp only [Paired.Duty.RefinedGate.integerBlock,blockProduct,one_pow,one_mul,
    Paired.Duty.erased,gateWord,yellowTerm,oldTerm,mul_assoc]

theorem yellowEq (u b R q : ℕ) (s : Marked) :
    yellowTerm u b R q (Paired.Duty.start s) = yellowTerm u b R q (Paired.Duty.start (young s)) := by
  simp [yellowTerm,Paired.Duty.start,young,Paired.Duty.erased,Paired.Duty.RefinedGate.trim]

def gatheredAge (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) (R : ℕ) :=
  yellowTerm u b R q (Paired.Duty.start y) *
    ∑ s ∈ I.filter (fun s => young s = y), v s * oldTerm u b R q (Paired.Duty.start s)

theorem ageEq (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) (R : ℕ) :
    gatheredAge u b q I v y R = arrivalSum u b q I v y R := by
  rw [gatheredAge,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [factorTerm,yellowEq u b R q s,(mem_filter.mp hs).2]
  ac_rfl

theorem ageRead (u b q : ℕ) (I : Finset Marked) (v : Marked → ℕ) (y : Marked) :
    let R := gatheredAge u b q I v y 1 + 1
    _root_.Alias29.Radix.unpack R (gatheredAge u b q I v y R) = groupedWord u b q I v y := by
  simp only [ageEq]
  exact groupPack u b q I v y
#print axioms ageRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
