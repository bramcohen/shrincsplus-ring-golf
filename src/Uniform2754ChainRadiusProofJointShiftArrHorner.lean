import Uniform2754ChainRadiusProofJointShiftArrPoly
import Uniform2754ChainRadiusProofJointShiftAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
section
section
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





def ageHorner (A B S : ℕ) (v : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0 0
  | n+1 => S * ageHorner A B S v n + A^n * (v (n+1) 0 * A + v (n+1) 1 * B)

theorem hornerEq (A B S : ℕ) (v : ℕ → ℕ → ℕ) (n : ℕ) :
    ageHorner A B S v n = ∑ z ∈ range (n+1), ∑ t ∈ range (min z 1+1),
      v z t * (A^(z-t) * B^t * S^(n-z)) := by
  induction n with
  | zero => simp [ageHorner]
  | succ n ih =>
    rw [ageHorner,ih,sum_range_succ (n:=n+1)]
    apply congrArg₂ (· + ·)
    · rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [show n+1-z=n-z+1 by have := mem_range.mp hz;omega,pow_succ]
      ac_rfl
    rw [show min (n+1) 1 = 1 by omega,sum_range_succ,sum_range_one]
    simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.sub_self,pow_zero,pow_one,pow_succ]
    ring

#print axioms hornerEq
end Reuse
end

section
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





def withOld (s : Marked) (z t : ℕ) : Marked :=
  {s with base := {s.base with three := z},three := t}

def ageLimit (q : ℕ) (s : Marked) :=
  q - s.base.lit - s.base.one - s.base.two

theorem markedYoung (q : ℕ) (s : Marked) :
    s ∈ (allMarked q).image young ↔ Sound s q ∧ young s = s := by
  rcases s with ⟨⟨k,x,y,z⟩,a,b,c⟩
  constructor
  · intro h
    obtain ⟨⟨⟨K,X,Y,Z⟩,A,B,C⟩,hm,he⟩ := mem_image.mp h
    have g := (memUniverse _ _).mp hm
    simp only [young,Marked.mk.injEq,Counts.mk.injEq] at he
    rcases he with ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    refine ⟨?_,rfl⟩
    simp only [Sound,Counts.size] at g ⊢
    omega
  rintro ⟨hs,hy⟩
  exact mem_image.mpr ⟨_,(memUniverse _ _).mpr hs,hy⟩

theorem ageFiber (q : ℕ) (y : Marked) (hy : y ∈ (allMarked q).image young) (F : Marked → ℕ) :
    (∑ s ∈ (allMarked q).filter (fun s => young s = y), F s) =
      ∑ z ∈ range (ageLimit q y+1), ∑ t ∈ range (min z 1+1), F (withOld y z t) := by
  let J := (range (ageLimit q y+1)).sigma fun z => range (min z 1+1)
  have hh := (markedYoung q y).mp hy
  symm
  trans ∑ p ∈ J, F (withOld y p.1 p.2)
  · simp only [J,sum_sigma]
  refine sum_bij' (fun p _ => withOld y p.1 p.2)
    (fun s _ => ⟨s.base.three,s.three⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z,t⟩ hp
    rcases y with ⟨⟨K,X,Y,Z⟩,A,B,C⟩
    refine mem_filter.mpr ⟨(memUniverse _ _).mpr ?_,hh.2⟩
    simp only [J,mem_sigma,mem_range,ageLimit,withOld,Sound,Counts.size] at hh hp ⊢
    omega
  · rintro ⟨⟨k,x,y',z⟩,a,b,c⟩ hp
    rcases y with ⟨⟨K,X,Y,Z⟩,A,B,C⟩
    simp only [J,mem_sigma,mem_range,ageLimit,mem_filter,memUniverse,young,Sound,
      Counts.size,Marked.mk.injEq,Counts.mk.injEq] at hp ⊢
    omega
  · rintro ⟨z,t⟩ _
    rfl
  · intro s hs
    rw [←(mem_filter.mp hs).2]
    rfl
  · intros;rfl
#print axioms ageFiber
end Reuse
end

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
