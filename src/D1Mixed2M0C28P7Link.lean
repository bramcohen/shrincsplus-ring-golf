import Uniform2754IncompleteSideFlagEvidence
import Uniform2754IncompleteSideFlagFast
import Uniform2754IncompleteSideFlagDot
import D1Mixed2M0C28P7

namespace Uniform2754.SideEval.Wide.D1Mixed2M0C28P7
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1100000
set_option Elab.async false

def spec : Four.Spec :=
  ⟨2046,2,9,7,28,0,5⟩

theorem valid : spec.Valid := by
  refine ⟨?_,by decide⟩
  constructor <;> simp only [spec,Four.Spec.batch] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes ((2047-r)*4) = ones 128 ((2047-r)*4) :=
  onesDrop (by decide) (Nat.mul_le_mul_right 4 (Nat.sub_le 2047 r))

theorem fitsEq : fits = spec.batch.fits := by
  funext r z
  rw [fits,prefixEq]
  rfl

theorem bankEq0 : bank0 = spec.batch.stack 0 4 := by decide +kernel
theorem bankEq1 : bank1 = spec.batch.stack 1 4 := by decide +kernel
theorem bankEq2 : bank2 = spec.batch.stack 2 4 := by decide +kernel
theorem bankEq3 : bank3 = spec.batch.stack 3 4 := by decide +kernel
theorem bankEq4 : bank4 = spec.batch.stack 4 4 := by decide +kernel
theorem bankEq5 : bank5 = spec.batch.stack 5 4 := by decide +kernel
theorem bankEq6 : bank6 = spec.batch.stack 6 4 := by decide +kernel
theorem bankEq7 : bank7 = spec.batch.stack 7 4 := by decide +kernel
theorem bankEq8 : bank8 = spec.batch.stack 8 4 := by decide +kernel
theorem bankEq9 : bank9 = spec.batch.stack 9 4 := by decide +kernel
theorem bankEq10 : bank10 = spec.batch.stack 10 4 := by decide +kernel
theorem weightedEq (v j : ℕ) (hj : j ≤ 10) :
    weighted v j = spec.batch.weighted v j := by
  interval_cases j
  · rw [weighted,multiply0Eq,bankEq0]; rfl
  · rw [weighted,multiply1Eq,bankEq1]; rfl
  · rw [weighted,multiply2Eq,bankEq2]; rfl
  · rw [weighted,multiply3Eq,bankEq3]; rfl
  · rw [weighted,multiply4Eq,bankEq4]; rfl
  · rw [weighted,multiply5Eq,bankEq5]; rfl
  · rw [weighted,multiply6Eq,bankEq6]; rfl
  · rw [weighted,multiply7Eq,bankEq7]; rfl
  · rw [weighted,multiply8Eq,bankEq8]; rfl
  · rw [weighted,multiply9Eq,bankEq9]; rfl
  · rw [weighted,multiply10Eq,bankEq10]; rfl

theorem costEq : cost = spec.cost := by
  rw [← Four.Spec.fastEq]
  funext b v
  simp only [cost,prefixEq,weightedEq v _ (Nat.sub_le 10 _)]
  rfl

namespace Left
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 1)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 1 2046 2046 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 1 2046 1685 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 1 2046 1502 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 1 2046 1361 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 1 2046 1241 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 1 2046 1136 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 1 2046 1041 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 1 2046 1024 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 1 2046 953 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 1 2046 871 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 1 2046 794 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 1 2046 721 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 1 2046 652 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 1 2046 586 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 1 2046 523 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 1 2046 512 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 1 2046 462 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 1 2046 403 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 1 2046 346 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 1 2046 291 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 1 2046 256 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 1 2046 238 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 1 2046 186 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 1 2046 135 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 1 2046 128 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 1 2046 86 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 1 2046 64 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 1 2046 38 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 1 2046 32 z28 :=
  cut27.advance (by decide) check27
theorem cut29 : Snapshot cost fits unit 512 1 2046 16 z29 :=
  cut28.advance (by decide) check28
theorem cut30 : Snapshot cost fits unit 512 1 2046 8 z30 :=
  cut29.advance (by decide) check29
theorem cut31 : Snapshot cost fits unit 512 1 2046 4 z31 :=
  cut30.advance (by decide) check30
theorem cut32 : Snapshot cost fits unit 512 1 2046 2 z32 :=
  cut31.advance (by decide) check31
theorem cut33 : Snapshot cost fits unit 512 1 2046 0 z33 :=
  cut32.advance (by decide) check32
def sample : Nat → Frame
  | 1 => z32
  | 2 => z31
  | 3 => z30
  | 4 => z29
  | 5 => z28
  | 6 => z26
  | 7 => z24
  | 8 => z20
  | 9 => z15
  | 10 => z7
  | _ => emptyFrame
theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 10) :
    Snapshot spec.cost spec.batch.fits unit 512 1 spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j
  · exact cut32
  · exact cut31
  · exact cut30
  · exact cut29
  · exact cut28
  · exact cut26
  · exact cut24
  · exact cut20
  · exact cut15
  · exact cut7

theorem sources :
    boundary = ∑ j ∈ Finset.range 10, spec.sourceAt 1 j := by
  rw [← Four.Spec.sourceSumEq spec 1 10 sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec 1 :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end Left

namespace Right
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 2)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 2 2046 2046 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 2 2046 1723 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 2 2046 1557 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 2 2046 1428 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 2 2046 1319 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 2 2046 1223 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 2 2046 1136 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 2 2046 1056 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 2 2046 1024 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 2 2046 981 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 2 2046 911 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 2 2046 845 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 2 2046 782 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 2 2046 722 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 2 2046 664 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 2 2046 608 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 2 2046 554 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 2 2046 512 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 2 2046 502 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 2 2046 452 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 2 2046 403 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 2 2046 356 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 2 2046 310 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 2 2046 265 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 2 2046 256 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 2 2046 221 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 2 2046 178 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 2 2046 136 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 2 2046 128 z28 :=
  cut27.advance (by decide) check27
theorem cut29 : Snapshot cost fits unit 512 2 2046 95 z29 :=
  cut28.advance (by decide) check28
theorem cut30 : Snapshot cost fits unit 512 2 2046 64 z30 :=
  cut29.advance (by decide) check29
theorem cut31 : Snapshot cost fits unit 512 2 2046 55 z31 :=
  cut30.advance (by decide) check30
theorem cut32 : Snapshot cost fits unit 512 2 2046 32 z32 :=
  cut31.advance (by decide) check31
theorem cut33 : Snapshot cost fits unit 512 2 2046 16 z33 :=
  cut32.advance (by decide) check32
theorem cut34 : Snapshot cost fits unit 512 2 2046 15 z34 :=
  cut33.advance (by decide) check33
theorem cut35 : Snapshot cost fits unit 512 2 2046 8 z35 :=
  cut34.advance (by decide) check34
theorem cut36 : Snapshot cost fits unit 512 2 2046 4 z36 :=
  cut35.advance (by decide) check35
theorem cut37 : Snapshot cost fits unit 512 2 2046 2 z37 :=
  cut36.advance (by decide) check36
theorem cut38 : Snapshot cost fits unit 512 2 2046 0 z38 :=
  cut37.advance (by decide) check37
def sample : Nat → Frame
  | 1 => z37
  | 2 => z36
  | 3 => z35
  | 4 => z33
  | 5 => z32
  | 6 => z30
  | 7 => z28
  | 8 => z24
  | 9 => z17
  | 10 => z8
  | _ => emptyFrame
theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 10) :
    Snapshot spec.cost spec.batch.fits unit 512 2 spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j
  · exact cut37
  · exact cut36
  · exact cut35
  · exact cut33
  · exact cut32
  · exact cut30
  · exact cut28
  · exact cut24
  · exact cut17
  · exact cut8

theorem sources :
    boundary = ∑ j ∈ Finset.range 10, spec.sourceAt 2 j := by
  rw [← Four.Spec.sourceSumEq spec 2 10 sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec 2 :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end Right

theorem amount :
    flagDot 2047 0 0 Left.plain Right.plain +
    flagDot 2047 0 2 Left.plain Right.boundary +
    flagDot 2047 1 0 Left.plain Right.boundary +
    flagDot 2047 0 1 Left.boundary Right.plain +
    flagDot 2047 0 3 Left.boundary Right.boundary +
    flagDot 2047 1 1 Left.boundary Right.boundary +
    flagDot 2047 2 0 Left.boundary Right.plain +
    flagDot 2047 2 2 Left.boundary Right.boundary +
    flagDot 2047 3 0 Left.boundary Right.boundary = output := calculated
theorem totalEq : Left.data.total Right.data = output := amount
theorem evidence : Four.Spec.Evidence spec output :=
  ⟨valid,by decide,by decide,rfl,Left.data,Right.data,totalEq⟩
#print axioms evidence
#print axioms totalEq
#print axioms amount
end Uniform2754.SideEval.Wide.D1Mixed2M0C28P7
