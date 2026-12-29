import Uniform2754IncompleteSideFlagEvidence
import Uniform2754IncompleteSideFlagFast
import Uniform2754IncompleteSideFlagDot
import D1Mixed1M1C10P7

namespace Uniform2754.SideEval.Wide.D1Mixed1M1C10P7
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1100000
set_option Elab.async false

def spec : Four.Spec :=
  ⟨2047,1,10,7,10,1,4⟩

theorem valid : spec.Valid := by
  refine ⟨?_,by decide⟩
  constructor <;> simp only [spec,Four.Spec.batch] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes ((2048-r)*4) = ones 128 ((2048-r)*4) :=
  onesDrop (by decide) (Nat.mul_le_mul_right 4 (Nat.sub_le 2048 r))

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
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 0)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 0 2047 2047 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 0 2047 1634 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 0 2047 1429 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 0 2047 1270 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 0 2047 1136 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 0 2047 1018 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 0 2047 911 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 0 2047 813 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 0 2047 722 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 0 2047 636 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 0 2047 555 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 0 2047 512 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 0 2047 478 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 0 2047 404 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 0 2047 333 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 0 2047 265 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 0 2047 256 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 0 2047 199 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 0 2047 135 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 0 2047 128 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 0 2047 73 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 0 2047 64 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 0 2047 32 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 0 2047 16 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 0 2047 13 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 0 2047 8 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 0 2047 4 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 0 2047 2 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 0 2047 0 z28 :=
  cut27.advance (by decide) check27
def sample : Nat → Frame
  | 1 => z27
  | 2 => z26
  | 3 => z25
  | 4 => z23
  | 5 => z22
  | 6 => z21
  | 7 => z19
  | 8 => z16
  | 9 => z11
  | _ => emptyFrame
theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 9) :
    Snapshot spec.cost spec.batch.fits unit 512 0 spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j
  · exact cut27
  · exact cut26
  · exact cut25
  · exact cut23
  · exact cut22
  · exact cut21
  · exact cut19
  · exact cut16
  · exact cut11

theorem sources :
    boundary = ∑ j ∈ Finset.range 9, spec.sourceAt 0 j := by
  rw [← Four.Spec.sourceSumEq spec 0 9 sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec 0 :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end Left

namespace Right
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 1)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 1 2047 2047 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 1 2047 1686 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 1 2047 1503 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 1 2047 1362 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 1 2047 1242 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 1 2047 1137 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 1 2047 1042 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 1 2047 954 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 1 2047 872 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 1 2047 795 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 1 2047 722 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 1 2047 653 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 1 2047 587 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 1 2047 524 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 1 2047 512 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 1 2047 463 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 1 2047 404 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 1 2047 347 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 1 2047 292 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 1 2047 256 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 1 2047 239 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 1 2047 187 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 1 2047 136 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 1 2047 128 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 1 2047 87 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 1 2047 64 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 1 2047 39 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 1 2047 32 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 1 2047 16 z28 :=
  cut27.advance (by decide) check27
theorem cut29 : Snapshot cost fits unit 512 1 2047 8 z29 :=
  cut28.advance (by decide) check28
theorem cut30 : Snapshot cost fits unit 512 1 2047 4 z30 :=
  cut29.advance (by decide) check29
theorem cut31 : Snapshot cost fits unit 512 1 2047 2 z31 :=
  cut30.advance (by decide) check30
theorem cut32 : Snapshot cost fits unit 512 1 2047 0 z32 :=
  cut31.advance (by decide) check31
def sample : Nat → Frame
  | 1 => z31
  | 2 => z30
  | 3 => z29
  | 4 => z28
  | 5 => z27
  | 6 => z25
  | 7 => z23
  | 8 => z19
  | 9 => z14
  | _ => emptyFrame
theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 9) :
    Snapshot spec.cost spec.batch.fits unit 512 1 spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j
  · exact cut31
  · exact cut30
  · exact cut29
  · exact cut28
  · exact cut27
  · exact cut25
  · exact cut23
  · exact cut19
  · exact cut14

theorem sources :
    boundary = ∑ j ∈ Finset.range 9, spec.sourceAt 1 j := by
  rw [← Four.Spec.sourceSumEq spec 1 9 sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec 1 :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end Right

theorem amount :
    flagDot 2048 0 0 Left.plain Right.plain +
    flagDot 2048 0 2 Left.plain Right.boundary +
    flagDot 2048 1 0 Left.plain Right.boundary +
    flagDot 2048 0 1 Left.boundary Right.plain +
    flagDot 2048 0 3 Left.boundary Right.boundary +
    flagDot 2048 1 1 Left.boundary Right.boundary +
    flagDot 2048 2 0 Left.boundary Right.plain +
    flagDot 2048 2 2 Left.boundary Right.boundary +
    flagDot 2048 3 0 Left.boundary Right.boundary = output := calculated
theorem totalEq : Left.data.total Right.data = output := amount
theorem evidence : Four.Spec.Evidence spec output :=
  ⟨valid,by decide,by decide,rfl,Left.data,Right.data,totalEq⟩
#print axioms evidence
#print axioms totalEq
#print axioms amount
end Uniform2754.SideEval.Wide.D1Mixed1M1C10P7
