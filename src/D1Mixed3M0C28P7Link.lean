import Uniform2754IncompleteSideFlagEvidence
import Uniform2754IncompleteSideFlagFast
import Uniform2754IncompleteSideFlagDot
import D1Mixed3M0C28P7

namespace Uniform2754.SideEval.Wide.D1Mixed3M0C28P7
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1100000
set_option Elab.async false

def spec : Four.Spec :=
  ⟨2045,3,8,7,28,0,5⟩

theorem valid : spec.Valid := by
  refine ⟨?_,by decide⟩
  constructor <;> simp only [spec,Four.Spec.batch] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes ((2046-r)*4) = ones 128 ((2046-r)*4) :=
  onesDrop (by decide) (Nat.mul_le_mul_right 4 (Nat.sub_le 2046 r))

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
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 2)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 2 2045 2045 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 2 2045 1722 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 2 2045 1556 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 2 2045 1427 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 2 2045 1318 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 2 2045 1222 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 2 2045 1135 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 2 2045 1055 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 2 2045 1024 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 2 2045 980 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 2 2045 910 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 2 2045 844 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 2 2045 781 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 2 2045 721 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 2 2045 663 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 2 2045 607 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 2 2045 553 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 2 2045 512 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 2 2045 501 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 2 2045 451 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 2 2045 402 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 2 2045 355 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 2 2045 309 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 2 2045 264 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 2 2045 256 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 2 2045 220 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 2 2045 177 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 2 2045 135 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 2 2045 128 z28 :=
  cut27.advance (by decide) check27
theorem cut29 : Snapshot cost fits unit 512 2 2045 94 z29 :=
  cut28.advance (by decide) check28
theorem cut30 : Snapshot cost fits unit 512 2 2045 64 z30 :=
  cut29.advance (by decide) check29
theorem cut31 : Snapshot cost fits unit 512 2 2045 54 z31 :=
  cut30.advance (by decide) check30
theorem cut32 : Snapshot cost fits unit 512 2 2045 32 z32 :=
  cut31.advance (by decide) check31
theorem cut33 : Snapshot cost fits unit 512 2 2045 16 z33 :=
  cut32.advance (by decide) check32
theorem cut34 : Snapshot cost fits unit 512 2 2045 14 z34 :=
  cut33.advance (by decide) check33
theorem cut35 : Snapshot cost fits unit 512 2 2045 8 z35 :=
  cut34.advance (by decide) check34
theorem cut36 : Snapshot cost fits unit 512 2 2045 4 z36 :=
  cut35.advance (by decide) check35
theorem cut37 : Snapshot cost fits unit 512 2 2045 2 z37 :=
  cut36.advance (by decide) check36
theorem cut38 : Snapshot cost fits unit 512 2 2045 0 z38 :=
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
end Left

namespace Right
theorem verified : Chain (segment spec.cost spec.batch.fits unit 512 3)
    spec.last emptyFrame result ∧ result.2.2 = true := by
  have h := chain
  rw [runSide,costEq,fitsEq] at h
  exact ⟨h,ok⟩

theorem cut0 : Snapshot cost fits unit 512 3 2045 2045 z0 :=
  Snapshot.initial
theorem cut1 : Snapshot cost fits unit 512 3 2045 1752 z1 :=
  cut0.advance (by decide) check0
theorem cut2 : Snapshot cost fits unit 512 3 2045 1598 z2 :=
  cut1.advance (by decide) check1
theorem cut3 : Snapshot cost fits unit 512 3 2045 1479 z3 :=
  cut2.advance (by decide) check2
theorem cut4 : Snapshot cost fits unit 512 3 2045 1378 z4 :=
  cut3.advance (by decide) check3
theorem cut5 : Snapshot cost fits unit 512 3 2045 1289 z5 :=
  cut4.advance (by decide) check4
theorem cut6 : Snapshot cost fits unit 512 3 2045 1209 z6 :=
  cut5.advance (by decide) check5
theorem cut7 : Snapshot cost fits unit 512 3 2045 1135 z7 :=
  cut6.advance (by decide) check6
theorem cut8 : Snapshot cost fits unit 512 3 2045 1066 z8 :=
  cut7.advance (by decide) check7
theorem cut9 : Snapshot cost fits unit 512 3 2045 1024 z9 :=
  cut8.advance (by decide) check8
theorem cut10 : Snapshot cost fits unit 512 3 2045 1001 z10 :=
  cut9.advance (by decide) check9
theorem cut11 : Snapshot cost fits unit 512 3 2045 940 z11 :=
  cut10.advance (by decide) check10
theorem cut12 : Snapshot cost fits unit 512 3 2045 882 z12 :=
  cut11.advance (by decide) check11
theorem cut13 : Snapshot cost fits unit 512 3 2045 826 z13 :=
  cut12.advance (by decide) check12
theorem cut14 : Snapshot cost fits unit 512 3 2045 773 z14 :=
  cut13.advance (by decide) check13
theorem cut15 : Snapshot cost fits unit 512 3 2045 722 z15 :=
  cut14.advance (by decide) check14
theorem cut16 : Snapshot cost fits unit 512 3 2045 672 z16 :=
  cut15.advance (by decide) check15
theorem cut17 : Snapshot cost fits unit 512 3 2045 624 z17 :=
  cut16.advance (by decide) check16
theorem cut18 : Snapshot cost fits unit 512 3 2045 578 z18 :=
  cut17.advance (by decide) check17
theorem cut19 : Snapshot cost fits unit 512 3 2045 533 z19 :=
  cut18.advance (by decide) check18
theorem cut20 : Snapshot cost fits unit 512 3 2045 512 z20 :=
  cut19.advance (by decide) check19
theorem cut21 : Snapshot cost fits unit 512 3 2045 489 z21 :=
  cut20.advance (by decide) check20
theorem cut22 : Snapshot cost fits unit 512 3 2045 446 z22 :=
  cut21.advance (by decide) check21
theorem cut23 : Snapshot cost fits unit 512 3 2045 404 z23 :=
  cut22.advance (by decide) check22
theorem cut24 : Snapshot cost fits unit 512 3 2045 363 z24 :=
  cut23.advance (by decide) check23
theorem cut25 : Snapshot cost fits unit 512 3 2045 323 z25 :=
  cut24.advance (by decide) check24
theorem cut26 : Snapshot cost fits unit 512 3 2045 284 z26 :=
  cut25.advance (by decide) check25
theorem cut27 : Snapshot cost fits unit 512 3 2045 256 z27 :=
  cut26.advance (by decide) check26
theorem cut28 : Snapshot cost fits unit 512 3 2045 246 z28 :=
  cut27.advance (by decide) check27
theorem cut29 : Snapshot cost fits unit 512 3 2045 209 z29 :=
  cut28.advance (by decide) check28
theorem cut30 : Snapshot cost fits unit 512 3 2045 172 z30 :=
  cut29.advance (by decide) check29
theorem cut31 : Snapshot cost fits unit 512 3 2045 136 z31 :=
  cut30.advance (by decide) check30
theorem cut32 : Snapshot cost fits unit 512 3 2045 128 z32 :=
  cut31.advance (by decide) check31
theorem cut33 : Snapshot cost fits unit 512 3 2045 101 z33 :=
  cut32.advance (by decide) check32
theorem cut34 : Snapshot cost fits unit 512 3 2045 66 z34 :=
  cut33.advance (by decide) check33
theorem cut35 : Snapshot cost fits unit 512 3 2045 64 z35 :=
  cut34.advance (by decide) check34
theorem cut36 : Snapshot cost fits unit 512 3 2045 32 z36 :=
  cut35.advance (by decide) check35
theorem cut37 : Snapshot cost fits unit 512 3 2045 16 z37 :=
  cut36.advance (by decide) check36
theorem cut38 : Snapshot cost fits unit 512 3 2045 8 z38 :=
  cut37.advance (by decide) check37
theorem cut39 : Snapshot cost fits unit 512 3 2045 4 z39 :=
  cut38.advance (by decide) check38
theorem cut40 : Snapshot cost fits unit 512 3 2045 2 z40 :=
  cut39.advance (by decide) check39
theorem cut41 : Snapshot cost fits unit 512 3 2045 0 z41 :=
  cut40.advance (by decide) check40
def sample : Nat → Frame
  | 1 => z40
  | 2 => z39
  | 3 => z38
  | 4 => z37
  | 5 => z36
  | 6 => z35
  | 7 => z32
  | 8 => z27
  | 9 => z20
  | 10 => z9
  | _ => emptyFrame
theorem snapshots (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 10) :
    Snapshot spec.cost spec.batch.fits unit 512 3 spec.last (2^j) (sample j) := by
  rw [←costEq,←fitsEq]
  interval_cases j
  · exact cut40
  · exact cut39
  · exact cut38
  · exact cut37
  · exact cut36
  · exact cut35
  · exact cut32
  · exact cut27
  · exact cut20
  · exact cut9

theorem sources :
    boundary = ∑ j ∈ Finset.range 10, spec.sourceAt 3 j := by
  rw [← Four.Spec.sourceSumEq spec 3 10 sample snapshots]
  simp only [Four.Spec.sourceSum,Nat.zero_add]
  rfl

def data : Four.Spec.Run spec 3 :=
  Four.Spec.Run.ofResult result boundary verified sources plainFits boundaryFits

#print axioms data
#print axioms sources
#print axioms snapshots
#print axioms verified
end Right

theorem amount :
    flagDot 2046 0 0 Left.plain Right.plain +
    flagDot 2046 0 2 Left.plain Right.boundary +
    flagDot 2046 1 0 Left.plain Right.boundary +
    flagDot 2046 0 1 Left.boundary Right.plain +
    flagDot 2046 0 3 Left.boundary Right.boundary +
    flagDot 2046 1 1 Left.boundary Right.boundary +
    flagDot 2046 2 0 Left.boundary Right.plain +
    flagDot 2046 2 2 Left.boundary Right.boundary +
    flagDot 2046 3 0 Left.boundary Right.boundary = output := calculated
theorem totalEq : Left.data.total Right.data = output := amount
theorem evidence : Four.Spec.Evidence spec output :=
  ⟨valid,by decide,by decide,rfl,Left.data,Right.data,totalEq⟩
#print axioms evidence
#print axioms totalEq
#print axioms amount
end Uniform2754.SideEval.Wide.D1Mixed3M0C28P7
