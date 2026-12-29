import Uniform2754IncompleteSideBatchTotal
import Uniform2754IncompleteSideCertificate
import D1Plain5P8

namespace Uniform2754.SideEval.Wide.D1Plain5P8
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option Elab.async false

def spec : Batch :=
  ⟨2043, 5, 7, 8, 112, 70, 29, 68, 3, 5,
    fun i => ([10, 8, 28] : List ℕ).getD i 0,
    fun i => ([1, 1, 1] : List ℕ).getD i 3⟩

theorem grid : spec.Grid := by
  constructor <;> simp only [spec] <;> decide

theorem prefixEq (r : ℕ) :
    prefixOnes ((2044-r)*3) = ones 112 ((2044-r)*3) :=
  onesDrop (by decide) (Nat.mul_le_mul_right 3 (Nat.sub_le 2044 r))

theorem fitsEq : fits = spec.fits := by
  funext r z
  rw [fits,prefixEq]
  rfl


theorem bankEq0 : bank0 = spec.stack 0 3 := by decide +kernel
theorem bankEq1 : bank1 = spec.stack 1 3 := by decide +kernel
theorem bankEq2 : bank2 = spec.stack 2 3 := by decide +kernel
theorem bankEq3 : bank3 = spec.stack 3 3 := by decide +kernel
theorem bankEq4 : bank4 = spec.stack 4 3 := by decide +kernel
theorem bankEq5 : bank5 = spec.stack 5 3 := by decide +kernel
theorem bankEq6 : bank6 = spec.stack 6 3 := by decide +kernel
theorem bankEq7 : bank7 = spec.stack 7 3 := by decide +kernel
theorem bankEq8 : bank8 = spec.stack 8 3 := by decide +kernel
theorem bankEq9 : bank9 = spec.stack 9 3 := by decide +kernel
theorem bankEq10 : bank10 = spec.stack 10 3 := by decide +kernel
theorem weightedEq (v j : ℕ) (hj : j ≤ 10) :
    weighted v j = spec.weighted v j := by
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
theorem maskEq0 : 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735 = vec 112 3 (fun k =>
    if spec.keep k 0 then 2^112-1 else 0) := by decide +kernel
theorem maskEq1 : 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735 = vec 112 3 (fun k =>
    if spec.keep k 1 then 2^112-1 else 0) := by decide +kernel
theorem maskEq2 : 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735 = vec 112 3 (fun k =>
    if spec.keep k 2 then 2^112-1 else 0) := by decide +kernel

theorem allowEq (v j : ℕ) : allow v j = spec.allow v j := by
  match j with
  | 0 => rw [allow,maskEq0]; rfl
  | 1 => rw [allow,maskEq1]; rfl
  | 2 => rw [allow,maskEq2]; rfl
  | i+3 => rw [allow,Batch.allow,if_neg (by omega)] <;> omega

theorem costEq : cost = spec.cost := by
  funext e v
  simp only [cost,prefixEq,allowEq,weightedEq v _ (Nat.sub_le 10 _),
    Batch.cost,decode,combine,upward,roundUp,Nat.shiftLeft_eq,one_mul,Nat.mul_assoc]
  rfl

theorem verifiedLeft : spec.checked 4 Left.result := by
  refine ⟨?_,Left.ok⟩
  have h := Left.chain
  rw [Left.runSide,costEq,fitsEq] at h
  exact h

theorem verifiedRight : spec.checked 5 Right.result := by
  refine ⟨?_,Right.ok⟩
  have h := Right.chain
  rw [Right.runSide,costEq,fitsEq] at h
  exact h

theorem amount0 :
    spec.amount 0 0 Left.result Right.result = output.getD 0 0 :=
  congrArg (fun xs => xs.getD 0 0) calculated
theorem fitsL0 : fits 0 Left.values.1 = true := by decide +kernel
theorem fitsR0 : fits 0 Right.values.1 = true := by decide +kernel
theorem bound0 :
    block 0 5 7 10 8 (2^68) 0 2044 ≤ output.getD 0 0 := by
  have h := Batch.blockLe (k := 0) (m := 0) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL0) (by rw [←fitsEq]; exact fitsR0)
  have e := h.trans_eq amount0
  change block 0 spec.L spec.h (spec.cap 0) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    Option.getD] at e
  exact e
def key0 : Key 0 5 7 10 :=
  ⟨8, 68, output.getD 0 0, by decide, by decide, by decide, bound0⟩
#print axioms key0
theorem amount1 :
    spec.amount 0 1 Left.result Right.result = output.getD 1 0 :=
  congrArg (fun xs => xs.getD 1 0) calculated
theorem fitsL1 : fits 0 Left.values.2 = true := by decide +kernel
theorem fitsR1 : fits 0 Right.values.2 = true := by decide +kernel
theorem bound1 :
    block 1 5 7 10 8 (2^68) 0 2044 ≤ output.getD 1 0 := by
  have h := Batch.blockLe (k := 0) (m := 1) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL1) (by rw [←fitsEq]; exact fitsR1)
  have e := h.trans_eq amount1
  change block 1 spec.L spec.h (spec.cap 0) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    Option.getD] at e
  exact e
def key1 : Key 1 5 7 10 :=
  ⟨8, 68, output.getD 1 0, by decide, by decide, by decide, bound1⟩
#print axioms key1
theorem amount2 :
    spec.amount 1 0 Left.result Right.result = output.getD 2 0 :=
  congrArg (fun xs => xs.getD 2 0) calculated
theorem fitsL2 : fits 0 Left.values.1 = true := by decide +kernel
theorem fitsR2 : fits 0 Right.values.1 = true := by decide +kernel
theorem bound2 :
    block 0 5 7 8 8 (2^68) 0 2044 ≤ output.getD 2 0 := by
  have h := Batch.blockLe (k := 1) (m := 0) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL2) (by rw [←fitsEq]; exact fitsR2)
  have e := h.trans_eq amount2
  change block 0 spec.L spec.h (spec.cap 1) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] at e
  exact e
def key2 : Key 0 5 7 8 :=
  ⟨8, 68, output.getD 2 0, by decide, by decide, by decide, bound2⟩
#print axioms key2
theorem amount3 :
    spec.amount 1 1 Left.result Right.result = output.getD 3 0 :=
  congrArg (fun xs => xs.getD 3 0) calculated
theorem fitsL3 : fits 0 Left.values.2 = true := by decide +kernel
theorem fitsR3 : fits 0 Right.values.2 = true := by decide +kernel
theorem bound3 :
    block 1 5 7 8 8 (2^68) 0 2044 ≤ output.getD 3 0 := by
  have h := Batch.blockLe (k := 1) (m := 1) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL3) (by rw [←fitsEq]; exact fitsR3)
  have e := h.trans_eq amount3
  change block 1 spec.L spec.h (spec.cap 1) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] at e
  exact e
def key3 : Key 1 5 7 8 :=
  ⟨8, 68, output.getD 3 0, by decide, by decide, by decide, bound3⟩
#print axioms key3
theorem amount4 :
    spec.amount 2 0 Left.result Right.result = output.getD 4 0 :=
  congrArg (fun xs => xs.getD 4 0) calculated
theorem fitsL4 : fits 0 Left.values.1 = true := by decide +kernel
theorem fitsR4 : fits 0 Right.values.1 = true := by decide +kernel
theorem bound4 :
    block 0 5 7 28 8 (2^68) 0 2044 ≤ output.getD 4 0 := by
  have h := Batch.blockLe (k := 2) (m := 0) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL4) (by rw [←fitsEq]; exact fitsR4)
  have e := h.trans_eq amount4
  change block 0 spec.L spec.h (spec.cap 2) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] at e
  exact e
def key4 : Key 0 5 7 28 :=
  ⟨8, 68, output.getD 4 0, by decide, by decide, by decide, bound4⟩
#print axioms key4
theorem amount5 :
    spec.amount 2 1 Left.result Right.result = output.getD 5 0 :=
  congrArg (fun xs => xs.getD 5 0) calculated
theorem fitsL5 : fits 0 Left.values.2 = true := by decide +kernel
theorem fitsR5 : fits 0 Right.values.2 = true := by decide +kernel
theorem bound5 :
    block 1 5 7 28 8 (2^68) 0 2044 ≤ output.getD 5 0 := by
  have h := Batch.blockLe (k := 2) (m := 1) grid (by decide) (by decide)
    (by decide) (by decide) verifiedLeft verifiedRight
    (by rw [←fitsEq]; exact fitsL5) (by rw [←fitsEq]; exact fitsR5)
  have e := h.trans_eq amount5
  change block 1 spec.L spec.h (spec.cap 2) spec.p spec.scale 0 (2049-spec.L) ≤ _ at e
  simp only [Batch.scale, spec, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD] at e
  exact e
def key5 : Key 1 5 7 28 :=
  ⟨8, 68, output.getD 5 0, by decide, by decide, by decide, bound5⟩
#print axioms key5
#print axioms verifiedLeft
#print axioms verifiedRight
end Uniform2754.SideEval.Wide.D1Plain5P8
