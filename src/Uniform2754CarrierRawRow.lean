import Uniform2754CarrierReturnSeries

/-! Translate the checked integer row back to rational charges. Each
entry supplies a reversed factorial seed and a menu at a specified
occupancy and early count. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset CarrierRawMenu
noncomputable section

structure Input where
  seed : List ℕ
  fs : List Slot
  a : ℕ
  e : ℕ

def polynomial : List ℕ → ℕ[X]
  | [] => 0
  | x::xs => C x + X * polynomial xs

def horner (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => a + x * horner x as

theorem eval_seed (xs : List ℕ) (x : ℕ) : (polynomial xs).eval x = horner x xs := by
  induction xs with
  | nil => simp [polynomial,horner]
  | cons a as ih => simp [polynomial,horner,ih]

theorem coeff_seed (xs : List ℕ) (i : ℕ) :
    (polynomial xs).coeff i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [polynomial]
  | cons a as ih =>
    cases i with
    | zero => simp [polynomial]
    | succ i => simp [polynomial,coeff_X_mul,ih]

def unscale (H : ℕ) (xs : List ℕ) (y : ℕ) : ℚ :=
  if y ≤ H then (xs[H-y]?.getD 0 : ℕ) / unitAt H y else 0

theorem encode_seed (H : ℕ) (xs : List ℕ) : Enc H (polynomial xs) (unscale H xs) := by
  constructor
  · intro y hy
    simp [unscale,Nat.not_le_of_lt hy]
  · intro y hy
    have h : unitAt H y ≠ 0 := by
      unfold unitAt
      exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero y) (pow_ne_zero _ (by norm_num))
    rw [coeff_seed,unscale,if_pos hy,mul_div_cancel₀ _ h]

def Input.price (i : Input) (v l : ℕ) := bucket (paths i.fs i.a) (v+i.e) i.e l

def rowPoly (v : ℕ) : List Input → ℕ[X]
  | [] => 0
  | i::is => polynomial i.seed * (∑ l ∈ range 29, C (i.price v l) * (X * C 256)^l) +
      rowPoly v is

def rowEval (x v : ℕ) : List Input → ℕ
  | [] => 0
  | i::is => horner x i.seed * (∑ l ∈ range 29, i.price v l * (x*256)^l) + rowEval x v is

def charge (H v y : ℕ) : List Input → ℚ
  | [] => 0
  | i::is => (∑ l ∈ range 29, (i.price v l : ℚ) * diff l (unscale H i.seed) y) +
      charge H v y is

theorem eval_row (v x : ℕ) (is : List Input) : (rowPoly v is).eval x = rowEval x v is := by
  induction is with
  | nil => simp [rowPoly,rowEval]
  | cons i is ih => simp only [rowPoly,rowEval,eval_add,eval_mul,eval_seed,eval_finsetSum,
      eval_C,eval_pow,eval_X,ih]

theorem encode_row (H v : ℕ) (is : List Input) :
    Enc H (rowPoly v is) (fun y => charge H v y is) := by
  induction is with
  | nil => constructor <;> intros <;> simp [rowPoly,charge]
  | cons i is ih =>
    have h := (encode_seed H i.seed).slots (range 29) (i.price v)
    constructor
    · intro y hy
      rw [charge,h.support y hy,ih.support y hy,zero_add]
    · intro y hy
      rw [rowPoly,coeff_add,Nat.cast_add,h.repr y hy,ih.repr y hy,charge,mul_add]

theorem row_bound {H B b q : ℕ} (is : List Input) (hb : b ≤ H)
    (cap : ∀ v, v ≤ b → rowEval 1 v is < B)
    (paid : readAt H B (fun v => rowEval B v is) b ≤ q) :
    (H.factorial : ℚ) * 256^H * (∑ v ∈ range (b+1), charge H v (b-v) is) ≤ q := by
  rw [← readAt_eq (F:=fun v => rowPoly v is) (f:=fun v y => charge H v y is) hb
    (fun v _ => encode_row H v is) (fun v hv => by rw [eval_row]; exact cap v (by simpa using hv))]
  simp only [eval_row]
  exact_mod_cast paid

#print axioms row_bound
end
end Uniform2754.CarrierDerivative
