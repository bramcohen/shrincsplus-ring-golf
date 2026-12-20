import Uniform2754CarrierTerminalInvoice

/-! Normalize a terminal transition by the factorial of the output
load. The rank bound already accounts for the newly opened factorial. -/
namespace Uniform2754.CarrierTerminal
open Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

abbrev Fare := ℕ → ℕ → ℕ → ℚ
abbrev Coeff := ℕ → ℕ → ℕ → ℕ
abbrev Weights (α : Type*) := ℕ → ℕ → ℕ → α → ℚ
abbrev Ranks (α : Type*) := ℕ → ℕ → ℕ → α → ℕ

variable {α : Type*} [Fintype α]

def Upper (H D : ℕ) (X : Fare) (B : Coeff) :=
  ∀ i l, i+l ≤ H → ∀ m ≤ 4, X i l m * D ≤ (B i l m : ℚ) * l.factorial

def RankBound (H : ℕ) (W : Weights α) (R : Ranks α) :=
  ∀ k j, k+j ≤ H → ∀ i ≤ k+j, ∀ a,
    0 ≤ W k j i a ∧ W k j i a * 2^512 ≤ (R k j i a : ℚ) * j.factorial

def transition (size : α → ℕ) (W : Weights α) (X : Fare) (k h : ℕ) :=
  ∑ j ∈ range (h+1), (h.choose j : ℚ) *
    ∑ i ∈ range (k+j+1), ∑ a : α, W k j i a * X i (h-j) (size a)

def step (size : α → ℕ) (R : Ranks α) (B : Coeff) (k h : ℕ) :=
  ∑ j ∈ range (h+1), ∑ i ∈ range (k+j+1), ∑ a : α,
    R k j i a * B i (h-j) (size a)

theorem step_le {H D : ℕ} {X : Fare} {B : Coeff} {size : α → ℕ}
    {W : Weights α} {R : Ranks α} (sz : ∀ a, size a ≤ 4)
    (rk : RankBound H W R) (up : Upper H D X B) (k h : ℕ) (fit : k+h ≤ H) :
    transition size W X k h * (↑(2^512*D : ℕ) : ℚ) ≤
      (step size R B k h : ℚ) * h.factorial := by
  simp only [transition,step,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => sum_le_sum fun a _ => ?_
  simp only [mem_range] at hj hi
  obtain ⟨nn,price⟩ := rk k j (by omega) i (by omega) a
  have lhs := up i (h-j) (by omega) (size a) (sz a)
  have pay := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left lhs (mul_nonneg nn (by positivity : (0:ℚ) ≤ 2^512)))
    (Nat.cast_nonneg (α:=ℚ) (h.choose j))
  have cost := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right price
      (show (0:ℚ) ≤ B i (h-j) (size a) * ((h-j).factorial : ℚ) by positivity))
    (Nat.cast_nonneg (α:=ℚ) (h.choose j))
  refine le_trans (le_of_eq ?_) ((pay.trans cost).trans_eq ?_)
  · ring
  · rw [← choose_eq h j (by omega)]
    ring

#print axioms step_le
end
end Uniform2754.CarrierTerminal
