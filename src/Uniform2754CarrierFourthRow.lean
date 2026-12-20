import Uniform2754CarrierFourthMenu

/-! Expose the decoded day-20 row as rational coefficients. The scale
from the future variable cancels after the one-variable binomial sum. -/
namespace Uniform2754.CarrierDerivative.FourthMenu
open Finset
noncomputable section

def guards (L B V : ℕ) (rs : List FourthMenu) :=
  every (fun v => every (fun x => decide (run L 1 v x rs < B)) (V-v+1)) (V+1)

def row (L V y : ℕ) (rs : List FourthMenu) :=
  ∑ v ∈ range (V+1), ∑ x ∈ range (V-v+1), ∑ j ∈ range (v+1),
    if y = x+j then cost L v x rs * v.choose j else 0

theorem row_eq {L B V : ℕ} {rs : List FourthMenu} (g : guards L B V rs = true) (y : ℕ) :
    (spread V y (digit L B rs) : ℚ) = 512^L * row L V y rs := by
  simp only [spread,row,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun v hv => sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  have guard : run L 1 v x rs < B :=
    of_decide_eq_true (every_true _ (every_true _ g v (mem_range.mp hv)) x (mem_range.mp hx))
  split
  · rw [Nat.cast_mul,read L B v x rs guard,mul_assoc]
  · simp

def check (L B V : ℕ) (rs : List FourthMenu) (q : ℕ → ℕ) :=
  every (fun y => decide (fastScatter V B (digit L B rs) / B^y % B ≤
    512^L * 2^672 * q y)) (V+1)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem bound {L B V : ℕ} {rs : List FourthMenu} {q : ℕ → ℕ}
    (g : guards L B V rs = true) (small : fastScatter V 1 (digit L B rs) < B)
    (ok : check L B V rs q = true) (y : ℕ) (hy : y ≤ V) :
    row L V y rs / 2^816 ≤ (q y : ℚ) / 2^144 := by
  have pay := of_decide_eq_true (every_true _ ok y (Nat.lt_succ_of_le hy))
  rw [fastScatter_eq] at small pay
  rw [scatter_read _ small] at pay
  have h : (spread V y (digit L B rs) : ℚ) ≤ (512:ℚ)^L * 2^672 * q y := by
    exact_mod_cast pay
  rw [row_eq g,mul_assoc] at h
  have le := le_of_mul_le_mul_left h (by positivity : (0:ℚ) < 512^L)
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (816:ℕ) = 672+144 by decide,pow_add]
  exact (mul_le_mul_of_nonneg_right le (by positivity : (0:ℚ) ≤ 2^144)).trans_eq (by ring)

#print axioms bound
end
end Uniform2754.CarrierDerivative.FourthMenu
