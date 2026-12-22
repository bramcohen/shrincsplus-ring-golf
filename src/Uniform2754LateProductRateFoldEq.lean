import Uniform2754LateProductRateFold
import Mathlib.Tactic

/-! Exact identity for the signed sum before reducing the column length. -/
namespace Uniform2754.LateProduct.Fast.Fold
open Alias29 PairLite Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 16384

private theorem series_product (p n : ℕ) :
    series p n * p + 1 = p^(n+1) + series p n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series, pow_succ p (n+1)]
    exact by linear_combination p * ih

theorem geom_eq (p j : ℕ) : geom p j = series (B*p) j := by
  unfold geom
  split
  · rename_i h
    subst p
    cases j <;> simp [series]
  rename_i h
  have hb : 1 < B := by unfold B R; exact one_lt_pow₀ (one_lt_pow₀ (by decide) (by decide)) (by decide)
  have hp : 1 < B*p := hb.trans_le (Nat.le_mul_of_pos_right B (by omega))
  have hB : B = 2^15776 := by unfold B R; rw [← pow_mul]
  have hn : p^(j+1) <<< (15776*(j+1)) = (B*p)^(j+1) := by
    rw [Nat.shiftLeft_eq, pow_mul, ← hB, mul_comm, mul_pow]
  have hd : p <<< 15776 = B*p := by rw [Nat.shiftLeft_eq, ← hB, mul_comm]
  rw [hn, hd]
  have eq : (B*p)^(j+1)-1 = series (B*p) j * (B*p-1) := by
    rw [Nat.mul_sub, mul_one]
    have := series_product (B*p) j
    omega
  rw [eq, Nat.mul_div_cancel _ (by omega)]

private theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    FastRows.total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [FastRows.total]
  | succ n ih => rw [FastRows.total, ih, sum_range_succ]

theorem gather_eq (u b e l : ℕ) (v : Bool) (m d : Mask) :
    gather u b e l v m d = summed u b (fun a => if a then l else e) v R B (28-e) m d := by
  have skipLeft (n : ℕ) (x : ℤ) : (if n=0 then 0 else (n:ℤ)*x) = (n:ℤ)*x := by
    split <;> simp_all
  have skipRight (n a : ℕ) (x : ℤ) :
      (if n=0 then 0 else x * ((n*a:ℕ):ℤ)) = x * ((n*a:ℕ):ℤ) := by
    split <;> simp_all
  simp only [gather, summed, totalCost, inner, total_eq, skipLeft, skipRight]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
    arg 2; ext z
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext z
    rw [sum_comm]
    arg 2; ext w
    rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [calcTerm, power, geom_eq, pow_zero, if_true, Bool.false_eq_true, if_false]
  simp only [show ∀ n a : ℕ, (if n=0 then 1 else a^n) = a^n by
    intro n a; split <;> simp_all, Nat.cast_mul, Nat.cast_one]
  unfold offer2 offer3
  split_ifs <;> simp_all only [Nat.cast_zero, mul_zero, zero_mul, one_mul] <;> ring

end Uniform2754.LateProduct.Fast.Fold
