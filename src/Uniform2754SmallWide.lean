import Uniform2754SmallBlock
namespace Uniform2754.Small.Packed
open Polynomial Finset Alias29.Radix
set_option maxHeartbeats 1200000

def wide (a b k m i : ℕ) := limb (2^192) ((15+2^192)^k * (a+b*2^192)^m) i

theorem polynomial_limb (p : ℕ[X]) (R : ℕ) (fit : p.eval 1 < R) (i : ℕ) :
    limb R (p.eval R) i = p.coeff i := by
  let n := p.natDegree+i+1
  have h : p.natDegree < n := by unfold n; omega
  have cap : ∀ j < n, p.coeff j < R := by
    rw [eval_eq_sum_range' h] at fit
    simp only [one_pow,mul_one] at fit
    intro j hj
    exact lt_of_le_of_lt (single_le_sum (f:=p.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) fit
  rw [limb,←field,eval_eq_sum_range' h]
  exact extract R (by omega) n p.coeff cap i (by unfold n; omega)

theorem wide_eq {a b k m : ℕ} (h : a+b ≤ 96) (n : k+m ≤ 28) (i : ℕ) :
    wide a b k m i = ((C 15+X)^k * (C a+C b*X)^m : ℕ[X]).coeff i := by
  let p : ℕ[X] := (C 15+X)^k * (C a+C b*X)^m
  have fit : p.eval 1 < 2^192 := by
    simp only [p,eval_mul,eval_pow,eval_add,eval_C,eval_X,mul_one]
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 15+1 ≤ 96) k)
      (Nat.pow_le_pow_left h m))
    rw [←pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) n) (by decide)
  simpa only [p,wide,eval_mul,eval_pow,eval_add,eval_C,eval_X] using polynomial_limb p _ fit i

#print axioms wide_eq
end Uniform2754.Small.Packed
