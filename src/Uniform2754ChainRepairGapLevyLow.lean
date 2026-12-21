import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-! Count the terms of a polynomial below a threshold from two residues. -/
namespace Uniform2754.Levy
open Finset

private theorem radix_one {b : ℕ} (hb : 2 < b) (e : ℕ) :
    b^e % (b-1) = 1 := by
  have h : b % (b-1) = 1 := by
    rw [Nat.mod_eq_sub_mod (show b-1 ≤ b by omega),show b-(b-1) = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_mod,h,one_pow,Nat.mod_eq_of_lt (by omega)]

theorem low_terms {α : Type*} (A : Finset α) (w : α → ℕ) (b d : ℕ)
    (hb : 2 < b) (hA : A.card < b-1) :
    ((∑ i ∈ A, b^(w i)) % b^d) % (b-1) = (A.filter fun i => w i < d).card := by
  have small : (∑ i ∈ A.filter (fun i => w i < d), b^(w i)) < b^d := by
    cases d with
    | zero => simp
    | succ d =>
      calc
        _ ≤ ∑ _i ∈ A.filter (fun i => w i < d+1), b^d :=
          sum_le_sum fun i hi => Nat.pow_le_pow_right (by omega)
            (Nat.lt_succ_iff.mp (mem_filter.mp hi).2)
        _ = (A.filter fun i => w i < d+1).card * b^d := by rw [sum_const,Nat.nsmul_eq_mul]
        _ < b*b^d := Nat.mul_lt_mul_of_pos_right
          (lt_of_le_of_lt (card_filter_le ..) (by omega)) (pow_pos (by omega) _)
        _ = _ := (pow_succ' b d).symm
  have cut : (∑ i ∈ A, b^(w i)) % b^d =
      ∑ i ∈ A.filter (fun i => w i < d), b^(w i) := by
    rw [← sum_filter_add_sum_filter_not A (fun i => w i < d), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun i hi =>
        pow_dvd_pow b (le_of_not_gt (mem_filter.mp hi).2))),add_zero,
      Nat.mod_mod,Nat.mod_eq_of_lt small]
  rw [cut,Finset.sum_nat_mod]
  simp only [radix_one hb,sum_const,Nat.nsmul_eq_mul,mul_one]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le ..) hA)

#print axioms low_terms
end Uniform2754.Levy
