import Uniform2754ChainRepairGapLevyWords
import Mathlib.Data.Nat.Factorial.BigOperators

namespace Uniform2754.Levy
open Finset Polynomial
set_option maxHeartbeats 2000000

def radix : ℕ := 2^384

def trim (d x : ℕ) := x &&& (2^(384*d)-1)
theorem trim_eq (d x : ℕ) : trim d x = x % radix^d := by
  rw [trim,Nat.and_two_pow_sub_one_eq_mod,radix,pow_mul]

def binom (n k : ℕ) := n.descFactorial k / k.factorial

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  rw [binom, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def addClass (d z e : ℕ) (a : ℕ → ℕ) (k : ℕ) :=
  trim d (∑ i ∈ range (k+1),
    if i*e < d then (a (k-i) * binom z i) <<< (384*(i*e)) else 0)

theorem addClass_eq {α : Type*} [DecidableEq α] {A T : Finset α}
    (w : α → ℕ) (d k e : ℕ) (a : ℕ → ℕ)
    (dis : Disjoint A T) (he : ∀ i ∈ T, w i = e)
    (ha : ∀ i ≤ k, a i = (words A w radix).coeff i % radix^d) :
    addClass d T.card e a k = (words (A ∪ T) w radix).coeff k % radix^d := by
  rw [addClass,trim_eq,split_coeff w radix k e dis he,
      Finset.sum_nat_mod,Finset.sum_nat_mod (range (k+1)) (radix^d)
        (fun i => T.card.choose i * radix^(i*e) * (words A w radix).coeff (k-i))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i*e < d
  · rw [if_pos h,Nat.shiftLeft_eq,pow_mul,binom_eq,ha _ (Nat.sub_le _ _)]
    change (_ * _ * radix^(i*e)) % radix^d = _
    rw [mul_assoc,mul_comm (_ % _),Nat.mul_mod_mod]
  · rw [if_neg h,Nat.zero_mod,Nat.mod_eq_zero_of_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt h)) _) _

#print axioms addClass_eq
end Uniform2754.Levy
