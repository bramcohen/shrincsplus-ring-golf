import Uniform2754ChainWarmProofTraceShadowFlow
import Alias29Rescale

namespace WarmCore.Intake.Shadow
open Finset Token Alias29.Radix
set_option exponentiation.threshold 2048

private theorem acc_eq (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

/-- Coefficient of a single choice of powers in the three binomials.
The source occupancy is applied separately. -/
def ageWeight (q a b base c C h t j : ℕ) :=
  let u := q-(base+c)
  a^c * (C.choose h * 4^h * ((c-C).choose t * 2^t)) *
    u.choose j * a^(u-j) * b^j

def ageSum (q base : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∑ c ∈ range (q-base+1), ∑ C ∈ range (min c 1+1),
    ∑ h ∈ range (C+1), ∑ t ∈ range (c-C+1), ∑ j ∈ range (q-(base+c)+1),
      f c C h t j

def ageDigit (W : Occupancy) (q a b k i g F G m : ℕ) :=
  ageSum q (k+i+g) fun c C h t j =>
    if h+t+j = m then W k i g c F G C * ageWeight q a b (k+i+g) c C h t j else 0

private theorem binomial (a b R n : ℕ) :
    (a+b*R)^n = ∑ j ∈ range (n+1), n.choose j * a^(n-j) * b^j * R^j := by
  rw [add_comm, add_pow]
  apply sum_congr rfl
  intro j _
  rw [mul_pow]
  simp only [Nat.cast_id]
  ring

theorem expand_age (W : Occupancy) (q a b R k i g F G : ℕ) :
    foldAge W q a b R k i g F G =
      ageSum q (k+i+g) (fun c C h t j =>
        W k i g c F G C * ageWeight q a b (k+i+g) c C h t j * R^(h+t+j)) := by
  simp only [foldAge, acc_eq, ageSum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro C _
  rw [binomial 1 4, binomial 1 2, binomial a b]
  simp only [sum_mul, one_pow, mul_one]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  simp only [ageWeight, pow_add]
  ring

theorem pack_age (W : Occupancy) (q a b R k i g F G n : ℕ) (hn : q < n) :
    foldAge W q a b R k i g F G = encode R n (ageDigit W q a b k i g F G) := by
  rw [expand_age]
  simp only [encode, ageDigit, ageSum, sum_mul]
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro C hC
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro t ht
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hc hC hh ht hj
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, if_pos (show h+t+j < n by omega)]

theorem part_age (W : Occupancy) (q a b k i g F G m : ℕ)
    (fit : foldAge W q a b 1 k i g F G < large) :
    Bits.part 1024 (foldAge W q a b large k i g F G) m = ageDigit W q a b k i g F G m := by
  let n := q+m+1
  have hn : q < n := by unfold n; omega
  rw [pack_age W q a b 1 k i g F G n hn] at fit
  simp only [encode, one_pow, mul_one] at fit
  have small (j : ℕ) (hj : j < n) : ageDigit W q a b k i g F G j < large :=
    lt_of_le_of_lt (single_le_sum (f := ageDigit W q a b k i g F G)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) fit
  rw [pack_age W q a b large k i g F G n hn]
  have e := extract large (Nat.two_pow_pos 1024) n _ small m (by unfold n; omega)
  rw [field] at e
  simpa only [Bits.part, Nat.shiftRight_eq_div_pow, pow_mul, large] using e

#print axioms part_age
end WarmCore.Intake.Shadow
