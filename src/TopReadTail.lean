import Uniform2752TopScan
import Alias29PortPairStop

/-! HT3 root, one requested match. Count rounds of two alternating
reads, charging a full final round even when the left entry suffices.
There is no need for tables of pair counts at smaller moduli. -/

namespace Uniform2752.Top.RootRead
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false

def size := 7183
def modulus := 524288
def scale := 2^64

private instance : NeZero modulus := ⟨by decide⟩

theorem root_row : (spec 0).modulus = modulus ∧ (spec 0).child = size ∧ (spec 0).target = 1 :=
  ⟨rfl, rfl, rfl⟩

abbrev Lists := (Fin size → Fin modulus) × (Fin size → Fin modulus)
def used (p : Lists) := Pair.used (2*size) 1 p
def rounds (p : Lists) := (used p + 1)/2

theorem bounded (p : Lists) : used p ≤ 2*size := by
  unfold used Pair.used
  exact (card_filter_le _ _).trans_eq (card_range (2*size))

theorem positive : 0 < (scale : ℝ) := by norm_num [scale]

/-- Round up by less than or equal to one unit after multiplication. -/
def up (x y : ℕ) := x*y/scale + 1

theorem up_le (x y : ℕ) : (x:ℝ)/scale * ((y:ℝ)/scale) ≤ (up x y:ℝ)/scale := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    rw [← Nat.cast_mul]
    exact Num.le_div_succ _ _ (by decide)) positive.le

/-- Binary powering, with the exponent in the low k bits. -/
def power : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => scale
  | k+1, x, n =>
    let r := power k (up x x) (n/2)
    if n%2 = 0 then r else up x r

theorem power_le (k x n : ℕ) (h : n < 2^k) : ((x:ℝ)/scale)^n ≤ (power k x n:ℝ)/scale := by
  induction k generalizing n x with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, power, positive.ne']
  | succ k ih =>
    have half : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h)
    have r : ((x:ℝ)/scale)^(2*(n/2)) ≤ (power k (up x x) (n/2):ℝ)/scale := by
      rw [pow_mul, pow_two]
      exact (pow_le_pow_left₀ (by positivity) (up_le x x) _).trans (ih _ _ half)
    rw [power]
    split
    · conv_lhs => rw [show n = 2*(n/2) by omega]
      exact r
    · conv_lhs => rw [show n = 1 + 2*(n/2) by omega, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_left r (by positivity)).trans (up_le _ _)

/-- After n entries per list, the one-match bound uses
t = d/(d+n) ≥ (1−1/d)^n. Its base t + (1−t)n/d is
(d²+n²)/(d(d+n)), where d is the modulus. -/
def tail (n : ℕ) :=
  power 13 ((modulus^2 + n^2)*scale/(modulus*(modulus+n)) + 1) n

private theorem avoid (n : ℕ) :
    (1 - 1 / (modulus:ℝ))^n ≤ modulus / ((modulus:ℝ) + n) := by
  have h : (1 + 1 / (modulus:ℝ)) * (1 - 1 / (modulus:ℝ)) ≤ 1 := by norm_num [modulus]
  have lower : 1 + (n:ℝ) * (1 / modulus) ≤ (1 + 1 / (modulus:ℝ))^n :=
    one_add_mul_le_pow (by norm_num [modulus]) n
  have a := mul_le_mul_of_nonneg_right lower
    (pow_nonneg (show (0:ℝ) ≤ 1 - 1 / modulus by norm_num [modulus]) n)
  rw [← mul_pow] at a
  have b := a.trans (pow_le_one₀ (by norm_num [modulus]) h)
  have pos : 0 < (modulus:ℝ) := by norm_num [modulus]
  rw [le_div_iff₀ (by positivity)]
  have same : (1:ℝ) + n * (1/modulus) = ((modulus:ℝ)+n)/modulus := by field_simp
  rw [same, div_mul_eq_mul_div, div_le_iff₀ pos, one_mul, mul_comm] at b
  exact b

theorem tail_le (n : ℕ) (hn : n < size) :
    pT (Fin modulus) n n 1 ≤ (tail n:ℝ)/scale := by
  have pos : 0 < (modulus:ℝ) := by norm_num [modulus]
  have small : n ≤ modulus := hn.le.trans (by decide)
  have positiveMod : 0 < modulus := by decide
  have h := pT_one_le (R := Fin modulus) n n (by simpa using small) (modulus / ((modulus:ℝ)+n))
    (by rw [div_le_one (by positivity)]; simp) (by simpa using avoid n)
  rw [Fintype.card_fin] at h
  refine h.trans (le_trans ?_ (power_le 13 _ n (hn.trans (by decide))))
  apply pow_le_pow_left₀ _ _ n
  · exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr
      (by rw [div_le_one (by positivity)]; simp)) (by positivity))
  · rw [le_div_iff₀ positive]
    refine le_trans ?_ (Num.le_div_succ _ _ (Nat.mul_pos (by decide) (by omega)))
    push_cast
    apply le_of_eq
    field_simp
    ring

private theorem pairs (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- A table of increasing prices can include both child demands.
The differences are charged at the chance of still needing a round. -/
theorem by_round (G : ℕ → ℝ) (h : Monotone G) :
    (𝔼 p : Lists, G (rounds p)) ≤
      G 0 + ∑ n ∈ range size, (G (n+1) - G n) * ((tail n:ℝ)/scale) := by
  have e := Pair.ex_used (R := Fin modulus) (2*size) 1 (fun s => G ((s+1)/2))
  rw [pairs] at e
  refine e.trans_le (add_le_add le_rfl (sum_le_sum fun n hn => ?_))
  rw [show (2*n+1)/2 = n by omega, show (2*n+1+1)/2 = n+1 by omega,
    show (2*n+1+1+1)/2 = n+1 by omega, show 2*n/2 = n by omega, sub_self, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (tail_le n (mem_range.mp hn)) (sub_nonneg.mpr (h n.le_succ))

#print axioms root_row
#print axioms tail_le
#print axioms by_round
end Uniform2752.Top.RootRead
