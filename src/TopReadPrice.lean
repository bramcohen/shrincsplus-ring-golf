import TopReadTail

/-! Sum the price of all 7,183 possible rounds at the HT3 root.
The recurrence evaluates the weighted tail sum from the last round
back to the first. Every multiplication rounds up at scale 2^64. -/

namespace Uniform2752.Top.RootRead
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false

def total (u : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | s, n+1 => tail s + up u (total u (s+1) n)

def price (u : ℕ) := scale + up (u-scale) (total u 0 size)

variable {r : ℝ} {u : ℕ}

private theorem total_le (hr : 1 ≤ r) (hu : r ≤ u / (scale:ℝ)) (s n : ℕ) :
    (∑ i ∈ range n, r^i * ((tail (s+i):ℝ)/scale)) ≤ (total u s n:ℝ)/scale := by
  induction n generalizing s with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.cast_add, add_div, sum_range_succ', pow_zero, one_mul,
      Nat.add_zero, add_comm _ ((tail s:ℝ)/scale)]
    refine add_le_add le_rfl (le_trans ?_ (up_le u (total u (s+1) n)))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih (s+1)) (zero_le_one.trans hr)).trans
      (mul_le_mul_of_nonneg_right hu (div_nonneg (Nat.cast_nonneg _) positive.le)))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by
      rw [pow_succ', mul_assoc, show s+(i+1) = s+1+i by omega])

/-- A rate per round covers the two reads. The same sum applies if
the caller also charges a constant premium for each requested entry. -/
theorem moment (hr : 1 ≤ r) (hu : r ≤ u / (scale:ℝ)) :
    (𝔼 p : Lists, r ^ rounds p) ≤ (price u:ℝ)/scale := by
  refine (by_round (fun n => r^n) (fun _ _ h => pow_le_pow_right₀ hr h)).trans ?_
  have step (n : ℕ) : (r^(n+1)-r^n) * ((tail n:ℝ)/scale) =
      (r-1) * (r^n * ((tail n:ℝ)/scale)) := by rw [pow_succ]; ring
  have hs := positive
  have ge : scale ≤ u := by
    exact_mod_cast (one_le_div hs).mp (hr.trans hu)
  have diff : r-1 ≤ ((u-scale:ℕ):ℝ)/scale := by
    rw [Nat.cast_sub ge, sub_div, div_self hs.ne']
    linarith only [hu]
  simp_rw [step]
  rw [pow_zero, ← mul_sum, price, Nat.cast_add, add_div, div_self hs.ne']
  refine add_le_add le_rfl (le_trans ?_ (up_le (u-scale) (total u 0 size)))
  have tot := total_le hr hu 0 size
  simp only [zero_add] at tot
  exact (mul_le_mul_of_nonneg_left tot (sub_nonneg.mpr hr)).trans
    (mul_le_mul_of_nonneg_right diff (div_nonneg (Nat.cast_nonneg _) positive.le))

/-- Round factors for one and two calls per entry at the keygen rate. -/
def once := 18447779266371635117
def twice := 18448814517126563802

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prices :
    price once = 19127870410011154154 ∧
    price twice = 19841290277693701276 := by decide +kernel

#print axioms moment
#print axioms prices
end Uniform2752.Top.RootRead
