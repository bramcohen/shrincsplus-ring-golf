import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! Accumulated rounding error over `k` route steps (UNTESTED).
If every step multiplies the running upper bound by at most `r >= 0` and adds a rounding loss of
at most `delta`, then after `k` steps `u k <= r^k * c + delta * sum_{i<k} r^i`.
With `r = 1` this is `c + k * delta`. Imports nothing from the shadow chain, so it can be used
by any recurrence of this form.
Consumer: the rounding bound over the seven stages of the upper-rounded class recurrence in w7's
ShadowClasses / ShadowUpper, with `delta` from `upQ_mul_error` (ShadowRoundProd). -/

namespace WarmCore.Intake.Shadow

theorem geom_succ (r : ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), r ^ i = r * ∑ i ∈ Finset.range k, r ^ i + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]

theorem iter_bound (u : ℕ → ℚ) {r δ c : ℚ} (hr : 0 ≤ r) (h0 : u 0 ≤ c)
    (hs : ∀ i, u (i + 1) ≤ r * u i + δ) (k : ℕ) :
    u k ≤ r ^ k * c + δ * ∑ i ∈ Finset.range k, r ^ i := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hr
    have h2 := hs k
    have h3 : r * (r ^ k * c + δ * ∑ i ∈ Finset.range k, r ^ i) + δ
        = r ^ (k + 1) * c + δ * ∑ i ∈ Finset.range (k + 1), r ^ i := by
      rw [geom_succ]; ring
    linarith

theorem iter_bound_one (u : ℕ → ℚ) {δ c : ℚ} (h0 : u 0 ≤ c)
    (hs : ∀ i, u (i + 1) ≤ u i + δ) (k : ℕ) : u k ≤ c + k * δ := by
  have := iter_bound u (r := 1) (δ := δ) (c := c) zero_le_one h0
    (fun i => by simpa using hs i) k
  simpa [mul_comm] using this

#print axioms geom_succ
#print axioms iter_bound
#print axioms iter_bound_one

end WarmCore.Intake.Shadow
