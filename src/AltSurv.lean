import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

section
-- (merged from ShrincsGolfCandidate/Match/SurvAnalysis.lean)
/-! Real analysis of the survival bound (Slice H, step H3): the tangent line of `x ↦ x ^ Q` (Jensen for the concave per-tape
value `1 - (1 - h) ^ Q`), the power-to-exponential bound, the decreasing ratio `(1 - e^{-kQ}) / Q`, a rational lower bound of
`e^{-y}`, and their combination on one window `Q₁ ≤ Q`. -/
namespace AltSurv

open Real

/-- Tangent line of the convex `x ↦ x ^ (n+1)` at `y` (`x, y ≥ 0`). -/
theorem pow_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ n : ℕ, y ^ (n + 1) + (n + 1) * y ^ n * (x - y) ≤ x ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ ((n : ℝ) + 1) * (x - y) ^ 2 * y ^ n := by positivity
    have key : x * (y ^ (n + 1) + (n + 1) * y ^ n * (x - y)) - (y ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * y ^ (n + 1) * (x - y)) =
        ((n : ℝ) + 1) * (x - y) ^ 2 * y ^ n := by ring
    have e : x ^ (n + 1 + 1) = x * x ^ (n + 1) := by ring
    rw [e]; push_cast
    linarith [h1, h2, key]

/-- Jensen form with nonnegative terms only: `(1-b)^Q + Q(1-b)^(Q-1) b ≤ (1-h)^Q + Q(1-b)^(Q-1) h` on `[0,1]`. -/
theorem pow_tangent_one {h b : ℝ} (_h0 : 0 ≤ h) (h1 : h ≤ 1) (_b0 : 0 ≤ b) (b1 : b ≤ 1) (Q : ℕ) :
    (1 - b) ^ Q + Q * (1 - b) ^ (Q - 1) * b ≤ (1 - h) ^ Q + Q * (1 - b) ^ (Q - 1) * h := by
  cases Q with
  | zero => simp
  | succ n =>
    have := pow_tangent (x := 1 - h) (y := 1 - b) (by linarith) (by linarith) n
    simp only [Nat.add_sub_cancel]; push_cast
    nlinarith [this]

/-- `e^{-a(1+2a)} ≤ 1 - a` on `[0, 1/2]`. -/
theorem exp_le_one_sub {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : exp (-(a * (1 + 2 * a))) ≤ 1 - a := by
  have hpos : 0 < 1 - a := by linarith
  have hl := one_sub_inv_le_log_of_pos hpos
  have hk : -(a * (1 + 2 * a)) ≤ 1 - (1 - a)⁻¹ := by
    rw [show 1 - (1 - a)⁻¹ = -(a / (1 - a)) by field_simp; ring]
    rw [neg_le_neg_iff, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg a0 a0) (show 0 ≤ 1 - 2 * a by linarith)]
  calc exp (-(a * (1 + 2 * a))) ≤ exp (log (1 - a)) := exp_le_exp.mpr (hk.trans hl)
    _ = 1 - a := exp_log hpos

/-- Power to exponential (`pow_surv`): `e^{-Q a (1+2a)} ≤ (1-a)^Q` on `[0, 1/2]`. -/
theorem pow_surv {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) (Q : ℕ) : exp (-((Q * a) * (1 + 2 * a))) ≤ (1 - a) ^ Q := by
  rw [show -((Q * a) * (1 + 2 * a)) = Q * (-(a * (1 + 2 * a))) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_one_sub a0 a1) Q

/-- `(1 - e^{-kQ}) / Q` decreases: `Q₁ (1 - e^{-kQ}) ≤ Q (1 - e^{-kQ₁})` for `0 < Q₁ ≤ Q`. -/
theorem one_sub_exp_ratio {k Q₁ Q : ℝ} (hQ1 : 0 < Q₁) (hQ : Q₁ ≤ Q) :
    Q₁ * (1 - exp (-(k * Q))) ≤ Q * (1 - exp (-(k * Q₁))) := by
  have hQp : 0 < Q := hQ1.trans_le hQ
  set t := Q₁ / Q with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one hQp]; exact hQ
  have hc := convexOn_exp.2 (Set.mem_univ (-(k * Q))) (Set.mem_univ 0) t0 (show 0 ≤ 1 - t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  have e : t * -(k * Q) = -(k * Q₁) := by rw [ht]; field_simp
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hQp.le
  have e2 : Q * (t * exp (-(k * Q)) + (1 - t)) = Q₁ * exp (-(k * Q)) + Q - Q₁ := by
    have : Q * t = Q₁ := by rw [ht]; field_simp
    linear_combination (exp (-(k * Q)) - 1) * this
  linarith [this, e2]

/-- Rational lower bound of `e^{-y}` on `[0,1]` from the Taylor bound of `e^y`. -/
theorem exp_neg_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((∑ m ∈ Finset.range n, y ^ m / m.factorial) + y ^ n * (n + 1) / (n.factorial * n))⁻¹ ≤ exp (-y) := by
  rw [exp_neg]
  exact inv_anti₀ (exp_pos y) (exp_bound' h0 h1 hn)

/-- **One window.** For `0 ≤ b ≤ 1/2`, `0 < Q₁ ≤ Q` and `Lw ≤ e^{-Q₁ b (1+2b)}`: `1 - (1-b)^Q ≤ Q (1 - Lw) / Q₁`. -/
theorem surv_window {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1 / 2) {Q₁ Q : ℕ} (hQ1 : 0 < Q₁) (hQ : Q₁ ≤ Q) {Lw : ℝ}
    (hL : Lw ≤ exp (-((Q₁ * b) * (1 + 2 * b)))) :
    1 - (1 - b) ^ Q ≤ Q * ((1 - Lw) / Q₁) := by
  have hq1 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ1
  have hq : (Q₁ : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp := pow_surv b0 b1 Q
  have hr := one_sub_exp_ratio (k := b * (1 + 2 * b)) hq1 hq
  rw [show -((Q * b) * (1 + 2 * b)) = -(b * (1 + 2 * b) * Q) by ring] at hp
  rw [show -((Q₁ * b) * (1 + 2 * b)) = -(b * (1 + 2 * b) * Q₁) by ring] at hL
  rw [mul_div_assoc', le_div_iff₀ hq1]
  have hQ0 : (0 : ℝ) ≤ Q := hq1.le.trans hq
  nlinarith [mul_le_mul_of_nonneg_left hL hQ0, mul_le_mul_of_nonneg_left hp hq1.le]

end AltSurv
end
