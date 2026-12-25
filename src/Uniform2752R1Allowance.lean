import Uniform2752RetryH
set_option autoImplicit false

/-! Allowance form `allowance n r = R^n + tilt^r` versus the H recurrence of `Uniform2752.RetryH`.

`H s r (n+1) (k+1) = s * H s r n (k+1) + r * H s r n k`, `H 0 k = H n 0 = 1`.

Conditions (named `RecHyp`): `0 ≤ s`, `0 ≤ r`, `s + r ≤ R`, `r ≤ (1 - s) * tilt`.
* `allowance_supersolution`: under `RecHyp`, `s * A n (k+1) + r * A n k ≤ A (n+1) (k+1)`.
* `H_le_allowance`: under `RecHyp`, `H s r n k ≤ R^n + tilt^k` for all `n k`.
* `recHyp_of_script`: the allowance-form step hypotheses (`good`, `miss` as in `step_arith`, with
  `s = 1 - good - miss`, `r = miss`) imply `RecHyp`.
* `recHyp_of_main`: main's tail hypotheses (`s ≤ 1 - 1/120000`, `r ≤ 1/10^10`) plus `s + r ≤ R`
  imply `RecHyp` for `tilt = 1/8192`.
* `tail_allowance`: `H s r (2^25) 26 ≤ R^(2^25) + (1/8192)^26` from the main hypotheses.
Parameters: `R`, `tilt`, `s`, `r`, `good`, `miss` are structure/theorem arguments; the numerals
`1/120000`, `1/10^10`, `1/8192`, `2^25`, `26` are the ones in `Uniform2752.RetryH.tail` and `tilt`
of `Alias29ExternalWideLoss`, written out (no import of those modules). -/
namespace Uniform2752.R1Allowance
open Uniform2752.RetryH

/-- The allowance form. -/
def allowance (R tilt : ℚ) (n k : ℕ) : ℚ := R ^ n + tilt ^ k

/-- Hypotheses making the allowance a supersolution of the recurrence. -/
structure RecHyp (R tilt s r : ℚ) : Prop where
  s0 : 0 ≤ s
  r0 : 0 ≤ r
  R0 : 0 ≤ R
  t0 : 0 ≤ tilt
  sr : s + r ≤ R
  rt : r ≤ (1 - s) * tilt

theorem allowance_supersolution {R tilt s r : ℚ} (h : RecHyp R tilt s r) (n k : ℕ) :
    s * allowance R tilt n (k + 1) + r * allowance R tilt n k ≤ allowance R tilt (n + 1) (k + 1) := by
  unfold allowance
  have a := mul_le_mul_of_nonneg_right h.sr (pow_nonneg h.R0 n)
  have b := mul_le_mul_of_nonneg_right h.rt (pow_nonneg h.t0 k)
  rw [pow_succ R n, pow_succ tilt k]
  nlinarith [a, b]

theorem H_le_allowance {R tilt s r : ℚ} (h : RecHyp R tilt s r) :
    ∀ n k : ℕ, H s r n k ≤ allowance R tilt n k := by
  intro n
  induction n with
  | zero =>
    intro k
    unfold allowance
    have := pow_nonneg h.t0 k
    rw [H_zero_left, pow_zero]
    linarith
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      unfold allowance
      have := pow_nonneg h.R0 (n + 1)
      rw [H_zero_right, pow_zero]
      linarith
    | succ k =>
      rw [H_succ]
      have a := mul_le_mul_of_nonneg_left (ih (k + 1)) h.s0
      have b := mul_le_mul_of_nonneg_left (ih k) h.r0
      have c := allowance_supersolution h n k
      linarith

/-- Allowance-form step hypotheses (those of `step_arith`) give `RecHyp` for `s = 1 - good - miss`,
`r = miss`; the extra assumption `good + miss ≤ 1` is `0 ≤ s`. -/
theorem recHyp_of_script {R tilt good miss : ℚ} (hR : 0 ≤ R) (ht : 0 ≤ tilt)
    (h1 : 1 - good ≤ R) (h2 : miss ≤ good * tilt) (h3 : 0 ≤ miss) (hs : good + miss ≤ 1) :
    RecHyp R tilt (1 - good - miss) miss where
  s0 := by linarith
  r0 := h3
  R0 := hR
  t0 := ht
  sr := by linarith
  rt := by nlinarith [mul_nonneg h3 ht]

/-- Main's tail hypotheses plus `s + r ≤ R` give `RecHyp` at `tilt = 1/8192`. -/
theorem recHyp_of_main {R s r : ℚ} (hR : 0 ≤ R) (hs0 : 0 ≤ s) (hs : s ≤ 1 - 1 / 120000)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10 ^ 10) (hsr : s + r ≤ R) :
    RecHyp R (1 / 8192) s r where
  s0 := hs0
  r0 := hr0
  R0 := hR
  t0 := by norm_num
  sr := hsr
  rt := by
    have g : (1 / 120000 : ℚ) ≤ 1 - s := by linarith
    calc r ≤ 1 / 10 ^ 10 := hr
      _ ≤ 1 / 120000 * (1 / 8192) := by norm_num
      _ ≤ (1 - s) * (1 / 8192) := mul_le_mul_of_nonneg_right g (by norm_num)

/-- The 2,752 end quantity in allowance form. -/
theorem tail_allowance {R s r : ℚ} (hR : 0 ≤ R) (hs0 : 0 ≤ s) (hs : s ≤ 1 - 1 / 120000)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10 ^ 10) (hsr : s + r ≤ R) :
    H s r (2 ^ 25) 26 ≤ R ^ (2 ^ 25) + (1 / 8192 : ℚ) ^ 26 :=
  H_le_allowance (recHyp_of_main hR hs0 hs hr0 hr hsr) (2 ^ 25) 26

#print axioms allowance_supersolution
#print axioms H_le_allowance
#print axioms recHyp_of_script
#print axioms recHyp_of_main
#print axioms tail_allowance
end Uniform2752.R1Allowance
