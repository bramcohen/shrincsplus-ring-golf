import PaidRetryMoment
import HonestRetryBound

/-! Section 3.3. Reuse the absolute skip and retry probabilities for
signing costs. The charge can depend on the decision and the draw.
Bound its exponential price separately on each of the three outcomes. -/

namespace Alias29.SignRetry.PaidLoop
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {S A : Type} [Fintype A]

/-- A conditional mean bound without dividing by the probability of an
outcome. An absent outcome imposes no condition. -/
def Quote (d : A → Decision S) (blocks : A → Nat) (event : Decision S → ℚ) (price : ℝ) : Prop :=
  (𝔼 a, (event (d a) : ℝ) * blockRate BUDGET_SIGN ^ blocks a) ≤
    (𝔼 a, (event (d a) : ℝ)) * price

theorem Quote.of_cap {d : A → Decision S} {fee : A → Nat} {event : Decision S → ℚ} {b : Nat}
    (nonneg : ∀ x, 0 ≤ event x) (cap : ∀ a, event (d a) ≠ 0 → fee a ≤ b) :
    Quote d fee event (blockRate BUDGET_SIGN ^ b) := by
  rw [Quote, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro a _
  by_cases h : event (d a) = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (blockRate_one _) (cap a h))
    (Rat.cast_nonneg.mpr (nonneg _))

/-- Price a skip at one block. The price caps for issue and retry
include the scan itself, and an issue also pays for its tail. -/
structure Prices (p : PaidLoop S A) (n k : Nat) (s : S) (issue retry : ℝ) : Prop where
  skip : Quote (p.visit n k s) (p.charge n k s) skipped (blockRate BUDGET_SIGN)
  done : Quote (p.visit n k s) (p.charge n k s) issued issue
  again : Quote (p.visit n k s) (p.charge n k s) retried retry

/-- A sufficient test with continuation price `v` on skipping and
`afterRetry` on retrying. Both ordering conditions let the two rates
take their upper bounds. Defaults keep the original constant test. -/
structure Fits (issue retry v : ℝ) (floor : ℝ := 1/120000)
    (cap : ℝ := 1/10^10) (afterRetry : ℝ := v) : Prop where
  stop : 1 ≤ v
  skip : issue ≤ blockRate BUDGET_SIGN * v
  again : issue ≤ retry * afterRetry
  step : (1 - floor) * blockRate BUDGET_SIGN * v +
    (floor - cap) * issue + cap * retry * afterRetry ≤ v

variable {p : PaidLoop S A} {n k : Nat} {s : S} {i r v : ℝ} [Nonempty A]

/-- Apply prices and the two indicator bounds to the same draw. In
particular A may include the next answer and all refreshed coordinates. -/
theorem Prices.step_slots {floor cap : ℝ} (cost : p.Prices n k s i r)
    (V : Nat → ℝ) (hw : 0 ≤ V k)
    (skip : (𝔼 a, (skipped (p.visit n k s a) : ℝ)) ≤ 1 - floor)
    (retry : (𝔼 a, (retried (p.visit n k s a) : ℝ)) ≤ cap)
    (fit : Fits i r (V (k+1)) floor cap (V k)) :
    p.stepPrice (fun _ j _ => V j) n k s ≤ V (k+1) := by
  let d := p.visit n k s
  let mass (event : Decision S → ℚ) := 𝔼 a, (event (d a) : ℝ)
  change mass skipped ≤ 1 - floor at skip
  change mass retried ≤ cap at retry
  have hv := zero_le_one.trans fit.stop
  refine le_trans (b := mass skipped * blockRate BUDGET_SIGN * V (k+1) +
      mass issued * i + mass retried * r * V k) ?_ ?_
  · refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_right cost.skip hv)
      cost.done) (mul_le_mul_of_nonneg_right cost.again hw))
    simp only [stepPrice, Finset.expect_mul, ← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro a _
    cases p.visit n k s a <;> simp [continuation, skipped, issued, retried]
  · refine le_trans ?_ fit.step
    have total : mass issued = 1 - mass skipped - mass retried := by
      rw [← Fintype.expect_const (ι := A) (1 : ℝ)]
      unfold mass
      rw [← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
      apply Finset.expect_congr rfl
      intro a _
      cases d a <;> simp [issued,skipped,retried]
    rw [total]
    linarith only [mul_le_mul_of_nonneg_right skip (sub_nonneg.mpr fit.skip),
      mul_le_mul_of_nonneg_right retry (sub_nonneg.mpr fit.again)]

/-- Constant continuation with explicit rate bounds. -/
theorem Prices.step_at {floor cap : ℝ} (cost : p.Prices n k s i r)
    (skip : (𝔼 a, (skipped (p.visit n k s a) : ℝ)) ≤ 1 - floor)
    (retry : (𝔼 a, (retried (p.visit n k s a) : ℝ)) ≤ cap)
    (fit : Fits i r v floor cap) : p.stepPrice (fun _ _ _ => v) n k s ≤ v :=
  cost.step_slots (fun _ => v) (zero_le_one.trans fit.stop) skip retry fit

/-- Apply the scalar test to the actual one-draw distribution. This
step only needs rates and prices at the given state and counters. -/
theorem Prices.step (cost : p.Prices n k s i r) (rates : Rates p.visit n k s .absolute)
    (fit : Fits i r v) : p.stepPrice (fun _ _ _ => v) n k s ≤ v := by
  let d := p.visit n k s
  let mass (event : Decision S → ℚ) := 𝔼 a, (event (d a) : ℝ)
  have cast (event : Decision S → ℚ) : mass event = ((𝔼 a, event (d a) : ℚ) : ℝ) := by
    simp [mass, Finset.expect_eq_sum_div_card]
  have eq₁ : mass skipped = 1 - mass charged := by
    unfold mass
    have eq (a : A) : (skipped (d a) : ℝ) = 1 - (charged (d a) : ℝ) := by
      cases d a <;> simp [skipped, charged]
    simp only [eq, Finset.expect_sub_distrib, Fintype.expect_const]
  have eq₂ : mass retried = mass charged - mass issued := by
    unfold mass
    have eq (a : A) : (retried (d a) : ℝ) = (charged (d a) : ℝ) - (issued (d a) : ℝ) := by
      cases d a <;> simp [retried, charged, issued]
    simp only [eq, Finset.expect_sub_distrib]
  have skip : mass skipped ≤ 1 - 1/120000 := by
    rw [eq₁, cast]
    simpa [Short2755.Primary.RootGame.RetryBudget.R, d] using
      (Rat.cast_le (K := ℝ)).mpr rates.1
  have retry : mass retried ≤ 1/10^10 := by
    rw [eq₂, cast, cast]
    simpa [d] using (Rat.cast_le (K := ℝ)).mpr rates.2
  exact cost.step_at skip retry fit

/-- The absolute failure invariant also suffices for the paid loop
when the three prices satisfy the test. At zero fuel or zero slots
the loop has no further charge. Reserve any exit blocks in setup. -/
theorem Fits.bound {fuel slots : Nat} {safe : S → Prop} (fit : Fits i r v)
    (valid : Valid p.visit safe fuel slots .absolute) (init : safe p.start)
    (prices : ∀ n < fuel, ∀ k < slots, ∀ s, safe s → p.Prices n k s i r) :
    p.Bound fuel slots safe (fun _ _ _ => v) :=
  ⟨init, fun _ _ _ _ => fit.stop, fun _ _ _ _ => fit.stop, valid.next,
    fun n hn k hk s hs => (prices n hn k hk s hs).step (valid.rates n hn k hk s hs) fit⟩

#print axioms Quote.of_cap
#print axioms Prices.step_slots
#print axioms Prices.step_at
#print axioms Prices.step
#print axioms Fits.bound
end
end Alias29.SignRetry.PaidLoop
