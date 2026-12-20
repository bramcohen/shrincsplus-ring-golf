import Uniform2754ChainWarmProofTraceShadowRound

namespace WarmCore.Intake.Shadow
open Finset

variable {σ τ : Type} {size : σ → ℕ} {rows : ℕ → (x : σ) → Row σ size x}
  {q : ℕ} {start : σ → ℚ} {L : ℚ}

/-- The last fee can be smaller than the cutoff. Before that ceiling the
sample gap still applies, so the cost is at most one extra unit per cell. -/
theorem RoundedTrace.before_trim (T : RoundedTrace rows τ q L start)
    (hL : 1 < L) {a : ℚ} (ha : inflation L ≤ a) (hs : ∀ x, 0 ≤ start x)
    (n : ℕ) (x : σ) :
    (T.cube n x).eval (T.sample n) ≤
      a ^ (2*n+2) * idealRun rows q start (n+1) x := by
  have ha0 := (inflation_nonneg hL).trans ha
  let V := idealRun rows q start n
  have hsample (i : τ) :
      T.sample n i ≤ (a * a ^ (2*n+1)) * (T.age n i).eval V := by
    have hg := (T.age n i).gap hL (T.ageGap n i) (T.retained n)
    have hz : 0 ≤ (T.age n i).eval (T.state n) := by
      rcases hg with h | h <;> linarith
    rw [mul_assoc]
    exact (sample_le hL hg (T.zero n i) (T.ceilSample n i)).trans
      ((mul_le_mul_of_nonneg_right ha hz).trans
        (mul_le_mul_of_nonneg_left ((T.age n i).bound (T.bound hL ha hs n)) ha0))
  change _ ≤ a ^ (2*n+2) * (rows n x).applyQ q V
  rw [T.factor, pow_succ' a (2*n+1)]
  exact (T.cube n x).bound hsample

/-- Rejected weights are capped twice. The first cap counts the available
slots. The second uses their combined shadow price before trimming. -/
theorem group_reject (I : Finset σ) (loss shadow : σ → ℚ) (late a upper : ℚ)
    (ha : 0 ≤ a) (hl : ∀ x ∈ I, loss x ≤ late)
    (hs : ∀ x ∈ I, loss x ≤ a * shadow x + 1)
    (hu : ∑ x ∈ I, shadow x ≤ upper) :
    ∑ x ∈ I, loss x ≤ min (I.card * late) (a * upper + I.card) := by
  apply le_min
  · simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hl
  · calc
      _ ≤ ∑ x ∈ I, (a * shadow x + 1) := sum_le_sum hs
      _ = a * (∑ x ∈ I, shadow x) + I.card := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hu ha]

/-- Apply the two caps to a group of outputs of the same step. The group
may be a singleton, all flags of a fixed shape, or a coarser partition. -/
theorem RoundedTrace.reject_bound (T : RoundedTrace rows τ q L start)
    (hL : 1 < L) {a : ℚ} (ha : inflation L ≤ a) (hs : ∀ x, 0 ≤ start x)
    (n : ℕ) (I : Finset σ) (loss : σ → ℚ) (upper : ℚ)
    (hl : ∀ x ∈ I, loss x ≤ L)
    (hc : ∀ x ∈ I, loss x ≤ (T.cube n x).eval (T.sample n) + 1)
    (hu : ∑ x ∈ I, idealRun rows q start (n+1) x ≤ upper) :
    ∑ x ∈ I, loss x ≤ min (I.card * L) (a ^ (2*n+2) * upper + I.card) := by
  refine group_reject I loss _ L _ upper (pow_nonneg ((inflation_nonneg hL).trans ha) _)
    hl ?_ hu
  intro x hx
  have h := T.before_trim hL ha hs n x
  exact (hc x hx).trans (by linarith)

#print axioms RoundedTrace.reject_bound
end WarmCore.Intake.Shadow
