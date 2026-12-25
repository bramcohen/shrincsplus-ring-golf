import PaidPrefixMoment

/-! Turn a local refresh law into a prefix-weighted price bound.
The refresh may depend on the salt answer about to be processed.
Conservation of the uniform table average and preservation of the prefix
on its support imply exact invariance, including at zero weights. -/

namespace Alias29.SignRetry.PaidLoop.Access
open ShrincsGolf Alias29.Contest Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {S X A Ω : Type} [Fintype X] [Fintype A] [Fintype Ω] [Nonempty Ω]

private theorem invariant (refresh : X → Ω → X)
    (mean : ∀ G : X → ℝ, (𝔼 x, 𝔼 o, G (refresh x o)) = 𝔼 x, G x)
    (W : X → ℝ) (mon : ∀ x o, W x ≤ W (refresh x o)) (x : X) (o : Ω) :
    W (refresh x o) = W x := by
  have zero : (𝔼 y, 𝔼 t, (W (refresh y t) - W y)) = 0 := by
    simp only [expect_sub_distrib, Fintype.expect_const, mean W, sub_self]
  have nn (y : X) (_ : y ∈ univ) (t : Ω) (_ : t ∈ univ) :
      0 ≤ W (refresh y t) - W y := sub_nonneg.mpr (mon y t)
  have row := (expect_eq_zero_iff_of_nonneg (fun y hy =>
    expect_nonneg (nn y hy))).mp zero x (mem_univ x)
  exact sub_eq_zero.mp ((expect_eq_zero_iff_of_nonneg (nn x (mem_univ x))).mp row o (mem_univ o))

variable (a : Access S X) (p : X → PaidLoop S A) (V : Nat → Nat → S → ℝ)

/-- One observation and its continuation are priced under the same
refresh. No independence between the charge and the outcome is needed. -/
def price (n k : Nat) (s : S) (x : X) (b : A) : ℝ :=
  blockRate BUDGET_SIGN ^ (p x).charge n k s b *
    continuation V n k ((p x).visit n k s b)

/-- It suffices to prove the inequality on the fresh answer and
refreshed outside table together. Each answer may select a different
refresh, provided that each one preserves the uniform table law. -/
theorem resample (refresh : Nat → Nat → S → A → X → Ω → X)
    (mean : ∀ n k s b, ∀ G : X → ℝ,
      (𝔼 x, 𝔼 o, G (refresh n k s b x o)) = 𝔼 x, G x)
    (free : ∀ n k s x, a.ready (n+1) (k+1) s x → ∀ b o,
      a.free (n+1) (k+1) s x (refresh n k s b x o))
    (law : ∀ n k s x, a.ready (n+1) (k+1) s x →
      (𝔼 b, 𝔼 o, price p V n k s (refresh n k s b x o) b) ≤ V (n+1) (k+1) s) :
    a.Paid p V := by
  intro n k s W ok
  let f := price p V n k s
  let r := refresh n k s
  have same (b : A) : (𝔼 x, W x * f x b) = 𝔼 x, W x * 𝔼 o, f (r b x o) b := by
    have mon (x : X) (o : Ω) : W x ≤ W (r b x o) := by
      by_cases zero : W x = 0
      · exact zero.trans_le (ok.1 _)
      obtain ⟨ready, fixed⟩ := ok.2 x zero
      exact (fixed _ (free n k s x ready b o)).symm.le
    rw [← mean n k s b (fun x => W x * f x b)]
    simp only [invariant _ (mean n k s b) W mon, ← mul_expect]
    rfl
  change (𝔼 x, W x * 𝔼 b, f x b) ≤ _
  simp only [mul_expect]
  rw [expect_comm]
  simp_rw [same]
  rw [expect_comm, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [← mul_expect]
  by_cases zero : W x = 0
  · simp [zero]
  exact mul_le_mul_of_nonneg_left (law n k s x (ok.2 x zero).1) (ok.1 x)

#print axioms resample
end
end Alias29.SignRetry.PaidLoop.Access
