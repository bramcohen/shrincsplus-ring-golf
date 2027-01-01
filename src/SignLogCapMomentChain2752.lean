import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic

/-! # The stage chain on transcript fibers (CERT.3.2.7, shared with the fresh case)

See docs/reduction/SignLogCapMomentChain2752.md. The induction of SignerReplayPrice2752.md,
section "Conditional cost of the remaining stages", on a finite table space:

* `back`: the backward stage values `Y N = Yout`, `Y n = A n * Y (n+1) + f n * v`.
* `back_nonneg`: they are nonnegative.
* `chain_fiber`: on every class `c` of the entry transcript `τ n` of a reached stage,
  `𝔼 [τ n = c ∧ reach n] Q n ≤ Y n * 𝔼 [τ n = c ∧ reach n]`, from the pointwise step, the reach
  and measurability facts, and the per-stage laws `hS`, `hF` (the fresh physical indicator laws,
  taken as given).
-/

namespace Alias29.U2752.LogCap.Price
namespace Chain
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Backward stage values. -/
def back (N : ℕ) (A f : ℕ → ℝ) (v Yout : ℝ) (n : ℕ) : ℝ :=
  if n < N then A n * back N A f v Yout (n + 1) + f n * v else Yout
termination_by N - n

theorem back_lt {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} {n : ℕ} (h : n < N) :
    back N A f v Yout n = A n * back N A f v Yout (n + 1) + f n * v := by
  rw [back, if_pos h]

theorem back_ge {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} {n : ℕ} (h : ¬ n < N) :
    back N A f v Yout n = Yout := by
  rw [back, if_neg h]

theorem back_nonneg {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hv : 0 ≤ v) (hY : 0 ≤ Yout) (n : ℕ) : 0 ≤ back N A f v Yout n := by
  suffices key : ∀ k n, N - n = k → 0 ≤ back N A f v Yout n from key _ n rfl
  intro k
  induction k with
  | zero =>
    intro n hn
    rw [back_ge (by omega)]
    exact hY
  | succ k ih =>
    intro n hn
    rw [back_lt (by omega)]
    exact add_nonneg (mul_nonneg (hA n) (ih (n + 1) (by omega))) (mul_nonneg (hf n) hv)

variable {X T : Type} [Fintype X] [Fintype T]

theorem partition (τ : X → T) (g : X → ℝ) :
    (𝔼 x : X, g x) = ∑ c : T, 𝔼 x : X, if τ x = c then g x else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq univ (τ x) (fun _ => g x), if_pos (mem_univ _)]

/-- **The stage chain.** -/
theorem chain_fiber (N : ℕ) (τ : ℕ → X → T) (reach S F : ℕ → X → Prop) (C : ℕ → X → ℕ)
    (Q : ℕ → X → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, n < N → ∀ x, reach n x →
      Q n x ≤ (if S n x then R ^ C n x * Q (n + 1) x else 0) +
        (if F n x then R ^ C n x * v else 0))
    (hreach : ∀ n, n < N → ∀ x, reach n x → S n x → reach (n + 1) x)
    (hrefine : ∀ n, n < N → ∀ x y, τ (n + 1) x = τ (n + 1) y → τ n x = τ n y)
    (hmeas : ∀ n, n < N → ∀ x y, τ (n + 1) x = τ (n + 1) y →
      (reach n x ↔ reach n y) ∧ (S n x ↔ S n y) ∧ C n x = C n y)
    (hS : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) ≤
        A n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x else 0) ≤
        f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0)
    (hend : ∀ x, reach N x → Q N x ≤ Yout) :
    ∀ n, n ≤ N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        back N A f v Yout n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 := by
  suffices key : ∀ k n, n + k = N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        back N A f v Yout n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 by
    intro n hn c
    exact key (N - n) n (by omega) c
  intro k
  induction k with
  | zero =>
    intro n hn c
    have hN : ¬ n < N := by omega
    have hn' : n = N := by omega
    rw [back_ge hN, Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : τ n x = c ∧ reach n x
    · rw [if_pos h, if_pos h, mul_one]
      have e := hend x (hn' ▸ h.2)
      rw [hn']
      exact e
    · rw [if_neg h, if_neg h, mul_zero]
  | succ k ih =>
    intro n hn c
    have hlt : n < N := by omega
    have ih' := ih (n + 1) (by omega)
    have hY' : 0 ≤ back N A f v Yout (n + 1) := back_nonneg hA hf hv hY (n + 1)
    -- the pointwise step
    have step : (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) +
        (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : τ n x = c ∧ reach n x
      · have e1 : (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) =
            if S n x then R ^ C n x * Q (n + 1) x else 0 := by
          by_cases hs : S n x
          · rw [if_pos ⟨h.1, h.2, hs⟩, if_pos hs]
          · rw [if_neg (fun h' => hs h'.2.2), if_neg hs]
        have e2 : (if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) =
            if F n x then R ^ C n x * v else 0 := by
          by_cases hs : F n x
          · rw [if_pos ⟨h.1, h.2, hs⟩, if_pos hs]
          · rw [if_neg (fun h' => hs h'.2.2), if_neg hs]
        rw [if_pos h, e1, e2]
        exact hstep n hlt x h.2
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩),
          add_zero]
    -- failures
    have fail : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) ≤
        v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) := by
      have e : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) =
          v * 𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x else 0 := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases h : τ n x = c ∧ reach n x ∧ F n x
        · rw [if_pos h, if_pos h, mul_comm]
        · rw [if_neg h, if_neg h, mul_zero]
      rw [e]
      exact mul_le_mul_of_nonneg_left (hF n hlt c) hv
    -- passes, split over the outgoing classes
    have pass : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) ≤
        back N A f v Yout (n + 1) *
          𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0 := by
      have p1 : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) =
          ∑ c' : T, 𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0 :=
        partition (τ (n + 1)) _
      have p2 : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) =
          ∑ c' : T, 𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0 :=
        partition (τ (n + 1)) _
      rw [p1, p2, Finset.mul_sum]
      refine Finset.sum_le_sum fun c' _ => ?_
      by_cases hex : ∃ y, τ (n + 1) y = c' ∧ (τ n y = c ∧ reach n y ∧ S n y)
      · obtain ⟨y, hy, hGy⟩ := hex
        have onc : ∀ x, τ (n + 1) x = c' →
            (τ n x = c ∧ reach n x ∧ S n x) ∧ C n x = C n y ∧ reach (n + 1) x := by
          intro x hx
          have e := hmeas n hlt x y (hx.trans hy.symm)
          have e2 := hrefine n hlt x y (hx.trans hy.symm)
          have Gx : τ n x = c ∧ reach n x ∧ S n x :=
            ⟨e2.trans hGy.1, e.1.mpr hGy.2.1, e.2.1.mpr hGy.2.2⟩
          exact ⟨Gx, e.2.2, hreach n hlt x Gx.2.1 Gx.2.2⟩
        have hl : (𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0) =
            R ^ C n y * 𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then Q (n + 1) x else 0 := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun x _ => ?_
          by_cases hx : τ (n + 1) x = c'
          · obtain ⟨Gx, Cx, rx⟩ := onc x hx
            rw [if_pos hx, if_pos Gx, if_pos ⟨hx, rx⟩, Cx]
          · rw [if_neg hx, if_neg (fun h => hx h.1), mul_zero]
        have hr : (𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0) =
            R ^ C n y * 𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0 := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun x _ => ?_
          by_cases hx : τ (n + 1) x = c'
          · obtain ⟨Gx, Cx, rx⟩ := onc x hx
            rw [if_pos hx, if_pos Gx, if_pos ⟨hx, rx⟩, Cx, mul_one]
          · rw [if_neg hx, if_neg (fun h => hx h.1), mul_zero]
        rw [hl, hr]
        calc R ^ C n y * (𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then Q (n + 1) x else 0)
            ≤ R ^ C n y * (back N A f v Yout (n + 1) *
                𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left (ih' c') (pow_nonneg hR _)
          _ = back N A f v Yout (n + 1) * (R ^ C n y *
                𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0) := by ring
      · simp only [not_exists, not_and] at hex
        have zl : ∀ x, (if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0) =
            (0 : ℝ) := by
          intro x
          by_cases hx : τ (n + 1) x = c'
          · rw [if_pos hx, if_neg (fun h => hex x hx h.1 h.2.1 h.2.2)]
          · rw [if_neg hx]
        have zr : ∀ x, (if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0) = (0 : ℝ) := by
          intro x
          by_cases hx : τ (n + 1) x = c'
          · rw [if_pos hx, if_neg (fun h => hex x hx h.1 h.2.1 h.2.2)]
          · rw [if_neg hx]
        simp only [zl, zr, Finset.expect_const_zero, mul_zero, le_refl]
    have passS := mul_le_mul_of_nonneg_left (hS n hlt c) hY'
    rw [back_lt hlt]
    calc (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0)
        ≤ _ := step
      _ ≤ back N A f v Yout (n + 1) *
            (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) +
          v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) := add_le_add pass fail
      _ ≤ back N A f v Yout (n + 1) *
            (A n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) +
          v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) :=
        add_le_add passS le_rfl
      _ = (A n * back N A f v Yout (n + 1) + f n * v) *
            𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 := by ring

#print axioms back_nonneg
#print axioms partition
#print axioms chain_fiber

end
end Chain
end Alias29.U2752.LogCap.Price
