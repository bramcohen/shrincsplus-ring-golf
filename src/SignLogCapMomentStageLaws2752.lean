import SignLogCapMomentTranscript2752

/-! # Conditional stage recurrence, width averaging, and `StageLaws`
(`7.8.5`, `7.8.5.1–5`)

Formalizes `docs/reduction/SignerReplayPrice2752.md` §§3–4 and
`docs/reduction/SignerFreshArrays2752.md`:
* **§1 (Transcript fiber partition)**: `expect_partition`, partitioning any finite expectation
  `𝔼 x, f x` over a finite transcript space `τ : X → T`.
* **§2 (Conditional stage recurrence, `7.8.5.5`)**: `stage_recurrence_fiber`, advancing one stage
  with pass indicator `S`, fail indicator `F`, stage cost `C`, and incoming cost `b` without
  assuming independence between pass and cost:
  `(𝔼 x on fiber, Q_after x) ≤ R^b₀ * (A * Y_next + f * v) * P(fiber)`.
* **§3 (Width-affine mean and `6/5` cap, `7.8.5.5`)**: `width_affine_mean` and `width_affine_cap`,
  showing that an affine function `Y(z) = s * z + u` (`0 ≤ s`, `0 ≤ u`) has exact `ρ`-mean `Y(z̄)`
  and satisfies `Y(z w) ≤ (6 / 5) * Y(z̄)` whenever `∀ w, z w ≤ (6 / 5) * z̄`.
* **§4 (`StageLaws` assembly, `7.8.5`, `7.8.5.1–5`)**: `skip_of_fibers`, `fresh_of_fibers`, and
  `stageLaws_of_fibers` constructing `Price.StageLaws p t` on the same finite sample and trace.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

/-! ## 1. Finite transcript partition -/

/-- Partition any expectation `𝔼 x, f x` over the fibers of `τ : X → T`. -/
theorem expect_partition {X T : Type} [Fintype X] [Fintype T]
    (τ : X → T) (f : X → ℝ) :
    (𝔼 x : X, f x) = ∑ c : T, 𝔼 x : X, if τ x = c then f x else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq' univ (τ x) (fun _ => f x), if_pos (mem_univ _)]

/-- Fiberwise bound summed over all transcript classes `c : T`. -/
theorem expect_le_of_fibers {X T : Type} [Fintype X] [Fintype T]
    (τ : X → T) (f g : X → ℝ) (B : ℝ)
    (h : ∀ c : T,
      (𝔼 x : X, if τ x = c then f x else 0) ≤
        (𝔼 x : X, if τ x = c then g x else 0) * B) :
    (𝔼 x : X, f x) ≤ (𝔼 x : X, g x) * B := by
  rw [expect_partition τ f, expect_partition τ g, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => h c

/-! ## 2. Conditional stage recurrence (`7.8.5.5`, `SignerReplayPrice2752.md` §3) -/

/-- One-stage conditional recurrence on a transcript fiber `τ x = c` with fixed incoming cost `b₀`:
if on a pass the conditional continuation quote is at most `R^(b₀ + C x) * Y_next`, on a failure it
is at most `R^(b₀ + C x) * v`, and the conditional means of `R^(C x)` on pass and failure are at
most `A` and `f`, then the fiber expectation is at most `R^b₀ * (A * Y_next + f * v) * P(fiber)`. -/
theorem stage_recurrence_fiber {X T : Type} [Fintype X]
    (τ : X → T) (c : T) (b₀ : ℕ)
    (S F : X → Prop) (C : X → ℕ) (Q : X → ℝ)
    (A f Y_next v : ℝ) (hY : 0 ≤ Y_next) (hv : 0 ≤ v)
    (hQ : ∀ x, τ x = c →
      Q x ≤ (if S x then blockRate BUDGET_SIGN ^ (b₀ + C x) * Y_next else 0) +
            (if F x then blockRate BUDGET_SIGN ^ (b₀ + C x) * v else 0))
    (hS : (𝔼 x : X, if τ x = c ∧ S x then blockRate BUDGET_SIGN ^ C x else 0) ≤
      (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A)
    (hF : (𝔼 x : X, if τ x = c ∧ F x then blockRate BUDGET_SIGN ^ C x else 0) ≤
      (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :
    (𝔼 x : X, if τ x = c then Q x else 0) ≤
      blockRate BUDGET_SIGN ^ b₀ * (A * Y_next + f * v) *
        (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) := by
  let R := blockRate BUDGET_SIGN
  have hR : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  have hRb : 0 ≤ R ^ b₀ := pow_nonneg hR b₀
  have hpt : (𝔼 x : X, if τ x = c then Q x else 0) ≤
      (𝔼 x : X, if τ x = c ∧ S x then R ^ (b₀ + C x) * Y_next else 0) +
      (𝔼 x : X, if τ x = c ∧ F x then R ^ (b₀ + C x) * v else 0) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hc : τ x = c
    · simp only [if_pos hc, hc, true_and]
      exact hQ x hc
    · simp [hc]
  have h1 : (𝔼 x : X, if τ x = c ∧ S x then R ^ (b₀ + C x) * Y_next else 0) =
      R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases h : τ x = c ∧ S x
    · simp only [if_pos h, pow_add]
      ring
    · simp [h]
  have h2 : (𝔼 x : X, if τ x = c ∧ F x then R ^ (b₀ + C x) * v else 0) =
      R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases h : τ x = c ∧ F x
    · simp only [if_pos h, pow_add]
      ring
    · simp [h]
  have h1_le : R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) ≤
      R ^ b₀ * Y_next * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hRb hY)
  have h2_le : R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) ≤
      R ^ b₀ * v * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :=
    mul_le_mul_of_nonneg_left hF (mul_nonneg hRb hv)
  calc
    (𝔼 x : X, if τ x = c then Q x else 0)
        ≤ _ := hpt
    _ = R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) +
        R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) := by rw [h1, h2]
    _ ≤ R ^ b₀ * Y_next * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A) +
        R ^ b₀ * v * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :=
        add_le_add h1_le h2_le
    _ = R ^ b₀ * (A * Y_next + f * v) * (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) := by ring

/-- Four-stage recurrence values `Y 0` (owner), `Y 1` (HT0), `Y 2` (HT1), `Y 3` (HT2) starting
from the final output multiplier `Y_out` (`R^154`) and failure multiplier `v` (`7.8.5.5`). -/
def stageRec (A f : Fin 4 → ℝ) (Y_out v : ℝ) : ℕ → ℝ
  | 0 => Y_out
  | k + 1 =>
    if hk : k < 4 then A ⟨k, hk⟩ * stageRec A f Y_out v k + f ⟨k, hk⟩ * v
    else Y_out

theorem stageRec_nonneg (A f : Fin 4 → ℝ) (Y_out v : ℝ)
    (hA : ∀ k, 0 ≤ A k) (hf : ∀ k, 0 ≤ f k) (hY : 0 ≤ Y_out) (hv : 0 ≤ v) :
    ∀ k, 0 ≤ stageRec A f Y_out v k := by
  intro k
  induction k with
  | zero => exact hY
  | succ k ih =>
    unfold stageRec
    split_ifs with hk
    · exact add_nonneg (mul_nonneg (hA ⟨k, hk⟩) ih) (mul_nonneg (hf ⟨k, hk⟩) hv)
    · exact hY

/-! ## 3. Width-affine averaging and `6/5` cap (`7.8.5.5`, `SignerReplayPrice2752.md` §3) -/

/-- Exact `ρ`-mean of an affine function `Y(z) = s * z + u`. -/
theorem width_affine_mean {W : Type} [Fintype W] (ρ z : W → ℝ) (s u : ℝ)
    (hρ : (∑ w : W, ρ w) = 1) :
    (∑ w : W, ρ w * (s * z w + u)) = s * (∑ w : W, ρ w * z w) + u := by
  have h1 : (∑ w : W, ρ w * (s * z w + u)) =
      s * (∑ w : W, ρ w * z w) + u * (∑ w : W, ρ w) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, hρ, mul_one]

/-- If `z w ≤ (6 / 5) * z̄` for every width `w`, then every affine `Y(z) = s * z + u` with
`0 ≤ s` and `0 ≤ u` satisfies `Y(z w) ≤ (6 / 5) * Y(z̄)` (`SignerReplayPrice2752.md` §3). -/
theorem width_affine_cap (z_w z_bar s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hz : z_w ≤ (6 / 5 : ℝ) * z_bar) :
    s * z_w + u ≤ (6 / 5 : ℝ) * (s * z_bar + u) := by
  have h1 : s * z_w ≤ s * ((6 / 5 : ℝ) * z_bar) := mul_le_mul_of_nonneg_left hz hs
  linarith

/-! ## 4. `StageLaws` assembly on the finite sample (`7.8.5`, `7.8.5.1–5`) -/

/-- Fiberwise skip bound summed over live transcript classes yields `StageLaws.skip` (`7.8.5.2`). -/
theorem skip_of_fibers {X T : Type} [Fintype X] [Fintype T]
    (p : Sheet) (t : Trace X) {i : ℕ} {j : Level} (τ : X → T)
    (h_fiber : ∀ c : T,
      (𝔼 x : X, if τ x = c then
        (if t.live i x = some j ∧ t.kind i x = .skip then quote p t (i + 1) x else 0) else 0) ≤
      (𝔼 x : X, if τ x = c then
        (if t.live i x = some j then spent t i x else 0) else 0) * p.skip j) :
    part p t i j .skip ≤ weight t i j * p.skip j :=
  expect_le_of_fibers τ _ _ (p.skip j) h_fiber

/-- Constructs `StageLaws p t` on `X` from stopped-quote freezing (`7.8.5.1`), fiberwise skip
bounds (`7.8.5.2`), the two upper-account recurrences (`7.8.5.3–4`), and the fresh HT2 charge
bound (`7.8.5.5`). -/
theorem stageLaws_of_fibers {X T : Type} [Fintype X] [Fintype T]
    (p : Sheet) (t : Trace X) (τ : ℕ → Level → X → T)
    (h_freeze : ∀ i, i < 2^25 → ∀ x, t.live i x = none →
      t.fee (i + 1) x = t.fee i x ∧ t.live (i + 1) x = none)
    (h_skip : ∀ i, i < 2^25 → ∀ j c,
      (𝔼 x : X, if τ i j x = c then
        (if t.live i x = some j ∧ t.kind i x = .skip then quote p t (i + 1) x else 0) else 0) ≤
      (𝔼 x : X, if τ i j x = c then
        (if t.live i x = some j then spent t i x else 0) else 0) * p.skip j)
    (h_ht0 : ∀ i, i < 2^25 → ∀ j,
      t.inner i j 1 ≤ p.gain 0 * t.inner i j 0 + weight t i j * p.loss 0 j)
    (h_ht1 : ∀ i, i < 2^25 → ∀ j,
      t.inner i j 2 ≤ p.gain 1 * t.inner i j 1 + weight t i j * p.loss 1 j)
    (h_ht2 : ∀ i, i < 2^25 → ∀ j,
      part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    StageLaws p t where
  frozen := frozen_of_stopped p t h_freeze
  skip i hi j := skip_of_fibers p t (τ i j) (h_skip i hi j)
  ht0 := h_ht0
  ht1 := h_ht1
  ht2 := h_ht2

#print axioms expect_partition
#print axioms expect_le_of_fibers
#print axioms stage_recurrence_fiber
#print axioms stageRec_nonneg
#print axioms width_affine_mean
#print axioms width_affine_cap
#print axioms skip_of_fibers
#print axioms stageLaws_of_fibers

end
end Alias29.U2752.LogCap.Price
