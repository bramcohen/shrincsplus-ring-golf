import SignLogCapMomentFresh2752

/-! FreshLiveFibers2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place Mark acceptance lastMax)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.PhysSelect (nums)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)

/-- Live-only form of StageLaws2752.fresh_of_fibers. The coordinate and
    the other class data are obtained after discarding the zero classes. -/
theorem fresh_live_bound {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T)
    (widthOf : (D → BitVec 256) → Width)
    (u s_aff u_aff : ℝ) (z : Width → ℝ)
    (hu0 : 0 ≤ u)
    (hY0 : ∀ w : Width, 0 ≤ s_aff * z w + u_aff)
    (hρ_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1)
    (data : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∃ (q : D) (b : ℕ) (mk : Mark) (hist : History Place),
        (∀ h a, τ h = c ↔ τ (Function.update h q a) = c) ∧
        (∀ h, τ h = c → t.live i h = some j ∧ t.fee i h = b) ∧
        ∀ w : Width,
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b * u * (s_aff * z w + u_aff)) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ Uniform2752.PhysSelect.kind mk hist (h q) = .fresh w
          then (1 : ℝ) else 0))
    (hinner : weight t i j * (u * (acceptance : ℝ) *
        (s_aff * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w) + u_aff)) ≤
      p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j := by
  let R := blockRate BUDGET_SIGN
  have hR0 : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  let zBar := ∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w
  have hmain : part p t i j .fresh ≤
      weight t i j * (u * (acceptance : ℝ) * (s_aff * zBar + u_aff)) := by
    refine expect_le_of_fibers τ _ _ (u * (acceptance : ℝ) * (s_aff * zBar + u_aff)) fun c => ?_
    by_cases hne : ∃ h, τ h = c ∧ t.live i h = some j
    · obtain ⟨q,b,mk,hist,hinv,fixed,hw⟩ := data c hne
      have hprob0 : 0 ≤ 𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0 :=
        Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
      have hsplit :
          (𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh then quote p t (i + 1) h else 0) else 0) =
          ∑ w : Width, 𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
             then quote p t (i + 1) h else 0) else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hc : τ h = c
        · simp only [if_pos hc]
          by_cases hlf : t.live i h = some j ∧ t.kind i h = .fresh
          · simp only [if_pos hlf, hlf, true_and]
            rw [Finset.sum_ite_eq' univ (widthOf h) (fun _ => quote p t (i + 1) h),
              if_pos (mem_univ _)]
          · simp [hlf]
        · simp [hc]
      have hw_eq :
          (𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j then spent t i h else 0) else 0) =
          R ^ b * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hc : τ h = c
        · obtain ⟨hl,hfee⟩ := fixed h hc
          simp only [if_pos hc, if_pos hl, spent, hfee, mul_one]
        · simp [hc]
      have hsum_le :
          (∑ w : Width, 𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
             then quote p t (i + 1) h else 0) else 0) ≤
          ∑ w : Width, (R ^ b * u * (s_aff * z w + u_aff)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ)) := by
        refine Finset.sum_le_sum fun w _ => (hw w).trans ?_
        exact mul_le_mul_of_nonneg_left
          (fiber_fresh_le τ c q hinv mk hist w)
          (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) (hY0 w))
      have hfactor :
          (∑ w : Width, (R ^ b * u * (s_aff * z w + u_aff)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ))) =
          (R ^ b * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
            (u * (acceptance : ℝ) *
              (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * (s_aff * z w + u_aff))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        push_cast
        ring
      rw [hsplit, hw_eq]
      refine hsum_le.trans ?_
      rw [hfactor, width_affine_mean (fun w => (strict2752.wt (widthIndex w) : ℝ)) z s_aff u_aff hρ_sum]
    · push_neg at hne
      have hz1 : (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .fresh then quote p t (i + 1) h else 0) else 0) = 0 :=
        Finset.expect_eq_zero fun h _ => by
          by_cases hc : τ h = c
          · simp [hc, hne h hc]
          · simp [hc]
      have hz2 : (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j then spent t i h else 0) else 0) = 0 :=
        Finset.expect_eq_zero fun h _ => by
          by_cases hc : τ h = c
          · simp [hc, hne h hc]
          · simp [hc]
      rw [hz1, hz2, zero_mul]
  exact hmain.trans hinner

#print axioms fresh_live_bound

end
end Alias29.U2752.LogCap.Price
