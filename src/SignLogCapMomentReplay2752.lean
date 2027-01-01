import SignLogCapMomentStageLaws2752
import SignRows2752

/-! # Shared-stratum replay bound (`7.8.6`, `7.8.6.2–9`)

Formalizes `docs/reduction/SignerReplayPrice2752.md` §§2–4:
* **§1 (`7.8.6.2`, `7.8.6.5`, `7.8.6.6`)**: `shared_stratum_witness`, combining
  `SignRows.shared_upper` and `SignRows.shared_unreached` directly on actual prior failures `fs`
  without the 26-count `ReadyPhys` premise.
* **§2 (`7.8.6`, `7.8.6.4`, `7.8.6.7–9`)**: `replay_of_unread`, proving `Price.Replay p t` on
  `D → BitVec 256` by actually combining:
  - `fiber_shared_le` (`Uniform2752.PhysSelect.shared_le`, joint across widths),
  - `Uniform2752.PhysSelect.strat_le` (`strat s ≤ acceptance * mStrat s`),
  - `width_affine_cap` (`Y_s(w) ≤ (6 / 5) * Y_s`), and
  - `shared_stratum_witness` on each shared stratum `s : Fin 3`,
  summing over transcript fibers `c : T` to obtain
  `part p t i j .shared ≤ weight t i j * p.shared j`.

Separate census rows supplying the physical inputs:
* `7.8.5.6` / `7.8.5.6.5`: unread scan coordinate invariance `hinv`.
* `7.8.6.3–4`, `7.8.6.8`: hard shared-prefix price `D_pref s` and conditional fresh-tail bound
  `Y_s(w)` after the shared prefix.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place Mark acceptance)
open Uniform2752.Loop (History)
open Uniform2752.PhysSelect (excluded stratum strat strat_le)
open Uniform2752.PhysSheet (mStrat)
open Uniform2752.SignRows (idx Shares Reached shared_upper shared_unreached)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

/-! ## 1. Direct prior-failure witness without 26-count `ReadyPhys` (`7.8.6.2`, `7.8.6.5`, `7.8.6.6`) -/

/-- For any non-excluded place `p` at shared stratum `i` of actual prior failures `fs`:
1. `i < 3`,
2. some prior failure `f ∈ fs` with `idx f.2 ≤ i` shares every upper stage `k > i`, and
3. every fresh tail stage `k ≤ i` is unreached (`¬ Reached fs k p`). -/
theorem shared_stratum_witness {fs : History Place} {p : Place} {i : ℕ}
    (ex : ¬ excluded fs p) (h : stratum fs p = some i) :
    i < 3 ∧
      (∃ f ∈ fs, idx f.2 ≤ i ∧ ∀ k, i < k → Shares k p f.1) ∧
      (∀ k ≤ i, ¬ Reached fs k p) := by
  obtain ⟨hlt, hf⟩ := shared_upper ex h
  exact ⟨hlt, hf, fun k hk => shared_unreached ex h k hk⟩

/-! ## 2. Unread-scan shared replay bound (`7.8.6`, `7.8.6.4`, `7.8.6.7–9`) -/

/-- Proves `part p t i j .shared ≤ weight t i j * p.shared j` on `D → BitVec 256` from:
* `fiber_shared_le` (`Uniform2752.PhysSelect.shared_le`, joint across widths),
* `PhysSelect.strat_le` (`strat s ≤ acceptance * mStrat s`),
* `width_affine_cap` (`s_aff * z_max + u_aff ≤ (6 / 5) * (s_aff * z_bar + u_aff)`), and
* the per-stratum hard prefix price `D_pref s` + conditional fresh-tail bound (`7.8.6.4`, `7.8.6.8`). -/
theorem shared_of_unread {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (q₀ : T → D) (b₀ : T → ℕ)
    (mark : T → Mark) (fs : T → History Place)
    (stratOf : (D → BitVec 256) → Fin 3)
    (u : ℝ) (D_pref s_aff u_aff : Fin 3 → ℝ) (z_max z_bar : Fin 3 → ℝ)
    (hu0 : 0 ≤ u)
    (hD0 : ∀ s, 0 ≤ D_pref s)
    (hs0 : ∀ s, 0 ≤ s_aff s) (hu_aff0 : ∀ s, 0 ≤ u_aff s)
    (hz_cap : ∀ s, z_max s ≤ (6 / 5 : ℝ) * z_bar s)
    (hY_nonneg : ∀ s, 0 ≤ s_aff s * z_max s + u_aff s)
    (hinv : ∀ c h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
    (hconst : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) → ∀ h, τ h = c → t.live i h = some j)
    (hlive : ∀ c h, τ h = c → t.live i h = some j →
      (fs c).length = j.val ∧ t.fee i h = b₀ c)
    (hshared_s : ∀ c (s : Fin 3), (∃ h, τ h = c ∧ t.live i h = some j) →
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ c * u * D_pref s * (s_aff s * z_max s + u_aff s)) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ ∃ w, Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .shared s.val w
          then (1 : ℝ) else 0))
    (hbound : u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
        ∑ s : Fin 3, (mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * D_pref s) ≤
      p.shared j) :
    part p t i j .shared ≤ weight t i j * p.shared j := by
  let R := blockRate BUDGET_SIGN
  have hR0 : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  refine expect_le_of_fibers τ _ _ (p.shared j) fun c => ?_
  by_cases hne : ∃ h, τ h = c ∧ t.live i h = some j
  · have hall := hconst c hne
    obtain ⟨h₀, hc₀, hl₀⟩ := hne
    have hlen : (fs c).length = j.val := (hlive c h₀ hc₀ hl₀).1
    have hprob0 : 0 ≤ 𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0 :=
      Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsplit :
        (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .shared then quote p t (i + 1) h else 0) else 0) =
        ∑ s : Fin 3, 𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
           then quote p t (i + 1) h else 0) else 0 := by
      rw [← Finset.expect_sum_comm]
      refine Finset.expect_congr rfl fun h _ => ?_
      by_cases hc : τ h = c
      · simp only [if_pos hc]
        by_cases hls : t.live i h = some j ∧ t.kind i h = .shared
        · simp only [if_pos hls, hls, true_and]
          rw [Finset.sum_ite_eq' univ (stratOf h) (fun _ => quote p t (i + 1) h),
            if_pos (mem_univ _)]
        · simp [hls]
      · simp [hc]
    have hw_eq :
        (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j then spent t i h else 0) else 0) =
        R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun h _ => ?_
      by_cases hc : τ h = c
      · have hl := hall h hc
        simp only [if_pos hc, if_pos hl, spent, (hlive c h hc hl).2, mul_one]
      · simp [hc]
    have hterm : ∀ s : Fin 3,
        (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
           then quote p t (i + 1) h else 0) else 0) ≤
        (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
          (u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
            ((mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * D_pref s))) := by
      intro s
      have hcoef0 : 0 ≤ R ^ b₀ c * u * D_pref s * (s_aff s * z_max s + u_aff s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) (hD0 s)) (hY_nonneg s)
      have hfib := (hshared_s c s ⟨h₀, hc₀, hl₀⟩).trans
        (mul_le_mul_of_nonneg_left
          (fiber_shared_le τ c (q₀ c) (hinv c) (mark c) (fs c) s.val) hcoef0)
      have hstrat : (((fs c).length * strat s.val : ℚ) : ℝ) ≤
          (j.val : ℝ) * ((acceptance : ℝ) * (mStrat s.val : ℝ)) := by
        rw [hlen]
        push_cast
        have hs' : (strat s.val : ℝ) ≤ (acceptance : ℝ) * (mStrat s.val : ℝ) := by
          exact_mod_cast strat_le s.val
        exact mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)
      have hcap : s_aff s * z_max s + u_aff s ≤ (6 / 5 : ℝ) * (s_aff s * z_bar s + u_aff s) :=
        width_affine_cap (z_max s) (z_bar s) (s_aff s) (u_aff s) (hs0 s) (hu_aff0 s) (hz_cap s)
      have hm0 : 0 ≤ (j.val : ℝ) * ((acceptance : ℝ) * (mStrat s.val : ℝ)) := by
        have hacc : (0 : ℝ) ≤ (acceptance : ℝ) := by
          exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ acceptance)
        have hms : (0 : ℝ) ≤ (mStrat s.val : ℝ) := by
          have : (0 : ℚ) ≤ mStrat s.val := by
            rcases s with ⟨_ | _ | _ | _, hs⟩ <;> try omega
            all_goals decide +kernel
          exact_mod_cast this
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hacc hms)
      calc
        _ ≤ (R ^ b₀ c * u * D_pref s * (s_aff s * z_max s + u_aff s)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              (((fs c).length * strat s.val : ℚ) : ℝ)) := hfib
        _ ≤ (R ^ b₀ c * u * D_pref s * (s_aff s * z_max s + u_aff s)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((j.val : ℝ) * ((acceptance : ℝ) * (mStrat s.val : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstrat hprob0) hcoef0
        _ ≤ (R ^ b₀ c * u * D_pref s * ((6 / 5 : ℝ) * (s_aff s * z_bar s + u_aff s))) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((j.val : ℝ) * ((acceptance : ℝ) * (mStrat s.val : ℝ)))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcap (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) (hD0 s)))
              (mul_nonneg hprob0 hm0)
        _ = (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
            (u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
              ((mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * D_pref s))) := by ring
    rw [hsplit, hw_eq]
    calc
      _ ≤ ∑ s : Fin 3,
            (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
              (u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
                ((mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * D_pref s))) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
            (u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
              ∑ s : Fin 3, (mStrat s.val : ℝ) * (s_aff s * z_bar s + u_aff s) * D_pref s)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) * p.shared j :=
          mul_le_mul_of_nonneg_left hbound (mul_nonneg (pow_nonneg hR0 _) hprob0)
  · push_neg at hne
    have hz1 : (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .shared then quote p t (i + 1) h else 0) else 0) = 0 :=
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

#print axioms shared_stratum_witness
#print axioms shared_of_unread

end
end Alias29.U2752.LogCap.Price
