import SignLogCapMomentStageLaws2752
import SignRows2752
import SignAdaptiveMoment

namespace Alias29.U2752.LogCap.Price
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

section
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place Mark acceptance)
open Uniform2752.Loop (History)
open Uniform2752.PhysSelect (excluded stratum strat strat_le)
open Uniform2752.PhysSheet (mStrat)
open Uniform2752.SignRows (idx Shares Reached shared_upper shared_unreached)
open Finset BigOperators
open scoped Classical
noncomputable section







theorem shared_stratum_witness {fs : History Place} {p : Place} {i : ℕ}
    (ex : ¬ excluded fs p) (h : stratum fs p = some i) :
    i < 3 ∧
      (∃ f ∈ fs, idx f.2 ≤ i ∧ ∀ k, i < k → Shares k p f.1) ∧
      (∀ k ≤ i, ¬ Reached fs k p) := by
  obtain ⟨hlt, hf⟩ := shared_upper ex h
  exact ⟨hlt, hf, fun k hk => shared_unreached ex h k hk⟩





def hardBlocksHT : Fin 3 → ℕ
  | ⟨0, _⟩ => 1870411
  | ⟨1, _⟩ => 2210765
  | ⟨2, _⟩ => 2100739


def sharedPrefixBlocks : Fin 3 → ℕ
  | ⟨0, _⟩ => hardBlocksHT 0 + hardBlocksHT 1 + hardBlocksHT 2
  | ⟨1, _⟩ => hardBlocksHT 1 + hardBlocksHT 2
  | ⟨2, _⟩ => hardBlocksHT 2


def sharedPrefixPrice (s : Fin 3) : ℝ :=
  blockRate BUDGET_SIGN ^ sharedPrefixBlocks s

theorem sharedPrefixPrice_nonneg (s : Fin 3) : 0 ≤ sharedPrefixPrice s :=
  pow_nonneg (zero_le_one.trans (blockRate_one _)) _


theorem sharedPrefixPrice_eq_prod :
    sharedPrefixPrice 0 =
      blockRate BUDGET_SIGN ^ hardBlocksHT 0 *
      blockRate BUDGET_SIGN ^ hardBlocksHT 1 *
      blockRate BUDGET_SIGN ^ hardBlocksHT 2 ∧
    sharedPrefixPrice 1 =
      blockRate BUDGET_SIGN ^ hardBlocksHT 1 *
      blockRate BUDGET_SIGN ^ hardBlocksHT 2 ∧
    sharedPrefixPrice 2 =
      blockRate BUDGET_SIGN ^ hardBlocksHT 2 := by
  refine ⟨?_, ?_, rfl⟩
  · unfold sharedPrefixPrice sharedPrefixBlocks
    rw [pow_add, pow_add]
  · unfold sharedPrefixPrice sharedPrefixBlocks
    rw [pow_add]





theorem hshared_s_of_prefix {D : Finset Query} {T T_pref : Type} [Fintype T_pref]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (c : T) (q₀ : D) (b₀ : ℕ)
    (mark : Mark) (fs : History Place)
    (stratOf : (D → BitVec 256) → Fin 3) (s : Fin 3)
    (τ_pref : (D → BitVec 256) → T_pref)
    (prefCost tailCost : (D → BitVec 256) → ℕ)
    (u Y_tail : ℝ) (hu : blockRate BUDGET_SIGN ≤ u) (hY0 : 0 ≤ Y_tail)
    (hv0 : ∀ k, 0 ≤ p.value k)
    (hshared_kind : ∀ h, τ h = c → t.live i h = some j → t.kind i h = .shared → stratOf h = s →
      (∃ w, Uniform2752.PhysSelect.kind mark fs (h q₀) = .shared s.val w) ∧
      t.fee (i + 1) h ≤ b₀ + 1 + prefCost h + tailCost h ∧
      prefCost h ≤ sharedPrefixBlocks s)
    (htail_fiber : ∀ d : T_pref,
      (𝔼 h : D → BitVec 256, if τ_pref h = d then
        (if τ h = c ∧ t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
         then blockRate BUDGET_SIGN ^ tailCost h * (t.live (i + 1) h).elim 1 p.value else 0)
        else 0) ≤
      Y_tail * (𝔼 h : D → BitVec 256, if τ_pref h = d then
        (if τ h = c ∧ ∃ w, Uniform2752.PhysSelect.kind mark fs (h q₀) = .shared s.val w
         then (1 : ℝ) else 0) else 0)) :
    (𝔼 h : D → BitVec 256, if τ h = c then
      (if t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
       then quote p t (i + 1) h else 0) else 0) ≤
    (blockRate BUDGET_SIGN ^ b₀ * u * sharedPrefixPrice s * Y_tail) *
      (𝔼 h : D → BitVec 256,
        if τ h = c ∧ ∃ w, Uniform2752.PhysSelect.kind mark fs (h q₀) = .shared s.val w
        then (1 : ℝ) else 0) := by
  let R := blockRate BUDGET_SIGN
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hu0 : 0 ≤ u := hR0.trans hu
  have hpref0 : 0 ≤ R ^ b₀ * u * sharedPrefixPrice s :=
    mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) (sharedPrefixPrice_nonneg s)
  have hpt :
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
         then quote p t (i + 1) h else 0) else 0) ≤
      (R ^ b₀ * u * sharedPrefixPrice s) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
          then R ^ tailCost h * (t.live (i + 1) h).elim 1 p.value else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun h _ => ?_
    by_cases hcond : τ h = c ∧ t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
    · obtain ⟨hc, hl, hk, hs⟩ := hcond
      obtain ⟨_, hfee, hpref⟩ := hshared_kind h hc hl hk hs
      simp only [if_pos hc, if_pos (And.intro hl (And.intro hk hs)),
        if_pos (And.intro hc (And.intro hl (And.intro hk hs)))]
      unfold quote spent
      have hsp : R ^ t.fee (i + 1) h ≤ (R ^ b₀ * u * sharedPrefixPrice s) * R ^ tailCost h := by
        calc
          R ^ t.fee (i + 1) h
              ≤ R ^ (b₀ + 1 + prefCost h + tailCost h) := pow_le_pow_right₀ hR1 hfee
          _ = R ^ b₀ * R * R ^ prefCost h * R ^ tailCost h := by
              rw [pow_add, pow_add, pow_add, pow_one]
          _ ≤ R ^ b₀ * u * sharedPrefixPrice s * R ^ tailCost h := by
              have h1 : R ^ b₀ * R ≤ R ^ b₀ * u :=
                mul_le_mul_of_nonneg_left hu (pow_nonneg hR0 _)
              have h2 : R ^ prefCost h ≤ sharedPrefixPrice s :=
                pow_le_pow_right₀ hR1 hpref
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul h1 h2 (pow_nonneg hR0 _) (mul_nonneg (pow_nonneg hR0 _) hu0))
                (pow_nonneg hR0 _)
      have hv : 0 ≤ (t.live (i + 1) h).elim 1 p.value := by
        cases t.live (i + 1) h with
        | none => exact zero_le_one
        | some k => exact hv0 k
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hsp hv
    · by_cases hc : τ h = c
      · have hnot : ¬ (t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s) :=
          fun h' => hcond ⟨hc, h'⟩
        simp only [if_pos hc, if_neg hnot, if_neg hcond, mul_zero, le_rfl]
      · simp only [if_neg hc, if_neg hcond, mul_zero, le_rfl]
  have hsum :
      (𝔼 h : D → BitVec 256,
        if τ h = c ∧ t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf h = s
        then R ^ tailCost h * (t.live (i + 1) h).elim 1 p.value else 0) ≤
      Y_tail * (𝔼 h : D → BitVec 256,
        if τ h = c ∧ ∃ w, Uniform2752.PhysSelect.kind mark fs (h q₀) = .shared s.val w
        then (1 : ℝ) else 0) := by
    rw [expect_partition τ_pref, expect_partition τ_pref, Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => htail_fiber d
  calc
    _ ≤ (R ^ b₀ * u * sharedPrefixPrice s) * _ := hpt
    _ ≤ (R ^ b₀ * u * sharedPrefixPrice s) * (Y_tail * _) :=
        mul_le_mul_of_nonneg_left hsum hpref0
    _ = (R ^ b₀ * u * sharedPrefixPrice s * Y_tail) * _ := by ring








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
    (hinv : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∀ h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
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
          (fiber_shared_le τ c (q₀ c) (hinv c ⟨h₀, hc₀, hl₀⟩) (mark c) (fs c) s.val) hcoef0)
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



theorem replay_of_unread {D : Finset Query} {T T_pref : Type} [Fintype T] [Fintype T_pref]
    (p : Sheet) (t : Trace (D → BitVec 256))
    (τ : ℕ → Level → (D → BitVec 256) → T)
    (q₀ : ℕ → Level → T → D) (b₀ : ℕ → Level → T → ℕ)
    (mark : ℕ → Level → T → Mark) (fs : ℕ → Level → T → History Place)
    (stratOf : ℕ → Level → (D → BitVec 256) → Fin 3)
    (τ_pref : ℕ → Level → T → Fin 3 → (D → BitVec 256) → T_pref)
    (prefCost tailCost : ℕ → Level → (D → BitVec 256) → ℕ)
    (u : ℝ) (s_aff u_aff z_max z_bar : ℕ → Level → Fin 3 → ℝ)
    (hu : blockRate BUDGET_SIGN ≤ u)
    (hv0 : ∀ k, 0 ≤ p.value k)
    (hs0 : ∀ i j s, 0 ≤ s_aff i j s) (hu_aff0 : ∀ i j s, 0 ≤ u_aff i j s)
    (hz_cap : ∀ i j s, z_max i j s ≤ (6 / 5 : ℝ) * z_bar i j s)
    (hY_nonneg : ∀ i j s, 0 ≤ s_aff i j s * z_max i j s + u_aff i j s)
    (hinv : ∀ i j c, (∃ h, τ i j h = c ∧ t.live i h = some j) →
      ∀ h a, τ i j h = c ↔ τ i j (Function.update h (q₀ i j c) a) = c)
    (hconst : ∀ i j c,
      (∃ h, τ i j h = c ∧ t.live i h = some j) → ∀ h, τ i j h = c → t.live i h = some j)
    (hlive : ∀ i j c h, τ i j h = c → t.live i h = some j →
      (fs i j c).length = j.val ∧ t.fee i h = b₀ i j c)
    (hshared_kind : ∀ i, i < 2^25 → ∀ j c s h,
      τ i j h = c → t.live i h = some j → t.kind i h = .shared → stratOf i j h = s →
      (∃ w, Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .shared s.val w) ∧
      t.fee (i + 1) h ≤ b₀ i j c + 1 + prefCost i j h + tailCost i j h ∧
      prefCost i j h ≤ sharedPrefixBlocks s)
    (htail_fiber : ∀ i, i < 2^25 → ∀ j c s d,
      (𝔼 h : D → BitVec 256, if τ_pref i j c s h = d then
        (if τ i j h = c ∧ t.live i h = some j ∧ t.kind i h = .shared ∧ stratOf i j h = s
         then blockRate BUDGET_SIGN ^ tailCost i j h * (t.live (i + 1) h).elim 1 p.value else 0)
        else 0) ≤
      (s_aff i j s * z_max i j s + u_aff i j s) *
        (𝔼 h : D → BitVec 256, if τ_pref i j c s h = d then
          (if τ i j h = c ∧
            ∃ w, Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .shared s.val w
           then (1 : ℝ) else 0) else 0))
    (hbound : ∀ i, i < 2^25 → ∀ j,
      u * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
        ∑ s : Fin 3, (mStrat s.val : ℝ) * (s_aff i j s * z_bar i j s + u_aff i j s) *
          sharedPrefixPrice s) ≤ p.shared j) :
    Replay p t := by
  intro i hi j
  exact shared_of_unread p t (τ i j) (q₀ i j) (b₀ i j) (mark i j) (fs i j) (stratOf i j)
    u sharedPrefixPrice (s_aff i j) (u_aff i j) (z_max i j) (z_bar i j)
    ((zero_le_one.trans (blockRate_one _)).trans hu)
    sharedPrefixPrice_nonneg (hs0 i j) (hu_aff0 i j) (hz_cap i j) (hY_nonneg i j)
    (hinv i j) (hconst i j) (hlive i j)
    (fun c s _ => hshared_s_of_prefix p t (τ i j) c (q₀ i j c) (b₀ i j c) (mark i j c) (fs i j c)
      (stratOf i j) s (τ_pref i j c s) (prefCost i j) (tailCost i j)
      u (s_aff i j s * z_max i j s + u_aff i j s) hu (hY_nonneg i j s) hv0
      (hshared_kind i hi j c s) (htail_fiber i hi j c s))
    (hbound i hi j)

end
end

section
open ShrincsGolf OracleComp Alias29.Contest
open scoped BigOperators
noncomputable section





def traceOfMsg {D : Finset Query} (t : Message → Trace (D → BitVec 256)) :
    Trace (Sample D) where
  fee i x := (t x.1).fee i x.2
  live i x := (t x.1).live i x.2
  kind i x := (t x.1).kind i x.2
  inner i j s := 𝔼 m : Message, (t m).inner i j s

theorem weight_traceOfMsg {D : Finset Query} (t : Message → Trace (D → BitVec 256))
    (i : ℕ) (j : Level) :
    weight (traceOfMsg t) i j = 𝔼 m : Message, weight (t m) i j := by
  unfold weight traceOfMsg
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem part_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (i : ℕ) (j : Level) (k : Kind) :
    part p (traceOfMsg t) i j k = 𝔼 m : Message, part p (t m) i j k := by
  unfold part traceOfMsg
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem stageLaws_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, StageLaws p (t m)) :
    StageLaws p (traceOfMsg t) where
  frozen i hi x hnone := (h x.1).frozen i hi x.2 hnone
  skip i hi j := by
    rw [part_traceOfMsg, weight_traceOfMsg, Finset.expect_mul]
    exact Finset.expect_le_expect fun m _ => (h m).skip i hi j
  ht0 i hi j := by
    change (𝔼 m : Message, (t m).inner i j 1) ≤
      p.gain 0 * (𝔼 m : Message, (t m).inner i j 0) + weight (traceOfMsg t) i j * p.loss 0 j
    rw [weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht0 i hi j
  ht1 i hi j := by
    change (𝔼 m : Message, (t m).inner i j 2) ≤
      p.gain 1 * (𝔼 m : Message, (t m).inner i j 1) + weight (traceOfMsg t) i j * p.loss 1 j
    rw [weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht1 i hi j
  ht2 i hi j := by
    change part p (traceOfMsg t) i j .fresh ≤
      p.gain 2 * (𝔼 m : Message, (t m).inner i j 2) + weight (traceOfMsg t) i j * p.loss 2 j
    rw [part_traceOfMsg, weight_traceOfMsg, Finset.mul_expect, Finset.expect_mul,
      ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun m _ => (h m).ht2 i hi j

theorem replay_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, Replay p (t m)) :
    Replay p (traceOfMsg t) := by
  intro i hi j
  rw [part_traceOfMsg, weight_traceOfMsg, Finset.expect_mul]
  exact Finset.expect_le_expect fun m _ => h m i hi j

theorem ownerCost_traceOfMsg {D : Finset Query} (p : Sheet)
    (t : Message → Trace (D → BitVec 256)) (h : ∀ m, OwnerCost p (t m)) :
    OwnerCost p (traceOfMsg t) := by
  intro i hi j
  change (𝔼 m : Message, (t m).inner i j 0) ≤ weight (traceOfMsg t) i j * p.owner j
  rw [weight_traceOfMsg, Finset.expect_mul]
  exact Finset.expect_le_expect fun m _ => h m i hi j







theorem sign_price_le_2_16 (s : Submission) (sk : SecretKey)
    (model : AverageSign (fun m => s.run .sign (sk, m))) :
    (𝔼 m, s.signPrice sk m) ≤ (2 : ℝ) ^ 16 := by
  have h := (s.signMoment_le_direct sk).trans model.direct
  rw [s.signMoment_adaptive sk, price_le_iff] at h
  exact h



theorem sign_price_of_msg_traces {A : Type} {s signer : Submission}
    {b : Keygen.Budget} {d : Keygen.Plan A} {sk : SecretKey} {D : Finset Query}
    (p : Sheet) (t : Message → Trace (D → BitVec 256))
    (path : Keygen.Local s b d sk) (fit : b.bound < CYCLE_LIMIT)
    (cover : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (key : s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER)
    (covers : ∀ m, footprint (liftM (signer.run .sign (sk, m)) : OracleComp World _) ⊆ D)
    (setup : SetupTrace signer sk d (traceOfMsg t))
    (laws : ∀ m, StageLaws p (t m))
    (replay : ∀ m, Replay p (t m))
    (owner : ∀ m, OwnerCost p (t m)) :
    (𝔼 m, signer.signPrice sk m) ≤ (2 : ℝ) ^ 16 :=
  sign_price_le_2_16 signer sk
    (average p (traceOfMsg t) path fit cover key covers setup
      (stageLaws_traceOfMsg p t laws)
      (replay_traceOfMsg p t replay)
      (ownerCost_traceOfMsg p t owner))

end
end

end Alias29.U2752.LogCap.Price
