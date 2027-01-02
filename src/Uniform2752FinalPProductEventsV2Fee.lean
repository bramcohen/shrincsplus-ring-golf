import Uniform2752QuietFeeMono
import Alias29BinMass
import Uniform2752FinalPCoreQuotaV2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-! ### Section 1: `Moment.fee` Convexity, Scaling, and Difference Monotonicity -/

theorem fee_nonneg {θ z : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z) :
    0 ≤ Moment.fee θ z := by
  rw [← Draw2754P.FeeShare.fee_at_zero hθ]
  exact Moment.fee_mono hθ le_rfl hz

theorem fee_scale_nonneg {c θ z : ℚ} (hc : 0 ≤ c) (_hθ : 0 ≤ θ) (_hz : 0 ≤ z) :
    Moment.fee (c * θ) (c * z) = c * Moment.fee θ z := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [Draw2754P.DiagLemmas.fee_zero (le_rfl : (0 : ℚ) ≤ 0)]
  · exact Draw2754P.FeeShare.fee_scale hpos

/-- Threshold convexity of `Moment.fee` for nonnegative thresholds `0 ≤ t₁, t₂`. -/
theorem fee_secant_nonneg {t₁ t₂ a b z : ℚ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hz : 0 ≤ z) :
    Moment.fee (a * t₁ + b * t₂) z ≤ a * Moment.fee t₁ z + b * Moment.fee t₂ z := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · rcases h₁.eq_or_lt with rfl | h₁_pos
      · rcases h₂.eq_or_lt with rfl | h₂_pos
        · simp only [mul_zero, add_zero, Draw2754P.DiagLemmas.fee_zero hz]
          exact le_of_eq (by
            calc z = (a + b) * z := by rw [hab, one_mul]
              _ = a * z + b * z := add_mul a b z)
        · rw [mul_zero, zero_add, Draw2754P.DiagLemmas.fee_zero hz]
          have hbt : 0 < b * t₂ := mul_pos hb_pos h₂_pos
          have hb_le1 : b ≤ 1 := by linarith
          have hcut_nn : 0 ≤ Moment.cut t₂ z := le_min hz (by linarith)
          have hcut_le : Moment.cut t₂ z ≤ z := min_le_left _ _
          have hy_le : b * Moment.cut t₂ z ≤ z :=
            (mul_le_mul_of_nonneg_left hcut_le hb).trans
              ((mul_le_mul_of_nonneg_right hb_le1 hz).trans_eq (one_mul z))
          have hopt := Moment.optimalAt hbt hy_le
          have hsq :
              (b * Moment.cut t₂ z) ^ 2 / (4 * (b * t₂)) =
                b * ((Moment.cut t₂ z) ^ 2 / (4 * t₂)) := by
            have hb_ne : b ≠ 0 := hb_pos.ne'
            have ht_ne : t₂ ≠ 0 := h₂_pos.ne'
            field_simp [hb_ne, ht_ne]
          have hfee2 : Moment.fee t₂ z =
              z - Moment.cut t₂ z + (Moment.cut t₂ z) ^ 2 / (4 * t₂) := rfl
          have hz_split : z = a * z + b * z := by
            calc z = (a + b) * z := by rw [hab, one_mul]
              _ = a * z + b * z := add_mul a b z
          rw [hsq] at hopt
          rw [hfee2]
          linarith
      · rcases h₂.eq_or_lt with rfl | h₂_pos
        · rw [mul_zero, add_zero, Draw2754P.DiagLemmas.fee_zero hz]
          have hat : 0 < a * t₁ := mul_pos ha_pos h₁_pos
          have ha_le1 : a ≤ 1 := by linarith
          have hcut_le : Moment.cut t₁ z ≤ z := min_le_left _ _
          have hy_le : a * Moment.cut t₁ z ≤ z :=
            (mul_le_mul_of_nonneg_left hcut_le ha).trans
              ((mul_le_mul_of_nonneg_right ha_le1 hz).trans_eq (one_mul z))
          have hopt := Moment.optimalAt hat hy_le
          have hsq :
              (a * Moment.cut t₁ z) ^ 2 / (4 * (a * t₁)) =
                a * ((Moment.cut t₁ z) ^ 2 / (4 * t₁)) := by
            have ha_ne : a ≠ 0 := ha_pos.ne'
            have ht_ne : t₁ ≠ 0 := h₁_pos.ne'
            field_simp [ha_ne, ht_ne]
          have hfee1 : Moment.fee t₁ z =
              z - Moment.cut t₁ z + (Moment.cut t₁ z) ^ 2 / (4 * t₁) := rfl
          have hz_split : z = a * z + b * z := by
            calc z = (a + b) * z := by rw [hab, one_mul]
              _ = a * z + b * z := add_mul a b z
          rw [hsq] at hopt
          rw [hfee1]
          linarith
        · exact Draw2754P.DiagLemmas.fee_secant h₁_pos h₂_pos ha hb hab hz

/-- Amount convexity of `Moment.fee` for `0 ≤ θ` and `0 ≤ z₁, z₂`. -/
theorem fee_z_secant {θ z₁ z₂ a b : ℚ} (hθ : 0 ≤ θ) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Moment.fee θ (a * z₁ + b * z₂) ≤ a * Moment.fee θ z₁ + b * Moment.fee θ z₂ := by
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · have hcomb : 0 ≤ a * z₁ + b * z₂ := add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
    rw [Draw2754P.DiagLemmas.fee_zero hcomb,
      Draw2754P.DiagLemmas.fee_zero hz₁,
      Draw2754P.DiagLemmas.fee_zero hz₂]
  · let th : Bool → ℚ
      | true => a * θ
      | false => b * θ
    let amt : Bool → ℚ
      | true => a * z₁
      | false => b * z₂
    have hsp := Draw2754P.DiagLemmas.fee_split (J := Bool) hθ_pos th amt
      (fun i => by cases i <;> dsimp only [th] <;> positivity)
      (fun i => by cases i <;> dsimp only [amt] <;> positivity)
      (by
        rw [Fintype.sum_bool]
        dsimp only [th]
        exact le_of_eq (by
          calc a * θ + b * θ = (a + b) * θ := (add_mul a b θ).symm
            _ = θ := by rw [hab, one_mul]))
    rw [Fintype.sum_bool, Fintype.sum_bool] at hsp
    dsimp only [th, amt] at hsp
    rw [fee_scale_nonneg ha hθ hz₁, fee_scale_nonneg hb hθ hz₂] at hsp
    exact hsp

theorem fee_diff_nonneg {θ' θ z : ℚ} (hθ' : 0 ≤ θ') (hle : θ' ≤ θ) (hz : 0 ≤ z) :
    0 ≤ Moment.fee θ' z - Moment.fee θ z :=
  sub_nonneg.mpr (Draw2754P.DiagLemmas.fee_antitone hθ' hle hz)

private theorem fee_sub_le_diff {θ x y : ℚ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Moment.fee θ y - Moment.fee θ x ≤ y - x := by
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · rw [Draw2754P.DiagLemmas.fee_zero (hx.trans hxy), Draw2754P.DiagLemmas.fee_zero hx]
  · let u₁ : ℚ := Moment.cut θ x
    let u₂ : ℚ := Moment.cut θ y
    have hu₁_nn : 0 ≤ u₁ := le_min hx (by linarith)
    have hu_le : u₁ ≤ u₂ := min_le_min_right (2 * θ) hxy
    have hu₁_cap : u₁ ≤ 2 * θ := min_le_right x (2 * θ)
    have hu₂_cap : u₂ ≤ 2 * θ := min_le_right y (2 * θ)
    have h4 : 0 < 4 * θ := by positivity
    have hdiff_u : (u₂ ^ 2 - u₁ ^ 2) / (4 * θ) ≤ u₂ - u₁ := by
      rw [div_le_iff₀ h4]
      have hfac : u₂ ^ 2 - u₁ ^ 2 = (u₂ - u₁) * (u₂ + u₁) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hf₁ : Moment.fee θ x = x - u₁ + u₁ ^ 2 / (4 * θ) := rfl
    have hf₂ : Moment.fee θ y = y - u₂ + u₂ ^ 2 / (4 * θ) := rfl
    have hq : u₂ ^ 2 / (4 * θ) - u₁ ^ 2 / (4 * θ) = (u₂ ^ 2 - u₁ ^ 2) / (4 * θ) := by ring
    rw [hf₁, hf₂]
    linarith

/-- For `0 ≤ θ' ≤ θ`, `z ↦ Moment.fee θ' z - Moment.fee θ z` is monotone on `z ≥ 0`. -/
theorem fee_diff_mono {θ' θ z₁ z₂ : ℚ} (hθ' : 0 ≤ θ') (hle : θ' ≤ θ)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) :
    Moment.fee θ' z₁ - Moment.fee θ z₁ ≤ Moment.fee θ' z₂ - Moment.fee θ z₂ := by
  rcases hθ'.eq_or_lt with rfl | hθ'_pos
  · rw [Draw2754P.DiagLemmas.fee_zero hz₁, Draw2754P.DiagLemmas.fee_zero (hz₁.trans hz)]
    have h := fee_sub_le_diff hle hz₁ hz
    linarith
  · have hθ_pos : 0 < θ := hθ'_pos.trans_le hle
    let m₁ : ℚ := min z₂ (max z₁ (2 * θ'))
    let m₂ : ℚ := min z₂ (max z₁ (2 * θ))
    have hmax_le : max z₁ (2 * θ') ≤ max z₁ (2 * θ) :=
      max_le (le_max_left _ _) ((by linarith : 2 * θ' ≤ 2 * θ).trans (le_max_right _ _))
    have hm₁_lo : z₁ ≤ m₁ := le_min hz (le_max_left _ _)
    have hm₁_m₂ : m₁ ≤ m₂ := min_le_min_left z₂ hmax_le
    have hm₂_hi : m₂ ≤ z₂ := min_le_left _ _
    have hseg1 : Moment.fee θ m₁ - Moment.fee θ z₁ ≤
        Moment.fee θ' m₁ - Moment.fee θ' z₁ := by
      rcases hm₁_lo.eq_or_lt with heq | hlt
      · rw [← heq, sub_self, sub_self]
      · have hz₁_lt : z₁ < 2 * θ' := by
          by_contra hge
          have hge' : 2 * θ' ≤ z₁ := le_of_not_gt hge
          have : m₁ = z₁ := by
            dsimp only [m₁]
            rw [max_eq_left hge', min_eq_right hz]
          linarith
        have hm₁_le : m₁ ≤ 2 * θ' := by
          dsimp only [m₁]
          rw [max_eq_right hz₁_lt.le]
          exact min_le_right _ _
        have hc1 : Moment.cut θ' z₁ = z₁ := min_eq_left hz₁_lt.le
        have hc2 : Moment.cut θ' m₁ = m₁ := min_eq_left hm₁_le
        have hc3 : Moment.cut θ z₁ = z₁ := min_eq_left (hz₁_lt.le.trans (by linarith))
        have hc4 : Moment.cut θ m₁ = m₁ := min_eq_left (hm₁_le.trans (by linarith))
        have hsq : 0 ≤ m₁ ^ 2 - z₁ ^ 2 := by
          have : m₁ ^ 2 - z₁ ^ 2 = (m₁ - z₁) * (m₁ + z₁) := by ring
          rw [this]
          exact mul_nonneg (by linarith) (by linarith)
        have hdiv : (m₁ ^ 2 - z₁ ^ 2) / (4 * θ) ≤ (m₁ ^ 2 - z₁ ^ 2) / (4 * θ') :=
          div_le_div_of_nonneg_left hsq (by positivity) (by linarith)
        unfold Moment.fee
        rw [hc1, hc2, hc3, hc4]
        have hq1 : m₁ ^ 2 / (4 * θ) - z₁ ^ 2 / (4 * θ) = (m₁ ^ 2 - z₁ ^ 2) / (4 * θ) := by ring
        have hq2 : m₁ ^ 2 / (4 * θ') - z₁ ^ 2 / (4 * θ') = (m₁ ^ 2 - z₁ ^ 2) / (4 * θ') := by ring
        linarith
    have hseg2 : Moment.fee θ m₂ - Moment.fee θ m₁ ≤
        Moment.fee θ' m₂ - Moment.fee θ' m₁ := by
      rcases hm₁_m₂.eq_or_lt with heq | hlt
      · rw [← heq, sub_self, sub_self]
      · have hm₁_ge : 2 * θ' ≤ m₁ := by
          have hlt2 : m₁ < max z₁ (2 * θ) := lt_of_lt_of_le hlt (min_le_right _ _)
          have hne : m₁ ≠ z₂ := by
            intro e
            have : m₂ ≤ z₂ := hm₂_hi
            linarith
          have heq_max : m₁ = max z₁ (2 * θ') := by
            dsimp only [m₁]
            rcases le_total z₂ (max z₁ (2 * θ')) with hle_z | hge_z
            · exact (hne (min_eq_left hle_z)).elim
            · exact min_eq_right hge_z
          rw [heq_max]
          exact le_max_right _ _
        have hc1 : Moment.cut θ' m₁ = 2 * θ' := min_eq_right hm₁_ge
        have hc2 : Moment.cut θ' m₂ = 2 * θ' := min_eq_right (hm₁_ge.trans hm₁_m₂)
        have hlin : Moment.fee θ' m₂ - Moment.fee θ' m₁ = m₂ - m₁ := by
          unfold Moment.fee
          rw [hc1, hc2]
          ring
        rw [hlin]
        exact fee_sub_le_diff hθ_pos.le (hz₁.trans hm₁_lo) hm₁_m₂
    have hseg3 : Moment.fee θ z₂ - Moment.fee θ m₂ ≤
        Moment.fee θ' z₂ - Moment.fee θ' m₂ := by
      rcases hm₂_hi.eq_or_lt with heq | hlt
      · rw [← heq, sub_self, sub_self]
      · have hm₂_ge : 2 * θ ≤ m₂ := by
          have heq_max : m₂ = max z₁ (2 * θ) := by
            dsimp only [m₂]
            rcases le_total z₂ (max z₁ (2 * θ)) with hle_z | hge_z
            · have hm₂_eq : m₂ = z₂ := min_eq_left hle_z
              linarith
            · exact min_eq_right hge_z
          rw [heq_max]
          exact le_max_right _ _
        have hc1 : Moment.cut θ m₂ = 2 * θ := min_eq_right hm₂_ge
        have hc2 : Moment.cut θ z₂ = 2 * θ := min_eq_right (hm₂_ge.trans hm₂_hi)
        have hc3 : Moment.cut θ' m₂ = 2 * θ' := min_eq_right ((by linarith : 2 * θ' ≤ 2 * θ).trans hm₂_ge)
        have hc4 : Moment.cut θ' z₂ = 2 * θ' :=
          min_eq_right ((by linarith : 2 * θ' ≤ 2 * θ).trans (hm₂_ge.trans hm₂_hi))
        unfold Moment.fee
        rw [hc1, hc2, hc3, hc4]
        linarith
    linarith

/-- Secant split of `α ∈ [2^s, 2^(s + 1)]` between adjacent powers of two. -/
theorem fee_dyadic_secant {θ z α : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z)
    (s : ℤ) (hlo : (2 : ℚ) ^ s ≤ α) (hhi : α ≤ (2 : ℚ) ^ (s + 1)) :
    let wLo := 2 - α / (2 : ℚ) ^ s
    let wHi := α / (2 : ℚ) ^ s - 1
    0 ≤ wLo ∧ 0 ≤ wHi ∧ wLo + wHi = 1 ∧
      wLo * (2 : ℚ) ^ s + wHi * (2 : ℚ) ^ (s + 1) = α ∧
      Moment.fee (α * θ) z ≤
        wLo * Moment.fee ((2 : ℚ) ^ s * θ) z +
          wHi * Moment.fee ((2 : ℚ) ^ (s + 1) * θ) z := by
  have hp : (0 : ℚ) < (2 : ℚ) ^ s := zpow_pos (by norm_num) s
  have hp1 : (2 : ℚ) ^ (s + 1) = 2 * (2 : ℚ) ^ s := by
    rw [zpow_add₀ (by norm_num), zpow_one]
    ring
  have hdiv_lo : 1 ≤ α / (2 : ℚ) ^ s := (one_le_div hp).mpr hlo
  have hdiv_hi : α / (2 : ℚ) ^ s ≤ 2 := by
    rw [div_le_iff₀ hp, ← hp1]
    exact hhi
  let wLo : ℚ := 2 - α / (2 : ℚ) ^ s
  let wHi : ℚ := α / (2 : ℚ) ^ s - 1
  have hwLo : 0 ≤ wLo := by dsimp only [wLo]; linarith
  have hwHi : 0 ≤ wHi := by dsimp only [wHi]; linarith
  have hsum : wLo + wHi = 1 := by dsimp only [wLo, wHi]; ring
  have hmean : wLo * (2 : ℚ) ^ s + wHi * (2 : ℚ) ^ (s + 1) = α := by
    dsimp only [wLo, wHi]
    rw [hp1]
    have hne : (2 : ℚ) ^ s ≠ 0 := hp.ne'
    field_simp [hne]
    ring
  refine ⟨hwLo, hwHi, hsum, hmean, ?_⟩
  have harg : α * θ = wLo * ((2 : ℚ) ^ s * θ) + wHi * ((2 : ℚ) ^ (s + 1) * θ) := by
    rw [← hmean]
    ring
  rw [harg]
  exact fee_secant_nonneg
    (mul_nonneg hp.le hθ)
    (mul_nonneg (zpow_nonneg (by norm_num) _) hθ)
    hwLo hwHi hsum hz

/-! ### Section 2: Dyadic Rank-Bin Splitting (`tentFee`, `binFee`, `binSum_eq`) and `sigma0` Split -/

theorem feeGrid {θ z x : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z)
    (hx_lo : (1 : ℚ) / 2 ≤ x) (hx_hi : x ≤ 1) :
    Moment.fee θ (z * x) ≤
      (2 * x - 1) * Moment.fee θ z + (2 - 2 * x) * Moment.fee θ (z / 2) := by
  have ha : 0 ≤ 2 * x - 1 := by linarith
  have hb : 0 ≤ 2 - 2 * x := by linarith
  have hab : (2 * x - 1) + (2 - 2 * x) = 1 := by ring
  have hzx : z * x = (2 * x - 1) * z + (2 - 2 * x) * (z / 2) := by ring
  rw [hzx]
  exact fee_z_secant hθ hz (div_nonneg hz (by norm_num)) ha hb hab

theorem tentFee (n : ℕ) {θ z x : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z)
    (hl : 1 ≤ x * (2 : ℚ) ^ n) (hu : x ≤ 1) :
    Moment.fee θ (z * x) ≤
      ∑ i ∈ Finset.range (n + 1),
        Short2755.Primary.RootGame.Alias29.tent x i * Moment.fee θ (z / (2 : ℚ) ^ i) := by
  induction n generalizing z x with
  | zero =>
      simp only [pow_zero, mul_one] at hl
      rw [le_antisymm hu hl]
      norm_num [Short2755.Primary.RootGame.Alias29.tent]
  | succ n ih =>
      by_cases h : (1 : ℚ) / 2 ≤ x
      · rw [Short2755.Primary.RootGame.Alias29.highTent n x h hu,
          pow_zero, pow_one, div_one]
        exact feeGrid hθ hz h hu
      · have g : x ≤ 1 / 2 := le_of_not_ge h
        have ha := ih (z := z / 2) (x := 2 * x)
          (div_nonneg hz (by norm_num))
          (by convert hl using 1; ring)
          (by linarith)
        have z0 : Short2755.Primary.RootGame.Alias29.tent x 0 = 0 := by
          simp [Short2755.Primary.RootGame.Alias29.tent,
            max_eq_left (by linarith : 2 * x - 1 ≤ 0)]
        rw [Finset.sum_range_succ', z0, zero_mul, add_zero]
        rw [show z * x = (z / 2) * (2 * x) by ring]
        simp_rw [Short2755.Primary.RootGame.Alias29.advanceTent x g,
          pow_succ', div_mul_eq_div_div]
        exact ha

/-- Equation (2) / (4) dyadic rank-bin decomposition of `Moment.fee`. -/
theorem binFee {N F : ℕ} (hN : 0 < N) (hcap : N ≤ 2048) (hF : F ≤ N)
    {θ z : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z) :
    Moment.fee θ (z * ((F : ℚ) / (N : ℚ))) ≤
      ∑ b ∈ Finset.range 12,
        ((Short2755.Primary.RootGame.Alias29.bin N F b : ℚ) / ((N : ℚ) * 2048)) *
          Moment.fee ((2 : ℚ) ^ b * θ) z := by
  by_cases hF0 : F = 0
  · subst hF0
    have hz_bin : ∀ b : ℕ, Short2755.Primary.RootGame.Alias29.bin N 0 b = 0 :=
      fun b => by simp [Short2755.Primary.RootGame.Alias29.bin]
    simp [hz_bin, Draw2754P.FeeShare.fee_at_zero hθ]
  · have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    have hlo : 1 ≤ ((F : ℚ) / (N : ℚ)) * (2 : ℚ) ^ 11 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNq, one_mul]
      have : N ≤ F * 2 ^ 11 := by norm_num; omega
      exact_mod_cast this
    have hhi : (F : ℚ) / (N : ℚ) ≤ 1 :=
      (div_le_one hNq).mpr (Nat.cast_le.mpr hF)
    refine (tentFee 11 hθ hz hlo hhi).trans_eq ?_
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb11 : b ≤ 11 := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    rw [Short2755.Primary.RootGame.Alias29.binEq N F b hN hb11]
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
    have hsc := Draw2754P.FeeShare.fee_scale
      (c := (2 : ℚ) ^ b) (b := θ) (x := z / (2 : ℚ) ^ b) hpow_pos
    rw [mul_div_cancel₀ z hpow_pos.ne'] at hsc
    rw [hsc]
    have hne : (2 : ℚ) ^ b ≠ 0 := hpow_pos.ne'
    field_simp [hne]

/-- Exact linear weight sum `∑_{b < 12} bin N F b / (N * 2048) = F / N`. -/
theorem binSum_eq {N F : ℕ} (hN : 0 < N) (hcap : N ≤ 2048) (hF : F ≤ N) :
    (∑ b ∈ Finset.range 12,
      (Short2755.Primary.RootGame.Alias29.bin N F b : ℚ) / ((N : ℚ) * 2048)) =
    (F : ℚ) / (N : ℚ) := by
  by_cases hF0 : F = 0
  · subst hF0
    have hz_bin : ∀ b : ℕ, Short2755.Primary.RootGame.Alias29.bin N 0 b = 0 :=
      fun b => by simp [Short2755.Primary.RootGame.Alias29.bin]
    simp [hz_bin]
  · have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    have hlo : 1 ≤ ((F : ℚ) / (N : ℚ)) * (2 : ℚ) ^ 11 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNq, one_mul]
      have : N ≤ F * 2 ^ 11 := by norm_num; omega
      exact_mod_cast this
    have hhi : (F : ℚ) / (N : ℚ) ≤ 1 :=
      (div_le_one hNq).mpr (Nat.cast_le.mpr hF)
    rw [Finset.sum_congr rfl fun b hb =>
      Short2755.Primary.RootGame.Alias29.binEq N F b hN
        (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]
    exact (Short2755.Primary.RootGame.Alias29.tentLaw 11 ((F : ℚ) / (N : ℚ)) hlo hhi).2

/-- Base dyadic exponent `s ∈ {-4, -2, -1, 0}` for `Reentry.sigma0 i` (`1 ≤ i ≤ 8`). -/
def sigmaShift (i : ℕ) : ℤ :=
  if i = 1 then -4
  else if i = 2 then 0
  else if i ≤ 4 then -1
  else -2

def sigmaLoWt (i : ℕ) : ℚ :=
  2 - Reentry.sigma0 i / (2 : ℚ) ^ sigmaShift i

def sigmaHiWt (i : ℕ) : ℚ :=
  Reentry.sigma0 i / (2 : ℚ) ^ sigmaShift i - 1

theorem sigma0_dyadic_bounds {i : ℕ} (hi1 : 1 ≤ i) (hi8 : i ≤ 8) :
    (2 : ℚ) ^ sigmaShift i ≤ Reentry.sigma0 i ∧
      Reentry.sigma0 i ≤ (2 : ℚ) ^ (sigmaShift i + 1) := by
  interval_cases i <;> unfold sigmaShift Reentry.sigma0 <;> norm_num

theorem fee_sigma0_split {i : ℕ} (hi1 : 1 ≤ i) (hi8 : i ≤ 8)
    {θ z : ℚ} (hθ : 0 ≤ θ) (hz : 0 ≤ z) :
    0 ≤ sigmaLoWt i ∧ 0 ≤ sigmaHiWt i ∧ sigmaLoWt i + sigmaHiWt i = 1 ∧
      sigmaLoWt i * (2 : ℚ) ^ sigmaShift i +
        sigmaHiWt i * (2 : ℚ) ^ (sigmaShift i + 1) = Reentry.sigma0 i ∧
      Moment.fee (Reentry.sigma0 i * θ) z ≤
        sigmaLoWt i * Moment.fee ((2 : ℚ) ^ sigmaShift i * θ) z +
          sigmaHiWt i * Moment.fee ((2 : ℚ) ^ (sigmaShift i + 1) * θ) z := by
  obtain ⟨hlo, hhi⟩ := sigma0_dyadic_bounds hi1 hi8
  exact fee_dyadic_secant hθ hz (sigmaShift i) hlo hhi


end
end Uniform2754.ChainDetailed.Product
