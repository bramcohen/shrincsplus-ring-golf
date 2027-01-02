import Uniform2752FinalPProductRouteV2
import Uniform2752FinalPProductCellCommonV2
import Uniform2752QuietFeeMono
import Uniform2754SmallSelect
import Alias29BinMass

/-!
Statement and proofs; built by the lead before landing.

Statement first. Analytic fee splitting, dyadic rank-bin and `sigma0` mixtures, lane-clamp
threshold bounds, summation-by-parts prefix domination, unconditional lane antitonicity of
`CstPhysV2`, and older-count `w` chord convexity of `CstPhysV2` for `exactOffersOf`:
* `fee_nonneg`, `fee_scale_nonneg`, `fee_secant_nonneg`, `fee_z_secant`, `fee_diff_mono`,
  and `fee_dyadic_secant`: complete `Moment.fee` convexity, homogeneity, and difference
  monotonicity toolkit on nonnegative thresholds and amounts;
* `tentFee`, `binFee`, and `binSum_eq`: dyadic rank-bin decomposition of
  `Moment.fee θ (z * (F / N))` with `Alias29.bin N F b` (`0 < N ≤ 2048`, `F ≤ N`) and exact
  linear weight sum `∑_{b < 12} bin N F b / (N * 2048) = F / N`;
* `sigmaShift`, `sigmaLoWt`, `sigmaHiWt`, and `fee_sigma0_split`: adjacent power-of-two
  mixture of `Reentry.sigma0 i` on `1 ≤ i ≤ 8`;
* `cl_step_mono`, `cl_cl_le`, `laneTheta_mono_lane`, and
  `laneTheta_cl_le`: lane-clamp monotonicity and `laneTheta q k_end (cl r d) ≤ 2^d * laneTheta q k_end r`;
* `OffersNonneg`, `exactOffersOf_nonneg`, `cstPhysV2_nonneg_all`, `cstPhysV2_anti_all`,
  `sum_mul_eq_sum_prefix`, and `sum_antitone_le_of_prefix_le`: unconditional nonnegativity and
  `AntiLane` for `CstPhysV2`, plus prefix-sum domination on antitone lane vectors;
* `evalSelList_selectionNum_div` and `cstPhysV2_older_chord`: exact adjoint equivalence between
  `CellCommon.selectionNum` and `Uniform2754.Small.many`, proving older-count `w` chord
  interpolation on `4 ≤ j ≤ 10`, `r ≤ 48`, `w ≤ W ≤ q - k' - x - y - h`.
Namespace `Uniform2754.ChainDetailed.Product`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators NNRat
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

/-! ### Section 3: Lane-Clamp Inequalities and `laneTheta` / `blockThetaV2` Properties -/

theorem cl_step_mono (r : ℕ) (d : ℤ) : cl r d ≤ cl (r + 1) d := by
  by_cases hr : r = 0
  · subst hr
    rw [cl_zero]
    exact Nat.zero_le _
  · have heq : cl (r + 1) d = cl r (d + 1) := by
      unfold cl
      rw [if_neg (Nat.succ_ne_zero r), if_neg hr]
      have hcast : ((r + 1 : ℕ) : ℤ) + d = (r : ℤ) + (d + 1) := by push_cast; ring
      rw [hcast]
    rw [heq]
    exact cl_mono r (by omega)

theorem cl_cl_le (r v : ℕ) (h : ℤ) : cl (cl r (v : ℤ)) h ≤ cl r ((v : ℤ) + h) := by
  unfold cl
  split_ifs <;> omega

theorem laneTheta_mono_lane (q k_end : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    laneTheta q k_end r₁ ≤ laneTheta q k_end r₂ := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
    rw [h0]
    exact laneTheta_nonneg q k_end r₂
  · have hr₂ : r₂ ≠ 0 := by omega
    by_cases hk0 : k_end = 0
    · subst hk0
      unfold laneTheta
      rw [if_pos (Or.inr rfl), if_pos (Or.inr rfl)]
    · unfold laneTheta
      rw [if_neg (by tauto), if_neg (by tauto)]
      have hw : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
      have hU : 0 ≤ Load.unitCap 0 := Load.capPos 0
      have hbase : 0 ≤ (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
          ((k_end : ℚ) / (q : ℚ)) := by positivity
      have hpow : (2 : ℚ) ^ r₁ ≤ (2 : ℚ) ^ r₂ :=
        pow_le_pow_right₀ (by norm_num) h
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hbase) (by norm_num)

/-- Clamping the lane shift at `[0, 48]` never exceeds the unclipped `2^d`-scaled threshold. -/
theorem laneTheta_cl_le (q k_end r : ℕ) (d : ℤ) :
    laneTheta q k_end (cl r d) ≤ (2 : ℚ) ^ d * laneTheta q k_end r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [cl_zero]
    have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
    rw [h0, mul_zero]
  · by_cases hk0 : k_end = 0
    · subst hk0
      have h0 : ∀ r', laneTheta q 0 r' = 0 := fun r' => by
        unfold laneTheta; exact if_pos (Or.inr rfl)
      rw [h0, h0, mul_zero]
    · by_cases hcl0 : cl r d = 0
      · rw [hcl0]
        have h0 : laneTheta q k_end 0 = 0 := by unfold laneTheta; exact if_pos (Or.inl rfl)
        rw [h0]
        exact mul_nonneg (zpow_nonneg (by norm_num) d) (laneTheta_nonneg q k_end r)
      · have hcl_le : ((cl r d : ℕ) : ℤ) ≤ (r : ℤ) + d := by
          unfold cl at hcl0 ⊢
          rw [if_neg hr0] at hcl0 ⊢
          omega
        have hzpow : (2 : ℚ) ^ (cl r d) ≤ (2 : ℚ) ^ d * (2 : ℚ) ^ r := by
          have h1 : (2 : ℚ) ^ ((cl r d : ℕ) : ℤ) ≤ (2 : ℚ) ^ ((r : ℤ) + d) :=
            zpow_le_zpow_right₀ (by norm_num) hcl_le
          rw [zpow_natCast] at h1
          rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm ((2 : ℚ) ^ r)] at h1
          exact h1
        unfold laneTheta
        rw [if_neg (by tauto), if_neg (by tauto)]
        have hw : (0 : ℚ) ≤ Moment.width := by unfold Moment.width; norm_num
        have hU : 0 ≤ Load.unitCap 0 := Load.capPos 0
        have hbase : 0 ≤ (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
            ((k_end : ℚ) / (q : ℚ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hzpow hbase
        have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℚ) ≤ (2 : ℚ) ^ 16)
        refine hdiv.trans (le_of_eq ?_)
        ring

theorem stageFactor_nonneg (k : Fin 3) {q : ℕ} (a : Fin q → Reentry.Core k)
    (v : Word44) (j : ℕ) :
    0 ≤ Reentry.stageFactor k a v j := by
  unfold Reentry.stageFactor
  dsimp only
  split_ifs
  · exact mul_nonneg (sigma0_nonneg_root _) (chiQuota_nonneg _ _)
  · exact chiQuota_nonneg _ _
  · norm_num

theorem blockThetaV2_nonneg (k : Fin 3) (q : ℕ) (a : Fin q → Reentry.Core k)
    (v : Word44) (j r : ℕ) :
    0 ≤ blockThetaV2 k q a v j r := by
  unfold blockThetaV2
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg
      (mul_nonneg (laneTheta_nonneg q _ r) (zpow_nonneg (by norm_num) _))
      (stageFactor_nonneg k a v j)

theorem blockThetaV2_mono_lane (k : Fin 3) (q : ℕ) (a : Fin q → Reentry.Core k)
    (v : Word44) (j : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    blockThetaV2 k q a v j r₁ ≤ blockThetaV2 k q a v j r₂ := by
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    have h0 : blockThetaV2 k q a v j 0 = 0 := by
      unfold blockThetaV2; exact if_pos (Or.inl rfl)
    rw [h0]
    exact blockThetaV2_nonneg k q a v j r₂
  · have hr₂ : r₂ ≠ 0 := by omega
    unfold blockThetaV2
    dsimp only
    by_cases hf : Reentry.fullFrom (Reentry.routeOf k ∘ a) (Contacts.fromRoute v) j
    · rw [if_neg (by tauto), if_neg (by tauto)]
      have hfac : 0 ≤ ((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
          Reentry.stageFactor k a v j :=
        mul_nonneg (zpow_nonneg (by norm_num) _) (stageFactor_nonneg k a v j)
      have hl := laneTheta_mono_lane q
        ((Reentry.paths (Reentry.routeOf k ∘ a)).count ((Contacts.fromRoute v).cursor 44)) h
      calc
        laneTheta q _ r₁ * (2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ)) *
            Reentry.stageFactor k a v j
          = laneTheta q _ r₁ * (((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
              Reentry.stageFactor k a v j) := by ring
        _ ≤ laneTheta q _ r₂ * (((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
              Reentry.stageFactor k a v j) := mul_le_mul_of_nonneg_right hl hfac
        _ = laneTheta q _ r₂ * (2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ)) *
              Reentry.stageFactor k a v j := by ring
    · rw [if_pos (Or.inr hf), if_pos (Or.inr hf)]

/-! ### Section 4: Unconditional Nonnegativity, `AntiLane` of `CstPhysV2`, and Prefix Summation -/

/-- State-unconditional nonnegativity of exact offers (satisfied by `exactOffersOf` and `Oe6_16`). -/
def OffersNonneg (Oe : ExactOffers) : Prop :=
  ∀ j, j < 11 → ∀ s : Mix.State,
    0 ≤ Oe.exactPayment j s ∧
      ∀ it ∈ Oe.exactItems j s, 0 ≤ it.wt ∧ ∀ p ∈ it.succ, ∀ ν, 0 ≤ p.2 ν

theorem exactOffersOf_nonneg (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ)
    (quota : ℕ → List (ℕ × ℕ × ℕ)) (eBank : CellCommon.EdgeBank) :
    OffersNonneg (CellCommon.exactOffersOf q u rad quota eBank) := by
  intro j _ s
  refine ⟨?_, ?_⟩
  · unfold CellCommon.exactOffersOf
    dsimp only
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro it hit
    unfold CellCommon.exactOffersOf at hit
    dsimp only at hit
    obtain ⟨tm, _, rfl⟩ := List.mem_map.mp hit
    refine ⟨?_, ?_⟩
    · unfold CellCommon.mkExactItemOf
      dsimp only
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro p hp ν
      unfold CellCommon.mkExactItemOf at hp
      dsimp only at hp
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      exact CellCommon.edgeVec_nonneg e ν

theorem cstPhysV2_nonneg_all (k : Fin 3) (q : ℕ) (Oe : ExactOffers)
    (hnn : OffersNonneg Oe) :
    ∀ (j : ℕ) (s : Mix.State) (r : ℕ), 0 ≤ CstPhysV2 k q Oe j s r := by
  have haux : ∀ m j, j + m = 11 → ∀ (s : Mix.State) (r : ℕ), 0 ≤ CstPhysV2 k q Oe j s r := by
    intro m
    induction m with
    | zero =>
        intro j hj s r
        have hj11 : j = 11 := by omega
        subst hj11
        rw [CstPhysV2_eleven]
        exact rawCstPhysV2_nonneg k q 11 s r
    | succ m ih =>
        intro j hj s r
        have hj11 : j < 11 := by omega
        by_cases hr : r ≤ 48
        · have hstep := CstPhysV2_step k q Oe hj11 s hr
          obtain ⟨hpay, hit⟩ := hnn j hj11 s
          have hnext := ih (j + 1) (by omega)
          have hS : 0 ≤ stepSum (CstPhysV2 k q Oe) (j + 1) r
              (Oe.exactPayment j s) (Oe.exactItems j s) := by
            unfold stepSum
            refine add_nonneg hpay (List.sum_nonneg ?_)
            intro x hx
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            obtain ⟨hw, hsucc⟩ := hit a ha
            unfold Item.value
            exact mul_nonneg hw (value_nonneg (j + 1) r a hw hsucc
              (fun pp _ r' _ => hnext pp.1 r'))
          rw [← hstep] at hS
          exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℚ) < 2 ^ 68)).mp hS
        · unfold CstPhysV2
          split_ifs with h11
          · obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
            rw [hrem]
            unfold cstPhysV2Aux
            simp [hr]
          · exact le_rfl
  intro j s r
  by_cases hj : j ≤ 11
  · exact haux (11 - j) j (by omega) s r
  · unfold CstPhysV2
    rw [if_neg hj]

theorem suffixScoreAtV2_anti_lane (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    suffixScoreAtV2 k a v j r₂ ≤ suffixScoreAtV2 k a v j r₁ := by
  let p := Reentry.routeOf k ∘ a
  have hth0 : 0 ≤ blockThetaV2 k q a v j r₁ := blockThetaV2_nonneg k q a v j r₁
  have hth_le : blockThetaV2 k q a v j r₁ ≤ blockThetaV2 k q a v j r₂ :=
    blockThetaV2_mono_lane k q a v j h
  change (suffixScoreAtV2 k a v j r₂ : ℚ) ≤ (suffixScoreAtV2 k a v j r₁ : ℚ)
  unfold suffixScoreAtV2
  dsimp only
  refine max_le (le_max_left 0 _) (le_trans ?_ (le_max_right 0 _))
  unfold Reentry.avg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ys _ => ?_) (Nat.cast_nonneg _)
  unfold Short2755.Primary.RateAudit.Law.ev
  refine Finset.sum_le_sum fun c _ => ?_
  dsimp only
  have hamt_nn : 0 ≤ suffixMass k a v j ys * (Reentry.guardData p).g v c :=
    mul_nonneg (Lanes.massPos _) ((Reentry.guardData p).obs v c)
  exact mul_le_mul_of_nonneg_left
    (Draw2754P.DiagLemmas.fee_antitone hth0 hth_le hamt_nn)
    ((Reentry.guardLaw (Fin q)).pos c)

theorem rawCstPhysV2_anti_lane (k : Fin 3) (q j : ℕ) (s : Mix.State)
    {r : ℕ} (hr : r < 48) :
    rawCstPhysV2 k q j s (r + 1) ≤ rawCstPhysV2 k q j s r := by
  unfold rawCstPhysV2
  by_cases hj : j ≤ 11
  · have hr1 : r + 1 ≤ 48 := by omega
    have hr0 : r ≤ 48 := by omega
    rw [if_pos ⟨hj, hr1⟩, if_pos ⟨hj, hr0⟩]
    dsimp only
    let W := (univ : Finset (WitnessV2 k q j)).filter (validWitnessV2 k q j s)
    let term (r' : ℕ) (w : WitnessV2 k q j) : ℚ≥0 :=
      (rhoNN ^ witnessNPend w) *
        (∑ a ∈ witnessSupport k w, suffixScoreAtV2 k a (Reentry.coreWord k w.1) j r') /
        witnessDen k w
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine NNRat.coe_le_coe.mpr (Finset.sup_le fun w hw => ?_)
    have hle_w : term (r + 1) w ≤ term r w := by
      refine NNRat.coe_le_coe.mp ?_
      dsimp only [term]
      push_cast
      refine div_le_div_of_nonneg_right ?_ (NNRat.coe_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (NNRat.coe_nonneg _) _)
      exact Finset.sum_le_sum fun a _ =>
        NNRat.coe_le_coe.mpr
          (suffixScoreAtV2_anti_lane k a (Reentry.coreWord k w.1) j (Nat.le_succ r))
    exact hle_w.trans (Finset.le_sup (f := term r) hw)
  · rw [if_neg (by tauto), if_neg (by tauto)]

/-- Unconditional `AntiLane` for `CstPhysV2 k q Oe` whenever `OffersNonneg Oe`. -/
theorem cstPhysV2_anti_all (k : Fin 3) (q : ℕ) (Oe : ExactOffers)
    (hnn : OffersNonneg Oe) :
    AntiLane (CstPhysV2 k q Oe) := by
  have haux : ∀ m j, j + m = 11 → ∀ (s : Mix.State) {r : ℕ}, r < 48 →
      CstPhysV2 k q Oe j s (r + 1) ≤ CstPhysV2 k q Oe j s r := by
    intro m
    induction m with
    | zero =>
        intro j hj s r hr
        have hj11 : j = 11 := by omega
        subst hj11
        rw [CstPhysV2_eleven, CstPhysV2_eleven]
        exact rawCstPhysV2_anti_lane k q 11 s hr
    | succ m ih =>
        intro j hj s r hr
        have hj11 : j < 11 := by omega
        have hr0 : r ≤ 48 := by omega
        have hr1 : r + 1 ≤ 48 := by omega
        have hstep0 := CstPhysV2_step k q Oe hj11 s hr0
        have hstep1 := CstPhysV2_step k q Oe hj11 s hr1
        obtain ⟨_, hit⟩ := hnn j hj11 s
        have hnext_le : ∀ (s' : Mix.State) {a b : ℕ}, a ≤ b → b ≤ 48 →
            CstPhysV2 k q Oe (j + 1) s' b ≤ CstPhysV2 k q Oe (j + 1) s' a := by
          intro s' a b hab hb48
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ n _ ihn =>
              exact (ih (j + 1) (by omega) s' (by omega)).trans (ihn (by omega))
        have hS :
            stepSum (CstPhysV2 k q Oe) (j + 1) (r + 1)
              (Oe.exactPayment j s) (Oe.exactItems j s) ≤
            stepSum (CstPhysV2 k q Oe) (j + 1) r
              (Oe.exactPayment j s) (Oe.exactItems j s) := by
          unfold stepSum
          refine add_le_add le_rfl (List.sum_le_sum ?_)
          intro it hit_mem
          obtain ⟨hwt, hsucc⟩ := hit it hit_mem
          unfold Item.value
          refine mul_le_mul_of_nonneg_left (List.sum_le_sum ?_) hwt
          intro p hp_mem
          unfold laneMix
          refine add_le_add le_rfl (Finset.sum_le_sum fun ν _ => ?_)
          exact mul_le_mul_of_nonneg_left
            (hnext_le p.1 (cl_step_mono r _) (cl_le (r + 1) _))
            (hsucc p hp_mem (ν + 1))
        rw [← hstep1, ← hstep0] at hS
        exact le_of_mul_le_mul_left hS (by positivity : (0 : ℚ) < (2 : ℚ) ^ 68)
  intro j s r hr
  by_cases hj : j ≤ 11
  · exact haux (11 - j) j (by omega) s hr
  · unfold CstPhysV2
    rw [if_neg hj, if_neg hj]

/-- Equation (8) summation-by-parts identity against prefix sums `C_m = ∑_{i ≤ m} c_i`. -/
theorem sum_mul_eq_sum_prefix (n : ℕ) (c y : ℕ → ℚ) :
    (∑ i ∈ Finset.range (n + 1), c i * y i) =
      (∑ i ∈ Finset.range (n + 1), c i) * y n +
        ∑ m ∈ Finset.range n,
          (∑ i ∈ Finset.range (m + 1), c i) * (y m - y (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ (fun i => c i * y i) (n + 1), ih,
        Finset.sum_range_succ (fun m => (∑ i ∈ Finset.range (m + 1), c i) * (y m - y (m + 1))) n,
        Finset.sum_range_succ c (n + 1)]
      ring

/-- Equation (8) prefix-sum domination for nonnegative weakly decreasing vectors `y`. -/
theorem sum_antitone_le_of_prefix_le (n : ℕ) (c d y : ℕ → ℚ)
    (hy_anti : ∀ m < n, y (m + 1) ≤ y m) (hy_nn : 0 ≤ y n)
    (hpref : ∀ m ≤ n,
      (∑ i ∈ Finset.range (m + 1), c i) ≤ ∑ i ∈ Finset.range (m + 1), d i) :
    (∑ i ∈ Finset.range (n + 1), c i * y i) ≤
      ∑ i ∈ Finset.range (n + 1), d i * y i := by
  rw [sum_mul_eq_sum_prefix n c y, sum_mul_eq_sum_prefix n d y]
  refine add_le_add (mul_le_mul_of_nonneg_right (hpref n le_rfl) hy_nn) ?_
  refine Finset.sum_le_sum fun m hm => ?_
  have hlt : m < n := Finset.mem_range.mp hm
  exact mul_le_mul_of_nonneg_right (hpref m hlt.le) (sub_nonneg.mpr (hy_anti m hlt))

/-! ### Section 5: Adjoint Equivalence of `selectionNum` and Older-Count `w` Chord Convexity -/

/-- Structural polynomial evaluator `∑_k p[k] * f (i + k)`. -/
def evalSelList : List ℕ → (ℕ → ℚ) → ℕ → ℚ
  | [], _, _ => 0
  | z :: zs, f, i => (z : ℚ) * f i + evalSelList zs f (i + 1)

private def polyStepAux (a b prev : ℕ) : List ℕ → List ℕ
  | [] => [b * prev]
  | x :: xs => (a * x + b * prev) :: polyStepAux a b x xs

private theorem polyStep_zipWith_aux (a b : ℕ) :
    ∀ (q : List ℕ) (prev : ℕ),
      List.zipWith (· + ·) ((q ++ [0]).map (a * ·)) ((prev :: q).map (b * ·)) =
        polyStepAux a b prev q
  | [], prev => by simp [polyStepAux]
  | x :: xs, prev => by
      simp only [List.cons_append, List.map_cons, List.zipWith_cons_cons, polyStepAux]
      exact congrArg ((a * x + b * prev) :: ·) (polyStep_zipWith_aux a b xs x)

private theorem polyStep_eq_aux (a b : ℕ) (p : List ℕ) :
    CellCommon.polyStep a b p = polyStepAux a b 0 p :=
  polyStep_zipWith_aux a b p 0

private theorem polyStepAux_length (a b : ℕ) :
    ∀ (p : List ℕ) (prev : ℕ), (polyStepAux a b prev p).length = p.length + 1
  | [], _ => rfl
  | _ :: xs, _ => congrArg (· + 1) (polyStepAux_length a b xs _)

theorem polyPow_length (r a b : ℕ) (p : List ℕ) :
    (CellCommon.polyPow r a b p).length = p.length + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change (CellCommon.polyStep a b (CellCommon.polyPow r a b p)).length = p.length + (r + 1)
      rw [polyStep_eq_aux, polyStepAux_length, ih, Nat.add_assoc]

private theorem polyStepAux_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ (p : List ℕ) (prev : ℕ),
      (p ≠ [] ∨ 0 < prev) → (∀ z ∈ p, 0 < z) →
      ∀ z ∈ polyStepAux a b prev p, 0 < z
  | [], prev, hprev, _, z, hz => by
      rcases hprev with hne | hp
      · exact (hne rfl).elim
      · simp only [polyStepAux, List.mem_singleton] at hz
        subst hz
        exact Nat.mul_pos hb hp
  | x :: xs, prev, _, hpos, z, hz => by
      have hx : 0 < x := hpos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
      simp only [polyStepAux, List.mem_cons] at hz
      rcases hz with rfl | htail
      · have hax : 0 < a * x := Nat.mul_pos ha hx
        omega
      · exact polyStepAux_pos ha hb xs x (Or.inr hx) hxs z htail

theorem polyPow_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ)
    {p : List ℕ} (hne : p ≠ []) (hp : ∀ z ∈ p, 0 < z) :
    (CellCommon.polyPow r a b p) ≠ [] ∧ ∀ z ∈ CellCommon.polyPow r a b p, 0 < z := by
  induction r with
  | zero => exact ⟨hne, hp⟩
  | succ r ih =>
      change (CellCommon.polyStep a b (CellCommon.polyPow r a b p)) ≠ [] ∧
        ∀ z ∈ CellCommon.polyStep a b (CellCommon.polyPow r a b p), 0 < z
      rw [polyStep_eq_aux]
      refine ⟨?_, polyStepAux_pos ha hb _ 0 (Or.inl ih.1) ih.2⟩
      intro hemp
      have hlen := congrArg List.length hemp
      rw [polyStepAux_length, List.length_nil] at hlen
      exact Nat.succ_ne_zero _ hlen

private theorem evalSelList_polyStepAux (a b : ℕ) (f : ℕ → ℚ) :
    ∀ (p : List ℕ) (prev i : ℕ),
      evalSelList (polyStepAux a b prev p) f i =
        (a : ℚ) * evalSelList p f i +
          (b : ℚ) * ((prev : ℚ) * f i + evalSelList p f (i + 1))
  | [], prev, i => by
      simp only [polyStepAux, evalSelList, Nat.cast_mul]
      ring
  | x :: xs, prev, i => by
      simp only [polyStepAux, evalSelList]
      rw [evalSelList_polyStepAux a b f xs x (i + 1)]
      push_cast
      ring

theorem evalSelList_polyStep (a b : ℕ) (p : List ℕ) (f : ℕ → ℚ) (i : ℕ) :
    evalSelList (CellCommon.polyStep a b p) f i =
      (a : ℚ) * evalSelList p f i + (b : ℚ) * evalSelList p f (i + 1) := by
  rw [polyStep_eq_aux, evalSelList_polyStepAux]
  ring

theorem evalSelList_polyPow_div {a : ℕ} (ha : 0 < a) (b r : ℕ)
    (p : List ℕ) (f : ℕ → ℚ) (i : ℕ) :
    evalSelList (CellCommon.polyPow r a b p) f i / ((a : ℚ) ^ r) =
      evalSelList p (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) i := by
  have haq : (a : ℚ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  induction r generalizing f i with
  | zero =>
      simp [CellCommon.polyPow, Uniform2754.Small.many]
  | succ r ih =>
      change evalSelList (CellCommon.polyStep a b (CellCommon.polyPow r a b p)) f i /
          ((a : ℚ) ^ (r + 1)) = _
      rw [evalSelList_polyStep, pow_succ]
      have hdiv :
          ((a : ℚ) * evalSelList (CellCommon.polyPow r a b p) f i +
            (b : ℚ) * evalSelList (CellCommon.polyPow r a b p) f (i + 1)) /
            ((a : ℚ) ^ r * (a : ℚ)) =
          evalSelList (CellCommon.polyPow r a b p) f i / ((a : ℚ) ^ r) +
            ((b : ℚ) / (a : ℚ)) *
              (evalSelList (CellCommon.polyPow r a b p) f (i + 1) / ((a : ℚ) ^ r)) := by
        field_simp [haq]
      rw [hdiv, ih f i, ih f (i + 1)]
      have hcomm : ∀ (q : List ℕ) (k : ℕ),
          evalSelList q (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) k +
            ((b : ℚ) / (a : ℚ)) *
              evalSelList q (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) (k + 1) =
          evalSelList q
            (Uniform2754.Small.addOwner ((b : ℚ) / (a : ℚ))
              (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f)) k := by
        intro q
        induction q with
        | nil => intro _; simp [evalSelList]
        | cons z zs ihq =>
            intro k
            simp only [evalSelList]
            rw [← ihq (k + 1)]
            unfold Uniform2754.Small.addOwner
            ring
      rw [hcomm p i, ← Uniform2754.Small.many_succ]

theorem alphaOf_pos {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j) :
    0 < (CellCommon.alphaOf u j).1 ∧ 0 < (CellCommon.alphaOf u j).2 := by
  unfold CellCommon.alphaOf
  split_ifs <;> omega

/-- Exact adjoint identity between `CellCommon.selectionNum u j n w` and `Small.many`. -/
theorem evalSelList_selectionNum_div {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j)
    (n w : ℕ) (f : ℕ → ℚ) :
    let selP := CellCommon.selectionNum u j n w
    let ad := CellCommon.alphaOf u j
    evalSelList selP.1 f 0 / (selP.2 : ℚ) =
      Uniform2754.Small.many 2 w
        (Uniform2754.Small.many ((ad.1 : ℚ) / (ad.2 : ℚ)) (n - w) f) 0 := by
  obtain ⟨_, haDen⟩ := alphaOf_pos hu hj
  dsimp only [CellCommon.selectionNum]
  rw [Nat.cast_pow, evalSelList_polyPow_div haDen]
  have h1 := evalSelList_polyPow_div (by norm_num : 0 < 1) 2 w [1]
    (Uniform2754.Small.many (((CellCommon.alphaOf u j).1 : ℚ) /
      ((CellCommon.alphaOf u j).2 : ℚ)) (n - w) f) 0
  simp only [Nat.cast_one, one_pow, div_one, evalSelList, one_mul, add_zero] at h1
  exact h1

private theorem selectionNum_length_pos {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j)
    {n w : ℕ} (hw : w ≤ n) :
    (CellCommon.selectionNum u j n w).1.length = n + 1 ∧
      ∀ z ∈ (CellCommon.selectionNum u j n w).1, 0 < z := by
  obtain ⟨haNum, haDen⟩ := alphaOf_pos hu hj
  unfold CellCommon.selectionNum
  have hlen :
      (CellCommon.polyPow (n - w) (CellCommon.alphaOf u j).2 (CellCommon.alphaOf u j).1
        (CellCommon.polyPow w 1 2 [1])).length = n + 1 := by
    rw [polyPow_length, polyPow_length]
    change 1 + w + (n - w) = n + 1
    omega
  have hp1 := polyPow_pos (by norm_num : 0 < 1) (by norm_num : 0 < 2) w
    (by simp : ([1] : List ℕ) ≠ [])
    (fun z hz => by simp only [List.mem_singleton] at hz; omega)
  have hp2 := polyPow_pos haDen haNum (n - w) hp1.1 hp1.2
  exact ⟨hlen, hp2.2⟩

private theorem sum_items_reverse {α : Type} (xs : List α) (g : α → ℚ) :
    (xs.reverse.map g).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.reverse_cons, List.map_append, List.sum_append, ih]
      simp [add_comm]

private theorem chord_foldl_val (m role w1 d1 : ℕ)
    (chord : List (ℕ × ℕ × ℕ)) (a2 : List CellCommon.ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ) (hd1 : d1 ≠ 0)
    (hch : ∀ ch ∈ chord, ch.2.2 ≠ 0) :
    ((chord.foldl (fun acc ch =>
      if ch.2.1 = 0 then acc else
      [(0, 1, 1)].foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
        let wtDen := d1 * ch.2.2 * mx.2.2
        (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a2.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (((w1 : ℚ) * (2 : ℚ) ^ 20) / (d1 : ℚ)) *
        (chord.map (fun ch => ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) * cv m role ch.1 0)).sum := by
  induction chord generalizing a2 with
  | nil => simp
  | cons ch chs ih =>
      have hch0 : ch.2.2 ≠ 0 := hch ch (List.mem_cons_self ..)
      have hchs : ∀ c ∈ chs, c.2.2 ≠ 0 := fun c hc => hch c (List.mem_cons_of_mem _ hc)
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h0 : ch.2.1 = 0
      · rw [if_pos h0, ih a2 hchs, h0]
        simp
      · rw [if_neg h0]
        have hstep1 :
            ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).foldl (fun a3 mx =>
              if mx.2.1 = 0 then a3 else
              let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
              let wtDen := d1 * ch.2.2 * mx.2.2
              (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) a2 =
            (m, role, ch.1, 0, (w1 * ch.2.1 * 1) <<< 20, d1 * ch.2.2 * 1) :: a2 := rfl
        rw [hstep1, ih _ hchs]
        simp only [List.map_cons, List.sum_cons, Nat.mul_one, Nat.shiftLeft_eq]
        have hd1q : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1
        have hchq : (ch.2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hch0
        push_cast
        field_simp [hd1q, hchq]
        ring

private theorem raw_foldl_val (m : ℕ)
    (raw chord : List (ℕ × ℕ × ℕ)) (a1 : List CellCommon.ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hrw : ∀ rw0 ∈ raw, rw0.2.2 ≠ 0) (hch : ∀ ch ∈ chord, ch.2.2 ≠ 0) :
    ((raw.foldl (fun acc rw0 =>
      if rw0.2.1 = 0 then acc else
      chord.foldl (fun a2 ch =>
        if ch.2.1 = 0 then a2 else
        [(0, 1, 1)].foldl (fun a3 mx =>
          if mx.2.1 = 0 then a3 else
          let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
          let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
          (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a1.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (raw.map (fun rw0 => (((rw0.2.1 : ℚ) * (2 : ℚ) ^ 20) / (rw0.2.2 : ℚ)) *
        (chord.map (fun ch => ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) * cv m rw0.1 ch.1 0)).sum)).sum := by
  induction raw generalizing a1 with
  | nil => simp
  | cons rw0 rws ih =>
      have hrw0 : rw0.2.2 ≠ 0 := hrw rw0 (List.mem_cons_self ..)
      have hrws : ∀ r' ∈ rws, r'.2.2 ≠ 0 := fun r' hr' => hrw r' (List.mem_cons_of_mem _ hr')
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h0 : rw0.2.1 = 0
      · rw [if_pos h0, ih a1 hrws, h0]
        simp
      · rw [if_neg h0, ih _ hrws, chord_foldl_val m rw0.1 rw0.2.1 rw0.2.2 chord a1 cv hrw0 hch]
        ring

/-- Equation (10) older-count `w` chord interpolation for `CstPhysV2` on `exactOffersOf`
    at blocks `4 ≤ j ≤ 10`, lanes `r ≤ 48`, and `0 ≤ w ≤ W ≤ q - k' - x - y - h`. -/
theorem cstPhysV2_older_chord (k : Fin 3) {q u : ℕ} (hu : 1 < u)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (eBank : CellCommon.EdgeBank)
    {j : ℕ} (hj4 : 4 ≤ j) (hj10 : j ≤ 10)
    (k' x y h : ℕ) {w W : ℕ} (hw : w ≤ W) (hW : W ≤ q - k' - x - y - h)
    {r : ℕ} (hr : r ≤ 48) :
    (W : ℚ) * CstPhysV2 k q (CellCommon.exactOffersOf q u rad quota eBank)
        j ⟨k', x, y, h, w⟩ r ≤
      ((W - w : ℕ) : ℚ) * CstPhysV2 k q (CellCommon.exactOffersOf q u rad quota eBank)
          j ⟨k', x, y, h, 0⟩ r +
        (w : ℚ) * CstPhysV2 k q (CellCommon.exactOffersOf q u rad quota eBank)
          j ⟨k', x, y, h, W⟩ r := by
  rcases Nat.eq_zero_or_pos W with rfl | hW_pos
  · have hw0 : w = 0 := by omega
    subst hw0
    simp
  · let Oe := CellCommon.exactOffersOf q u rad quota eBank
    have hnn := exactOffersOf_nonneg q u rad quota eBank
    have hV_nn := cstPhysV2_nonneg_all k q Oe hnn
    let n : ℕ := q - k' - x - y - h
    have hn_pos : 0 < n := lt_of_lt_of_le hW_pos hW
    have hj11 : j < 11 := by omega
    have hj3 : j ≠ 3 := by omega
    obtain ⟨haNum, haDen⟩ := alphaOf_pos hu (by omega : 1 ≤ j)
    let aNum : ℕ := (CellCommon.alphaOf u j).1
    let aDen : ℕ := (CellCommon.alphaOf u j).2
    let prec : ℕ := 40 + 12 * (10 - j) + 80
    let payFactor : ℚ :=
      (((40 : ℚ) ^ n * (111 : ℚ) ^ (2 * (x + y))) /
        ((100 : ℚ) ^ h * (39 : ℚ) ^ n * (100 : ℚ) ^ (2 * (x + y)) * (2 : ℚ) ^ (244 - prec)))
    have hpayFactor_nn : 0 ≤ payFactor := by positivity
    let sh : ℕ := CellCommon.shapeOf u j
    let cv (m role older shift : ℕ) : ℚ :=
      (((eBank.get (CellCommon.groupIdx sh role k' m)).map fun e =>
        laneMix (CstPhysV2 k q Oe) (j + 1)
          (CellCommon.nextStateKXY k' x y m older e) r shift
          (CellCommon.edgeVec e)).sum)
    have hcv_nn : ∀ m role older shift, 0 ≤ cv m role older shift := by
      intro m role older shift
      dsimp only [cv]
      refine List.sum_nonneg fun v hv => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
      unfold laneMix
      refine add_nonneg
        (mul_nonneg (CellCommon.edgeVec_nonneg e 0) (hV_nn (j + 1) _ 0))
        (Finset.sum_nonneg fun ν _ =>
          mul_nonneg (CellCommon.edgeVec_nonneg e (ν + 1)) (hV_nn (j + 1) _ _))
    let chordList (m rem : ℕ) : List (ℕ × ℕ × ℕ) :=
      let maxW := min q 9 - k' - x - y - m
      if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
        [(0, maxW - rem, maxW), (maxW, rem, maxW)]
      else [(rem, 1, 1)]
    have hchord_den : ∀ m rem, ∀ ch ∈ chordList m rem, ch.2.2 ≠ 0 := by
      intro m rem ch hch
      dsimp only [chordList] at hch
      split_ifs at hch with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl <;> (dsimp only; exact Nat.ne_of_gt (lt_trans hc.2.2.1 hc.2.2.2))
      · simp only [List.mem_singleton] at hch
        rcases hch with rfl
        exact Nat.one_ne_zero
    let chordVal (m rem role : ℕ) : ℚ :=
      ((chordList m rem).map fun ch =>
        ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) * cv m role ch.1 0).sum
    have hchordVal_nn : ∀ m rem role, 0 ≤ chordVal m rem role := by
      intro m rem role
      dsimp only [chordVal]
      refine List.sum_nonneg fun v hv => ?_
      obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hcv_nn _ _ _ _)
    let dropCond (t l : ℕ) : Prop := k' + (t + l) > 8 ∨ (t + l) > 4 ∨ q - n + t > 9
    let cFree : ℚ :=
      if dropCond 1 0 then 0
      else (((aNum : ℚ) * 40 * (2 : ℚ) ^ 20) / ((aDen : ℚ) * 39)) * chordVal 1 h 0
    let cOlder : ℚ :=
      if dropCond 1 0 then 0
      else (((aNum : ℚ) * 40 * (2 : ℚ) ^ 20) / ((aDen : ℚ) * 39)) * chordVal 1 h 1
    let aff (w' : ℕ) : ℚ := ((n : ℚ) * cFree) + (cOlder - cFree) * (w' : ℚ)
    let singleTL (t l : ℕ) : ℚ :=
      let m := t + l
      let rem := h - l
      if dropCond t l then
        ((Nat.choose h l * 4 ^ l * 111 ^ rem * 100 ^ (h - rem) * rad j k' m : ℕ) : ℚ) * payFactor
      else if t = 1 ∧ l = 0 then 0
      else
        let mult := if l ≥ 2 then 4 ^ l else 1
        let role := if l = 1 then 2 else 0
        (((Nat.choose h l * 40 ^ m * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 / ((39 : ℚ) ^ m)) *
          chordVal m rem role
    let F (t : ℕ) : ℚ := (List.range (h + 1)).map (singleTL t) |>.sum
    have hF_nn : ∀ t : ℕ, 0 ≤ F t := by
      intro t
      dsimp only [F]
      refine List.sum_nonneg fun v hv => ?_
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
      dsimp only [singleTL]
      by_cases hd : dropCond t l
      · rw [if_pos hd]
        exact mul_nonneg (Nat.cast_nonneg _) hpayFactor_nn
      · rw [if_neg hd]
        by_cases h10 : t = 1 ∧ l = 0
        · rw [if_pos h10]
        · rw [if_neg h10]
          exact mul_nonneg
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity))
            (hchordVal_nn _ _ _)
    have hstep_eq : ∀ {w' : ℕ}, w' ≤ n →
        (2 : ℚ) ^ 68 * CstPhysV2 k q Oe j ⟨k', x, y, h, w'⟩ r =
          Uniform2754.Small.many 2 w'
            (Uniform2754.Small.many ((aNum : ℚ) / (aDen : ℚ)) (n - w') F) 0 +
            aff w' := by
      intro w' hw'
      rw [CstPhysV2_step k q Oe hj11 ⟨k', x, y, h, w'⟩ hr]
      let selP := CellCommon.selectionNum u j n w'
      let sel := selP.1
      let selDen := selP.2
      have hselDen_pos : 0 < selDen := Nat.pow_pos haDen
      have hselDen_ne : (selDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr hselDen_pos).ne'
      obtain ⟨hsel_len, hsel_pos⟩ := selectionNum_length_pos hu (by omega : 1 ≤ j) hw'
      let tmVal (tm : CellCommon.ExactRawTerm) : ℚ :=
        ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) * cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1
      let stepInner (t z : ℕ) (da : ℕ × List CellCommon.ExactRawTerm) (l : ℕ) :
          ℕ × List CellCommon.ExactRawTerm :=
        let m := t + l
        let rem := h - l
        if k' + m > 8 ∨ m > 4 ∨ q - n + t > 9 then
          let termDrop := z * Nat.choose h l * 4 ^ l * 111 ^ rem *
            100 ^ (h - rem) * rad j k' m
          (da.1 + termDrop, da.2)
        else
          let raw : List (ℕ × ℕ × ℕ) :=
            if t = 1 ∧ l = 0 then
              [(0, (n - w') * aNum * 40, aDen * 39), (1, w' * aNum * 40, aDen * 39)]
            else
              let mult := if l ≥ 2 then 4 ^ l else 1
              [(if l = 1 then 2 else 0, z * Nat.choose h l * 40 ^ m * mult, selDen * 39 ^ m)]
          let chord := chordList m rem
          let mix : List (ℕ × ℕ × ℕ) :=
            if j = 3 then quota (min q (q - n + w' + t)) else [(0, 1, 1)]
          let tA' := raw.foldl (fun a1 rw0 =>
            if rw0.2.1 = 0 then a1 else
            chord.foldl (fun a2 ch =>
              if ch.2.1 = 0 then a2 else
              mix.foldl (fun a3 mx =>
                if mx.2.1 = 0 then a3 else
                let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2
          (da.1, tA')
      have hinner_val : ∀ (t z : ℕ) (xs : List ℕ) (da : ℕ × List CellCommon.ExactRawTerm),
          (((xs.foldl (stepInner t z) da).1 : ℚ) / (selDen : ℚ)) * payFactor +
            (((xs.foldl (stepInner t z) da).2).map tmVal).sum =
            (((da.1 : ℚ) / (selDen : ℚ)) * payFactor + (da.2.map tmVal).sum) +
              ((z : ℚ) / (selDen : ℚ)) * ((xs.map (singleTL t)).sum) +
              ((xs.map (fun l => if t = 1 ∧ l = 0 then aff w' else 0)).sum) := by
        intro t z xs
        induction xs with
        | nil => intro da; simp
        | cons l ls ih =>
            intro da
            rw [List.foldl_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, ih (stepInner t z da l)]
            have hstep_one :
                (((stepInner t z da l).1 : ℚ) / (selDen : ℚ)) * payFactor +
                  (((stepInner t z da l).2).map tmVal).sum =
                (((da.1 : ℚ) / (selDen : ℚ)) * payFactor + (da.2.map tmVal).sum) +
                  ((z : ℚ) / (selDen : ℚ)) * singleTL t l +
                  (if t = 1 ∧ l = 0 then aff w' else 0) := by
              by_cases hdrop : k' + (t + l) > 8 ∨ (t + l) > 4 ∨ q - n + t > 9
              · have hsi : stepInner t z da l =
                    (da.1 + z * Nat.choose h l * 4 ^ l * 111 ^ (h - l) *
                      100 ^ (h - (h - l)) * rad j k' (t + l), da.2) := by
                  dsimp only [stepInner]
                  exact if_pos hdrop
                rw [hsi]
                dsimp only
                have hsTL : singleTL t l =
                    ((Nat.choose h l * 4 ^ l * 111 ^ (h - l) * 100 ^ (h - (h - l)) *
                      rad j k' (t + l) : ℕ) : ℚ) * payFactor := by
                  dsimp only [singleTL]
                  exact if_pos hdrop
                have haff0 : (if t = 1 ∧ l = 0 then aff w' else 0) = 0 := by
                  by_cases h10 : t = 1 ∧ l = 0
                  · rcases h10 with ⟨rfl, rfl⟩
                    have hd10 : dropCond 1 0 := hdrop
                    rw [if_pos ⟨rfl, rfl⟩]
                    dsimp only [aff, cFree, cOlder]
                    rw [if_pos hd10, if_pos hd10]
                    ring
                  · exact if_neg h10
                rw [hsTL, haff0]
                push_cast
                ring
              · by_cases h10 : t = 1 ∧ l = 0
                · rcases h10 with ⟨rfl, rfl⟩
                  let raw10 : List (ℕ × ℕ × ℕ) :=
                    [(0, (n - w') * aNum * 40, aDen * 39), (1, w' * aNum * 40, aDen * 39)]
                  have hsi : stepInner 1 z da 0 =
                      (da.1,
                       raw10.foldl (fun a1 rw0 =>
                         if rw0.2.1 = 0 then a1 else
                         (chordList (1 + 0) (h - 0)).foldl (fun a2 ch =>
                           if ch.2.1 = 0 then a2 else
                           [(0, 1, 1)].foldl (fun a3 mx =>
                             if mx.2.1 = 0 then a3 else
                             let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                             let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                             (1 + 0, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2) := by
                    dsimp only [stepInner, raw10]
                    rw [if_neg hdrop, if_neg hj3, if_pos (⟨rfl, rfl⟩ : 1 = 1 ∧ 0 = 0)]
                  rw [hsi]
                  dsimp only
                  have hsTL : singleTL 1 0 = 0 := by
                    dsimp only [singleTL]
                    rw [if_neg hdrop, if_pos ⟨rfl, rfl⟩]
                  have hden39 : (aDen * 39 : ℕ) ≠ 0 := Nat.mul_ne_zero haDen.ne' (by norm_num)
                  have hrw_den : ∀ rw0 ∈ raw10, rw0.2.2 ≠ 0 := by
                    intro rw0 hrw0
                    dsimp only [raw10] at hrw0
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrw0
                    rcases hrw0 with rfl | rfl <;> exact hden39
                  dsimp only [tmVal]
                  rw [hsTL, if_pos ⟨rfl, rfl⟩,
                    raw_foldl_val (1 + 0) raw10 (chordList (1 + 0) (h - 0)) da.2 cv hrw_den
                      (hchord_den (1 + 0) (h - 0))]
                  dsimp only [raw10]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    Nat.add_zero, Nat.sub_zero]
                  have hd10 : ¬ dropCond 1 0 := hdrop
                  dsimp only [aff, cFree, cOlder, chordVal]
                  rw [if_neg hd10, if_neg hd10]
                  have haDen_ne : (aDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr haDen).ne'
                  push_cast
                  rw [Nat.cast_sub hw']
                  field_simp [haDen_ne]
                  ring
                · let mult : ℕ := if l ≥ 2 then 4 ^ l else 1
                  let role : ℕ := if l = 1 then 2 else 0
                  let rawGen : List (ℕ × ℕ × ℕ) :=
                    [(role, z * Nat.choose h l * 40 ^ (t + l) * mult, selDen * 39 ^ (t + l))]
                  have hsi : stepInner t z da l =
                      (da.1,
                       rawGen.foldl (fun a1 rw0 =>
                         if rw0.2.1 = 0 then a1 else
                         (chordList (t + l) (h - l)).foldl (fun a2 ch =>
                           if ch.2.1 = 0 then a2 else
                           [(0, 1, 1)].foldl (fun a3 mx =>
                             if mx.2.1 = 0 then a3 else
                             let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                             let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                             (t + l, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2) := by
                    dsimp only [stepInner, rawGen, mult, role]
                    rw [if_neg hdrop, if_neg h10, if_neg hj3]
                  rw [hsi]
                  dsimp only
                  have hsTL : singleTL t l =
                      (((Nat.choose h l * 40 ^ (t + l) * mult : ℕ) : ℚ) *
                        (2 : ℚ) ^ 20 / ((39 : ℚ) ^ (t + l))) *
                        chordVal (t + l) (h - l) role := by
                    dsimp only [singleTL, mult, role]
                    rw [if_neg hdrop, if_neg h10]
                  have hrw_den : ∀ rw0 ∈ rawGen, rw0.2.2 ≠ 0 := by
                    intro rw0 hrw0
                    dsimp only [rawGen] at hrw0
                    simp only [List.mem_singleton] at hrw0
                    rcases hrw0 with rfl
                    exact Nat.mul_ne_zero hselDen_pos.ne' (by positivity)
                  dsimp only [tmVal]
                  rw [hsTL, if_neg h10,
                    raw_foldl_val (t + l) rawGen (chordList (t + l) (h - l)) da.2 cv hrw_den
                      (hchord_den (t + l) (h - l))]
                  dsimp only [rawGen]
                  simp only [List.map_singleton, List.sum_singleton]
                  dsimp only [chordVal]
                  have h39_ne : (39 : ℚ) ^ (t + l) ≠ 0 := by positivity
                  push_cast
                  field_simp [hselDen_ne, h39_ne]
                  ring
            rw [hstep_one]
            ring
      have hrange_aff : ∀ t : ℕ,
          ((List.range (h + 1)).map (fun l => if t = 1 ∧ l = 0 then aff w' else 0)).sum =
            if t = 1 then aff w' else 0 := by
        intro t
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.sum_cons, List.map_map]
        have htail : ((List.range h).map
            ((fun l => if t = 1 ∧ l = 0 then aff w' else 0) ∘ Nat.succ)).sum = 0 := by
          refine List.sum_eq_zero fun v hv => ?_
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
          dsimp only [Function.comp]
          exact if_neg (fun h1 => Nat.succ_ne_zero l h1.2)
        rw [htail, add_zero]
        by_cases ht1 : t = 1
        · subst ht1; simp
        · simp [ht1]
      let stepOuter (st : ℕ × ℕ × List CellCommon.ExactRawTerm) (z : ℕ) :
          ℕ × ℕ × List CellCommon.ExactRawTerm :=
        let t := st.1
        let dropAcc := st.2.1
        let acc := st.2.2
        if z = 0 then (t + 1, dropAcc, acc)
        else
          let inner := (List.range (h + 1)).foldl (stepInner t z) (dropAcc, acc)
          (t + 1, inner.1, inner.2)
      have houter_val : ∀ (zs : List ℕ) (t0 : ℕ) (da0 : ℕ × List CellCommon.ExactRawTerm),
          (∀ z ∈ zs, 0 < z) →
          let res := zs.foldl stepOuter (t0, da0.1, da0.2)
          ((res.2.1 : ℚ) / (selDen : ℚ)) * payFactor + (res.2.2.map tmVal).sum =
            (((da0.1 : ℚ) / (selDen : ℚ)) * payFactor + (da0.2.map tmVal).sum) +
              evalSelList zs F t0 / (selDen : ℚ) +
              (if t0 ≤ 1 ∧ 1 < t0 + zs.length then aff w' else 0) := by
        intro zs
        induction zs with
        | nil =>
            intro t0 da0 _
            have hnot : ¬ (t0 ≤ 1 ∧ 1 < t0) := by omega
            rw [List.length_nil, Nat.add_zero, if_neg hnot]
            simp [evalSelList]
        | cons z zs ih =>
            intro t0 da0 hpos
            have hz_pos : 0 < z := hpos z (List.mem_cons_self ..)
            have hzs_pos : ∀ y ∈ zs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
            have hz_ne : z ≠ 0 := hz_pos.ne'
            simp only [List.foldl_cons, List.length_cons, evalSelList]
            dsimp only [stepOuter]
            rw [if_neg hz_ne]
            let inner := (List.range (h + 1)).foldl (stepInner t0 z) (da0.1, da0.2)
            rw [ih (t0 + 1) inner hzs_pos]
            have hin := hinner_val t0 z (List.range (h + 1)) (da0.1, da0.2)
            rw [hrange_aff t0] at hin
            dsimp only [inner]
            rw [hin, add_div]
            have hif_split :
                (if t0 = 1 then aff w' else 0) +
                  (if t0 + 1 ≤ 1 ∧ 1 < t0 + 1 + zs.length then aff w' else 0) =
                (if t0 ≤ 1 ∧ 1 < t0 + (zs.length + 1) then aff w' else 0) := by
              by_cases ht1 : t0 = 1
              · subst ht1
                have hno : ¬ (1 + 1 ≤ 1 ∧ 1 < 1 + 1 + zs.length) := by omega
                have hyes : (1 ≤ 1 ∧ 1 < 1 + (zs.length + 1)) := by omega
                rw [if_pos rfl, if_neg hno, if_pos hyes, add_zero]
              · rw [if_neg ht1, zero_add]
                by_cases ht0 : t0 = 0
                · subst ht0
                  have heq : (0 + 1 ≤ 1 ∧ 1 < 0 + 1 + zs.length) ↔
                      (0 ≤ 1 ∧ 1 < 0 + (zs.length + 1)) := by omega
                  by_cases hc : 0 + 1 ≤ 1 ∧ 1 < 0 + 1 + zs.length
                  · rw [if_pos hc, if_pos (heq.mp hc)]
                  · rw [if_neg hc, if_neg (mt heq.mpr hc)]
                · have hno1 : ¬ (t0 + 1 ≤ 1 ∧ 1 < t0 + 1 + zs.length) := by omega
                  have hno2 : ¬ (t0 ≤ 1 ∧ 1 < t0 + (zs.length + 1)) := by omega
                  rw [if_neg hno1, if_neg hno2]
            rw [← hif_split, mul_div_right_comm (z : ℚ) (F t0) (selDen : ℚ)]
            ring
      have htot := houter_val sel 0 (0, []) hsel_pos
      have hlen_ok : 0 ≤ 1 ∧ 1 < 0 + sel.length := by rw [hsel_len]; omega
      rw [if_pos hlen_ok] at htot
      simp only [Nat.cast_zero, zero_div, zero_mul, List.map_nil, List.sum_nil,
        add_zero, zero_add] at htot
      unfold stepSum
      have hOe_pay : Oe.exactPayment j ⟨k', x, y, h, w'⟩ =
          ((CellCommon.rawOffersExact q u rad quota j ⟨k', x, y, h, w'⟩).1.1 : ℚ) /
            ((CellCommon.rawOffersExact q u rad quota j ⟨k', x, y, h, w'⟩).1.2 : ℚ) := rfl
      have hOe_it : Oe.exactItems j ⟨k', x, y, h, w'⟩ =
          ((CellCommon.rawOffersExact q u rad quota j ⟨k', x, y, h, w'⟩).2).map
            (CellCommon.mkExactItemOf eBank sh ⟨k', x, y, h, w'⟩) := rfl
      rw [hOe_pay, hOe_it, List.map_map]
      have hitem_eq :
          (Item.value (CstPhysV2 k q Oe) (j + 1) r ∘
            CellCommon.mkExactItemOf eBank sh ⟨k', x, y, h, w'⟩) = tmVal := by
        funext tm
        unfold Function.comp Item.value CellCommon.mkExactItemOf
        dsimp only [tmVal, cv]
        rw [List.map_map]
        rfl
      rw [hitem_eq]
      let res := sel.foldl stepOuter (0, 0, [])
      have hraw_eq : CellCommon.rawOffersExact q u rad quota j ⟨k', x, y, h, w'⟩ =
          ((res.2.1 * 40 ^ n * 111 ^ (2 * (x + y)),
            selDen * 100 ^ h * 39 ^ n * 100 ^ (2 * (x + y)) * 2 ^ (244 - prec)),
           res.2.2.reverse) := rfl
      rw [hraw_eq]
      dsimp only
      rw [sum_items_reverse]
      have hpay_eq :
          ((res.2.1 * 40 ^ n * 111 ^ (2 * (x + y)) : ℕ) : ℚ) /
            ((selDen * 100 ^ h * 39 ^ n * 100 ^ (2 * (x + y)) * 2 ^ (244 - prec) : ℕ) : ℚ) =
          ((res.2.1 : ℚ) / (selDen : ℚ)) * payFactor := by
        dsimp only [payFactor]
        push_cast
        ring
      rw [hpay_eq, htot, evalSelList_selectionNum_div hu (by omega : 1 ≤ j) n w' F]
    have hR_nn : 0 ≤ (aNum : ℚ) / (aDen : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hconv : Uniform2754.Small.ConvexRow
        (fun w' =>
          Uniform2754.Small.many 2 w'
            (Uniform2754.Small.many ((aNum : ℚ) / (aDen : ℚ)) (n - w') F) 0 +
            aff w') n :=
      (Uniform2754.Small.selection_convex hR_nn (by norm_num : (0 : ℚ) ≤ 2) n hF_nn).add
        (Uniform2754.Small.ConvexRow.affine ((n : ℚ) * cFree) (cOlder - cFree))
    have hch_ineq := Uniform2754.Small.chord hconv hw hW
    rw [← hstep_eq (hw.trans hW), ← hstep_eq (Nat.zero_le n), ← hstep_eq hW] at hch_ineq
    have hmul68 :
        (2 : ℚ) ^ 68 * ((W : ℚ) * CstPhysV2 k q Oe j ⟨k', x, y, h, w⟩ r) ≤
          (2 : ℚ) ^ 68 *
            (((W - w : ℕ) : ℚ) * CstPhysV2 k q Oe j ⟨k', x, y, h, 0⟩ r +
              (w : ℚ) * CstPhysV2 k q Oe j ⟨k', x, y, h, W⟩ r) := by
      linarith
    exact le_of_mul_le_mul_left hmul68 (by positivity : (0 : ℚ) < (2 : ℚ) ^ 68)

end
end Uniform2754.ChainDetailed.Product
