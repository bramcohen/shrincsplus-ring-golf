import Uniform2752FinalPProductStepsR1
/-!
Statement and proofs; built by the lead before landing.

Part 2 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
built) with the one-block rank step taken as the NAMED INPUT `[Fact (RankStepHolds sharedEBank)]`
(`Uniform2752FinalPProductRankStep`) in place of `RanksV2.rankGroup_step_le`, from
`retained_sector_step_le` (part 6) on. Namespace `Uniform2754.ChainDetailed.Product.StepsR`.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical BigOperators NNRat
noncomputable section

namespace StepsR

theorem rowV2_add (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (V₁ V₂ : ℕ → ℚ) :
    rowV2 b m r vShift rn z (fun r' => V₁ r' + V₂ r') =
      rowV2 b m r vShift rn z V₁ + rowV2 b m r vShift rn z V₂ := by
  unfold rowV2
  dsimp only
  split_ifs
  all_goals first
    | ring1
    | (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    | (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem rowV2_mul (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (c : ℚ) (V : ℕ → ℚ) :
    rowV2 b m r vShift rn z (fun r' => c * V r') =
      c * rowV2 b m r vShift rn z V := by
  unfold rowV2
  dsimp only
  split_ifs
  all_goals first
    | ring1
    | (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
    | (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem rowV2_sum {ι : Type} (S : Finset ι) (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (V : ι → ℕ → ℚ) :
    (∑ x ∈ S, rowV2 b m r vShift rn z (V x)) =
      rowV2 b m r vShift rn z (fun r' => ∑ x ∈ S, V x r') := by
  letI : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty =>
      have h0 : rowV2 b m r vShift rn z (fun _ => (0 : ℚ)) = 0 := by
        simpa using rowV2_mul b m r vShift rn z 0 (fun _ => 0)
      simp [h0]
  | @insert x S hx ih =>
      simp only [Finset.sum_insert hx, ih, ← rowV2_add]

theorem rowV2_mono (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (V₁ V₂ : ℕ → ℚ)
    (hcard8 : b = 0 → (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card ≤ 8)
    (hle : ∀ r' ≤ 48, V₁ r' ≤ V₂ r') :
    rowV2 b m r vShift rn z V₁ ≤ rowV2 b m r vShift rn z V₂ := by
  unfold rowV2
  by_cases hret : ¬ Reentry.ChainBins.retained rn
  · rw [if_pos hret, if_pos hret]
    exact mul_le_mul_of_nonneg_left (hle 0 (Nat.zero_le 48))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · rw [if_neg hret, if_neg hret]
    have hret' : Reentry.ChainBins.retained rn := Classical.not_not.mp hret
    by_cases hb0 : b = 0
    · rw [if_pos hb0, if_pos hb0]
      let i := (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card
      have hi1 : 1 ≤ i := by
        obtain ⟨j₀, hj₀⟩ := hret'.2.2
        exact Finset.card_pos.mpr ⟨j₀, mem_filter_iff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      obtain ⟨hlo_nn, hhi_nn, _, _, _⟩ :=
        fee_sigma0_split hi1 (hcard8 hb0) (θ := 0) (z := 0) le_rfl le_rfl
      refine Finset.sum_le_sum fun jb _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hle _ (cl_le r _)) hlo_nn)
        (mul_le_mul_of_nonneg_left (hle _ (cl_le r _)) hhi_nn)
    · rw [if_neg hb0, if_neg hb0]
      refine Finset.sum_le_sum fun jb _ => ?_
      exact mul_le_mul_of_nonneg_left (hle _ (cl_le r _))
        (div_nonneg (Nat.cast_nonneg _) (by positivity))

theorem rowV2_const {b : ℕ} (hb : b < 11) (m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (C : ℚ)
    (hcard8 : b = 0 → (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card ≤ 8) :
    rowV2 b m r vShift rn z (fun _ => C) =
      ((Reentry.Frame.outcome b rn z : ℚ) / (Paths.radix b : ℚ)) * C := by
  have hlim := Paths.limits b
  have hF_le : Reentry.Frame.outcome b rn z ≤ Paths.radix b :=
    Uniform2754.ChainActive.bounded rn z
  unfold rowV2
  by_cases hret : ¬ Reentry.ChainBins.retained rn
  · exact if_pos hret
  · rw [if_neg hret]
    have hret' : Reentry.ChainBins.retained rn := Classical.not_not.mp hret
    by_cases hb0 : b = 0
    · rw [if_pos hb0]
      dsimp only
      set i := (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card with hi_def
      have hi1 : 1 ≤ i := by
        obtain ⟨j₀, hj₀⟩ := hret'.2.2
        exact Finset.card_pos.mpr ⟨j₀, mem_filter_iff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      obtain ⟨_, _, hsum1, _, _⟩ :=
        fee_sigma0_split hi1 (hcard8 hb0) (θ := 0) (z := 0) le_rfl le_rfl
      have h1 : sigmaLoWt i * C + sigmaHiWt i * C = C := by
        rw [← add_mul, hsum1, one_mul]
      simp_rw [h1, ← Finset.sum_mul, binSum_eq hlim.1 hlim.2 hF_le]
    · rw [if_neg hb0]
      simp_rw [← Finset.sum_mul, binSum_eq hlim.1 hlim.2 hF_le]

theorem stepRowAvg_add (u : ℕ) {q : ℕ} (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (V₁ V₂ : ℕ → ℚ) (r : ℕ) :
    stepRowAvg u b st m t rn (fun r' => V₁ r' + V₂ r') r =
      stepRowAvg u b st m t rn V₁ r + stepRowAvg u b st m t rn V₂ r := by
  unfold stepRowAvg
  by_cases hb3 : b = 3
  · simp only [if_pos hb3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v_q _ => ?_
    simp_rw [rowV2_add, Finset.sum_add_distrib, add_div, mul_add]
  · simp only [if_neg hb3]
    simp_rw [rowV2_add, Finset.sum_add_distrib, add_div]

theorem stepRowAvg_mul (u : ℕ) {q : ℕ} (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (c : ℚ) (V : ℕ → ℚ) (r : ℕ) :
    stepRowAvg u b st m t rn (fun r' => c * V r') r =
      c * stepRowAvg u b st m t rn V r := by
  unfold stepRowAvg
  by_cases hb3 : b = 3
  · simp only [if_pos hb3]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v_q _ => ?_
    simp_rw [rowV2_mul, ← Finset.mul_sum]
    try ring
  · simp only [if_neg hb3]
    simp_rw [rowV2_mul, ← Finset.mul_sum, mul_div_assoc]

theorem pairTailBound_anti_u {u q : ℕ} (hu : u = 16 ∨ u = 32) (hq28 : q ≤ 28) :
    ∀ idx < 4, pairTailBound u q (idx + 1) ≤ pairTailBound u q idx := by
  intro idx hi4
  have hu15 : 15 ≤ u - 1 := by rcases hu with rfl | rfl <;> omega
  let eta : ℚ := (40 : ℚ) / (39 * 16 * ((u - 1 : ℕ) : ℚ))
  have heta_nn : 0 ≤ eta := by dsimp only [eta]; positivity
  have heta_le : eta ≤ 1 / 234 := by
    dsimp only [eta]
    have h15 : (15 : ℚ) ≤ ((u - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hu15
    have hden : (39 * 16 * 15 : ℚ) ≤ 39 * 16 * ((u - 1 : ℕ) : ℚ) := by linarith
    exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 40) (by norm_num) hden).trans
      (by norm_num)
  interval_cases idx
  · unfold pairTailBound
    try dsimp only
    exact min_le_left 1 _
  · unfold pairTailBound
    try dsimp only
    refine min_le_min_left 1 ?_
    have hdf : Nat.descFactorial (q - 2) 4 =
        Nat.descFactorial (q - 2) 2 * ((q - 4) * (q - 5)) := by
      rw [show (4 : ℕ) = 2 + 1 + 1 from rfl,
        Nat.descFactorial_succ (q - 2) (2 + 1),
        Nat.descFactorial_succ (q - 2) 2]
      have h1 : q - 2 - 2 = q - 4 := by omega
      have h2 : q - 2 - (2 + 1) = q - 5 := by omega
      rw [h1, h2]
      try ring
    have hprod_le : (((q - 4) * (q - 5) : ℕ) : ℚ) ≤ 552 := by
      have : (q - 4) * (q - 5) ≤ 24 * 23 := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast this.trans (by norm_num)
    rw [hdf]
    push_cast
    have hbase_nn : 0 ≤ (Nat.descFactorial (q - 2) 2 : ℚ) * eta :=
      mul_nonneg (Nat.cast_nonneg _) heta_nn
    have hrat : (((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) * eta) / 4 ≤ 1 := by
      have h1 : ((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) ≤ 552 := by exact_mod_cast hprod_le
      nlinarith
    have hrew :
        ((Nat.descFactorial (q - 2) 2 : ℚ) * (((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ)) *
            eta ^ 2) / ((2 : ℚ) ^ 2 * (Nat.factorial 2 : ℚ)) =
        (((Nat.descFactorial (q - 2) 2 : ℚ) * eta ^ 1) /
            ((2 : ℚ) ^ 1 * (Nat.factorial 1 : ℚ))) *
          ((((q - 4 : ℕ) : ℚ) * ((q - 5 : ℕ) : ℚ) * eta) / 4) := by
      norm_num [Nat.factorial]
      ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left hrat (div_nonneg
      (by first | exact hbase_nn | (rw [pow_one]; exact hbase_nn)) (by positivity))).trans
      (le_of_eq (mul_one _))
  · unfold pairTailBound
    try dsimp only
    refine min_le_min_left 1 ?_
    have hdf : Nat.descFactorial (q - 2) 6 =
        Nat.descFactorial (q - 2) 4 * ((q - 6) * (q - 7)) := by
      rw [show (6 : ℕ) = 4 + 1 + 1 from rfl,
        Nat.descFactorial_succ (q - 2) (4 + 1),
        Nat.descFactorial_succ (q - 2) 4]
      have h1 : q - 2 - 4 = q - 6 := by omega
      have h2 : q - 2 - (4 + 1) = q - 7 := by omega
      rw [h1, h2]
      try ring
    have hprod_le : (((q - 6) * (q - 7) : ℕ) : ℚ) ≤ 462 := by
      have : (q - 6) * (q - 7) ≤ 22 * 21 := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast this.trans (by norm_num)
    rw [hdf]
    push_cast
    have hbase_nn : 0 ≤ (Nat.descFactorial (q - 2) 4 : ℚ) * eta ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 2)
    have hrat : (((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) * eta) / 6 ≤ 1 := by
      have h1 : ((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) ≤ 462 := by exact_mod_cast hprod_le
      nlinarith
    have hrew :
        ((Nat.descFactorial (q - 2) 4 : ℚ) * (((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ)) *
            eta ^ 3) / ((2 : ℚ) ^ 3 * (Nat.factorial 3 : ℚ)) =
        (((Nat.descFactorial (q - 2) 4 : ℚ) * eta ^ 2) /
            ((2 : ℚ) ^ 2 * (Nat.factorial 2 : ℚ))) *
          ((((q - 6 : ℕ) : ℚ) * ((q - 7 : ℕ) : ℚ) * eta) / 6) := by
      norm_num [Nat.factorial]
      ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left hrat (div_nonneg
      (by first | exact hbase_nn | (rw [pow_one]; exact hbase_nn)) (by positivity))).trans
      (le_of_eq (mul_one _))
  · unfold pairTailBound
    try dsimp only
    exact le_min zero_le_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg heta_nn 3))
      (by norm_num [Nat.factorial]))

theorem quotaStepWt_nonneg_u {u q : ℕ} (hu : u = 16 ∨ u = 32)
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (s₃ : ℕ) {idx : ℕ} (hidx : idx < 4) (v_q : Fin 4) :
    0 ≤ quotaStepWt u q s₃ idx v_q := by
  unfold quotaStepWt
  try dsimp only
  have hdT : 0 ≤ pairTailBound u q idx - pairTailBound u q (idx + 1) :=
    sub_nonneg.mpr (pairTailBound_anti_u hu hq28 idx hidx)
  have hχ_bounds : (1 : ℚ) ≤ chiQuotaRat q (tauIdx q s₃ idx) ∧
      chiQuotaRat q (tauIdx q s₃ idx) ≤ 8 := by
    unfold chiQuotaRat
    have hτ_le : tauIdx q s₃ idx ≤ q / 2 := by
      unfold tauIdx; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    have hτ_ge1 : 1 ≤ tauIdx q s₃ idx := by
      unfold tauIdx
      split_ifs
      · omega
      · exact le_min (by omega) (le_trans (le_max_left 1 _) (Nat.le_add_right _ _))
    have hden_pos : (0 : ℚ) < (q : ℚ) + 30 * (tauIdx q s₃ idx : ℚ) := by positivity
    have h2τq : (2 : ℚ) * (tauIdx q s₃ idx : ℚ) ≤ (q : ℚ) := by
      have : 2 * tauIdx q s₃ idx ≤ q := by omega
      exact_mod_cast this
    have h1τq : (1 : ℚ) ≤ (tauIdx q s₃ idx : ℚ) := by exact_mod_cast hτ_ge1
    have hq2q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
    have hq28q : (q : ℚ) ≤ 28 := by exact_mod_cast hq28
    exact ⟨(one_le_div hden_pos).mpr (by linarith),
      (div_le_iff₀ hden_pos).mpr (by linarith)⟩
  have hsh_bounds :
      (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) ≤
        chiQuotaRat q (tauIdx q s₃ idx) ∧
      chiQuotaRat q (tauIdx q s₃ idx) ≤
        (2 : ℚ) ^ (chiShift (chiQuotaRat q (tauIdx q s₃ idx)) + 1) := by
    unfold chiShift
    split_ifs <;> norm_num at * <;> constructor <;> linarith
  have hp_pos : (0 : ℚ) < (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) := by positivity
  have hwLo : 0 ≤ (2 : ℚ) - chiQuotaRat q (tauIdx q s₃ idx) /
      (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) := by
    have : chiQuotaRat q (tauIdx q s₃ idx) /
        (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) ≤ 2 := by
      rw [div_le_iff₀ hp_pos]
      have hp1 := hsh_bounds.2
      rw [pow_succ'] at hp1
      exact hp1
    linarith
  have hwHi : 0 ≤ chiQuotaRat q (tauIdx q s₃ idx) /
      (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) - 1 := by
    have : 1 ≤ chiQuotaRat q (tauIdx q s₃ idx) /
        (2 : ℚ) ^ chiShift (chiQuotaRat q (tauIdx q s₃ idx)) :=
      (one_le_div hp_pos).mpr hsh_bounds.1
    linarith
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact mul_nonneg hdT hwLo
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg hdT hwHi
    · exact le_rfl

theorem stepRowAvg_mono (u : ℕ) {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hu : u = 16 ∨ u = 32) (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (V₁ V₂ : ℕ → ℚ)
    (hcard8 : b = 0 → (Finset.univ.filter fun h : Fin q => ((rn h).atSlot 3).live = true).card ≤ 8)
    (hle : ∀ r' ≤ 48, V₁ r' ≤ V₂ r') (r : ℕ) :
    stepRowAvg u b st m t rn V₁ r ≤ stepRowAvg u b st m t rn V₂ r := by
  have hana_nn : ∀ (s₃ : ℕ) (v_q : Fin 4), 0 ≤ analyticQuotaU u q s₃ v_q := fun s₃ v_q => by
    unfold analyticQuotaU
    have h0 := quotaStepWt_nonneg_u hu hq2 hq28 s₃ (idx := 0) (by norm_num) v_q
    have h1 := quotaStepWt_nonneg_u hu hq2 hq28 s₃ (idx := 1) (by norm_num) v_q
    have h2 := quotaStepWt_nonneg_u hu hq2 hq28 s₃ (idx := 2) (by norm_num) v_q
    have h3 := quotaStepWt_nonneg_u hu hq2 hq28 s₃ (idx := 3) (by norm_num) v_q
    linarith
  unfold stepRowAvg
  by_cases hb3 : b = 3
  · simp only [if_pos hb3]
    refine Finset.sum_le_sum fun v_q _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hana_nn _ v_q)
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun z _ => rowV2_mono 3 m r v_q.val rn z V₁ V₂
        (fun h0 => by cases h0) hle)
      (by positivity)
  · simp only [if_neg hb3]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun z _ => rowV2_mono b m r 0 rn z V₁ V₂ hcard8 hle)
      (by positivity)

theorem stepRowAvg_const (u : ℕ) {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {b : ℕ} (hb : b < 11) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (C : ℚ)
    (hcard8 : b = 0 → (Finset.univ.filter fun h : Fin q => ((rn h).atSlot 3).live = true).card ≤ 8) :
    stepRowAvg u b st m t rn (fun _ => C) = fun _ => blockLinProb b rn * C := by
  funext r
  unfold stepRowAvg
  by_cases hb3 : b = 3
  · subst hb3
    rw [if_pos rfl]
    simp_rw [rowV2_const (by norm_num : 3 < 11) m r _ rn _ C (fun h0 => by cases h0),
      ← Finset.sum_mul, mul_div_right_comm]
    change (∑ v_q : Fin 4,
      analyticQuotaU u q (min q (st.k + st.x + st.y + st.h + st.w + t)) v_q) *
        (blockLinProb 3 rn * C) = blockLinProb 3 rn * C
    have hsum1 : (∑ v_q : Fin 4,
        analyticQuotaU u q (min q (st.k + st.x + st.y + st.h + st.w + t)) v_q) = 1 := by
      -- sum of the 4 analyticQuotaU entries telescopes `T_0 - T_4 = 1 - 0 = 1`
      let s₃ := min q (st.k + st.x + st.y + st.h + st.w + t)
      have hstep : ∀ idx < 4,
          (∑ v_q : Fin 4, quotaStepWt u q s₃ idx v_q) =
            pairTailBound u q idx - pairTailBound u q (idx + 1) := by
        intro idx _
        have hχ_bounds : (1 : ℚ) ≤ chiQuotaRat q (tauIdx q s₃ idx) ∧
            chiQuotaRat q (tauIdx q s₃ idx) ≤ 8 := by
          unfold chiQuotaRat
          have hτ_le : tauIdx q s₃ idx ≤ q / 2 := by
            unfold tauIdx; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
          have hτ_ge1 : 1 ≤ tauIdx q s₃ idx := by
            unfold tauIdx
            split_ifs
            · omega
            · exact le_min (by omega) (le_trans (le_max_left 1 _) (Nat.le_add_right _ _))
          have hden_pos : (0 : ℚ) < (q : ℚ) + 30 * (tauIdx q s₃ idx : ℚ) := by positivity
          have h2τq : (2 : ℚ) * (tauIdx q s₃ idx : ℚ) ≤ (q : ℚ) := by
            have : 2 * tauIdx q s₃ idx ≤ q := by omega
            exact_mod_cast this
          have h1τq : (1 : ℚ) ≤ (tauIdx q s₃ idx : ℚ) := by exact_mod_cast hτ_ge1
          have hq2q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
          have hq28q : (q : ℚ) ≤ 28 := by exact_mod_cast hq28
          exact ⟨(one_le_div hden_pos).mpr (by linarith),
            (div_le_iff₀ hden_pos).mpr (by linarith)⟩
        have hsh_lt3 : chiShift (chiQuotaRat q (tauIdx q s₃ idx)) < 3 := by
          unfold chiShift; split_ifs <;> omega
        rw [Fin.sum_univ_four]
        unfold quotaStepWt
        try dsimp only
        generalize hcs : chiShift (chiQuotaRat q (tauIdx q s₃ idx)) = sh at hsh_lt3
        interval_cases sh <;> simp <;> ring
      unfold analyticQuotaU
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hstep 0 (by norm_num), hstep 1 (by norm_num), hstep 2 (by norm_num), hstep 3 (by norm_num)]
      have hT0 : pairTailBound u q 0 = 1 := if_pos rfl
      have hT4 : pairTailBound u q 4 = 0 := by
        unfold pairTailBound; rw [if_neg (by norm_num), if_pos le_rfl]
      rw [hT0, hT4]
      try ring
    rw [hsum1, one_mul]
  · rw [if_neg hb3]
    simp_rw [rowV2_const hb m r 0 rn _ C hcard8, ← Finset.sum_mul, mul_div_right_comm]
    try rfl

theorem stepRowAvg_add' (u : ℕ) {q : ℕ} (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (V₁ V₂ : ℕ → ℚ) :
    stepRowAvg u b st m t rn (fun r' => V₁ r' + V₂ r') =
      fun r => stepRowAvg u b st m t rn V₁ r + stepRowAvg u b st m t rn V₂ r :=
  funext (stepRowAvg_add u b st m t rn V₁ V₂)

theorem stepRowAvg_mul' (u : ℕ) {q : ℕ} (b : ℕ) (st : Mix.State) (m t : ℕ)
    (rn : Fin q → Reentry.Run) (c : ℚ) (V : ℕ → ℚ) :
    stepRowAvg u b st m t rn (fun r' => c * V r') =
      fun r => c * stepRowAvg u b st m t rn V r :=
  funext (stepRowAvg_mul u b st m t rn c V)

theorem prefixApply_add (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (V₁ V₂ : ℕ → ℚ) :
    prefixApply u K Rp (fun r' => V₁ r' + V₂ r') =
      fun r' => prefixApply u K Rp V₁ r' + prefixApply u K Rp V₂ r' := by
  induction j generalizing V₁ V₂ with
  | zero => rfl
  | succ j ih =>
      rw [prefixApply, prefixApply, prefixApply]
      rw [stepRowAvg_add']
      exact ih _ _ _

theorem prefixApply_mul (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (c : ℚ) (V : ℕ → ℚ) :
    prefixApply u K Rp (fun r' => c * V r') =
      fun r' => c * prefixApply u K Rp V r' := by
  induction j generalizing V with
  | zero => rfl
  | succ j ih =>
      rw [prefixApply, prefixApply]
      rw [stepRowAvg_mul']
      exact ih _ _

theorem prefixApply_zero_fn (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) :
    prefixApply u K Rp (fun _ => (0 : ℚ)) = fun _ => 0 := by
  simpa using prefixApply_mul u K Rp 0 (fun _ => 0)

theorem prefixApply_sum {ι : Type} (S : Finset ι) (u : ℕ) {q j : ℕ} (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (V : ι → ℕ → ℚ) (r : ℕ) :
    (∑ x ∈ S, prefixApply u K Rp (V x) r) =
      prefixApply u K Rp (fun r' => ∑ x ∈ S, V x r') r := by
  letI : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty =>
      simp [prefixApply_zero_fn]
  | @insert x S hx ih =>
      simp only [Finset.sum_insert hx, ih]
      exact (congrFun (prefixApply_add u K Rp (V x) (fun r' => ∑ y ∈ S, V y r')) r).symm

theorem prefixApply_mono (u : ℕ) (hu : u = 16 ∨ u = 32)
    {q j : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (hvp : ValidPrefix u K Rp)
    (V₁ V₂ : ℕ → ℚ) (hle : ∀ r' ≤ 48, V₁ r' ≤ V₂ r') {r : ℕ} (hr : r ≤ 48) :
    prefixApply u K Rp V₁ r ≤ prefixApply u K Rp V₂ r := by
  induction j generalizing V₁ V₂ with
  | zero => exact hle r hr
  | succ j ih =>
      let Rp_pre : Fin j → Fin q → Reentry.Run :=
        fun b => Rp ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
      have hheq : ∀ b' : Fin 11, b'.val < j → extRun Rp b' = extRun Rp_pre b' := by
        intro b' hb'
        funext h
        unfold extRun
        rw [dif_pos (Nat.lt_succ_of_lt hb'), dif_pos hb']
      have hvp_pre : ValidPrefix u K Rp_pre := by
        refine ⟨by have := hvp.1; omega, hvp.2.1, fun b => ?_⟩
        have hb1 := hvp.2.2 ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
        have hgb : recStatus K (extRun Rp) b.val = recStatus K (extRun Rp_pre) b.val :=
          recStatus_congr_prefix K _ _ (b.isLt.le.trans (by have := hvp.1; omega))
            (fun b' hb' => hheq b' (lt_trans hb' b.isLt))
        try dsimp only at hb1 ⊢
        rwa [← hgb]
      have hb0_cap := (validPrefix_k_le_eight hvp).2 ⟨j, Nat.lt_succ_self j⟩
      unfold prefixApply
      try dsimp only
      exact ih Rp_pre hvp_pre _ _
        (fun r' _ => stepRowAvg_mono u hq2 hq28 hu j _ _ _ _ V₁ V₂ hb0_cap hle r')

theorem prefixApply_nonneg (u : ℕ) (hu : u = 16 ∨ u = 32)
    {q j : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (K : Finset (Fin q))
    (Rp : Fin j → Fin q → Reentry.Run) (hvp : ValidPrefix u K Rp)
    (V : ℕ → ℚ) (hnn : ∀ r' ≤ 48, 0 ≤ V r') {r : ℕ} (hr : r ≤ 48) :
    0 ≤ prefixApply u K Rp V r := by
  have h0 := prefixApply_zero_fn u K Rp
  rw [← congrFun h0 r]
  exact prefixApply_mono u hu hq2 hq28 K Rp hvp (fun _ => 0) V hnn hr

theorem prefixApply_const (u : ℕ) {q j : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (K : Finset (Fin q)) (Rp : Fin j → Fin q → Reentry.Run) (hvp : ValidPrefix u K Rp)
    (C : ℚ) (r : ℕ) :
    prefixApply u K Rp (fun _ => C) r =
      (∏ b : Fin j, blockLinProb b.val (Rp b)) * C := by
  induction j generalizing C with
  | zero => simp [prefixApply]
  | succ j ih =>
      let Rp_pre : Fin j → Fin q → Reentry.Run :=
        fun b => Rp ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
      have hheq : ∀ b' : Fin 11, b'.val < j → extRun Rp b' = extRun Rp_pre b' := by
        intro b' hb'
        funext h
        unfold extRun
        rw [dif_pos (Nat.lt_succ_of_lt hb'), dif_pos hb']
      have hvp_pre : ValidPrefix u K Rp_pre := by
        refine ⟨by have := hvp.1; omega, hvp.2.1, fun b => ?_⟩
        have hb1 := hvp.2.2 ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
        have hgb : recStatus K (extRun Rp) b.val = recStatus K (extRun Rp_pre) b.val :=
          recStatus_congr_prefix K _ _ (b.isLt.le.trans (by have := hvp.1; omega))
            (fun b' hb' => hheq b' (lt_trans hb' b.isLt))
        try dsimp only at hb1 ⊢
        rwa [← hgb]
      have hj11 : j < 11 := by have := hvp.1; omega
      have hb0_cap := (validPrefix_k_le_eight hvp).2 ⟨j, Nat.lt_succ_self j⟩
      unfold prefixApply
      try dsimp only
      rw [stepRowAvg_const u hq2 hq28 hj11 _ _ _ _ C hb0_cap,
        ih Rp_pre hvp_pre (blockLinProb j (Rp ⟨j, Nat.lt_succ_self j⟩) * C),
        Fin.prod_univ_castSucc]
      dsimp only [Rp_pre, Fin.val_castSucc, Fin.last]
      rw [show (∏ i : Fin j, blockLinProb (↑i) (Rp i.castSucc)) =
        ∏ b : Fin j, blockLinProb (↑b) (Rp ⟨↑b, Nat.lt_succ_of_lt b.isLt⟩) from rfl]
      ring

/-! ### Section 3: Complete 11-Block Retained Record Leaves and First-Discard Scalar Leaves -/

end StepsR
end
end Uniform2754.ChainDetailed.Product
