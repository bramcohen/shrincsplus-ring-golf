import Uniform2752FinalPProductStepsR3
/-!
Statement and proofs; built by the lead before landing.

Part 4 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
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

/-- 11-block `Moment.fee` peeling theorem: peels `m_from` and `θ_from` from block `j` to `11`
    into `foldRowFrom` via `binFee`, `fee_sigma0_split`, and `laneTheta_cl_le`. -/
theorem fee_peel_from {u q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (hvp : ValidPrefix u K R) (ys : Reentry.Strip (Fin q))
    (v_q k_end : ℕ) {g_val : ℚ} (hg : 0 ≤ g_val) :
    let k₁ := (Finset.univ.filter fun h : Fin q => ((R 0 h).atSlot 3).live = true).card
    let E_from (j : ℕ) : ℕ :=
      ∑ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val),
        (noncentralActCount K R b - RankStep.wideCount (R b))
    let m_from (j : ℕ) : ℚ :=
      ∏ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val),
        ((Reentry.Frame.outcome b.val (R b) (ys b) : ℚ) / (Paths.radix b.val : ℚ))
    let st_from (j : ℕ) : ℚ :=
      if j = 0 then Reentry.sigma0 k₁ * (2 : ℚ) ^ v_q
      else if j ≤ 3 then (2 : ℚ) ^ v_q else 1
    let θ_from (j r' : ℕ) : ℚ :=
      if ¬ (∀ b : Fin 11, j ≤ b.val → Reentry.ChainBins.retained (R b)) then 0
      else laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from j : ℤ))) * st_from j
    ∀ j ≤ 11, ∀ r' : ℕ,
      Moment.fee (θ_from j r') (m_from j * g_val) ≤
        foldRowFrom R K ys v_q (fun r'' => Moment.fee (laneTheta q k_end r'') g_val) j r' := by
  try dsimp only
  let k₁ := (Finset.univ.filter fun h : Fin q => ((R 0 h).atSlot 3).live = true).card
  let E_from (j : ℕ) : ℕ :=
    ∑ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val),
      (noncentralActCount K R b - RankStep.wideCount (R b))
  let m_from (j : ℕ) : ℚ :=
    ∏ b ∈ (Finset.univ : Finset (Fin 11)).filter (fun b => j ≤ b.val),
      ((Reentry.Frame.outcome b.val (R b) (ys b) : ℚ) / (Paths.radix b.val : ℚ))
  let st_from (j : ℕ) : ℚ :=
    if j = 0 then Reentry.sigma0 k₁ * (2 : ℚ) ^ v_q
    else if j ≤ 3 then (2 : ℚ) ^ v_q else 1
  let θ_from (j r' : ℕ) : ℚ :=
    if ¬ (∀ b : Fin 11, j ≤ b.val → Reentry.ChainBins.retained (R b)) then 0
    else laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from j : ℤ))) * st_from j
  have hR_ext : extRun R = R := extRun_eleven R
  have hb0_cap := (validPrefix_k_le_eight hvp).2
  have hk₁_le8 : k₁ ≤ 8 := hb0_cap ⟨0, by norm_num⟩ rfl
  have hm_nn : ∀ j : ℕ, 0 ≤ m_from j := fun j =>
    Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hst_nn : ∀ j : ℕ, 0 ≤ st_from j := by
    intro j; dsimp only [st_from]; split_ifs
    · exact mul_nonneg (sigma0_nonneg_root _) (by positivity)
    · positivity
    · norm_num
  have hθ_nn : ∀ j r', 0 ≤ θ_from j r' := by
    intro j r'; dsimp only [θ_from]; split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (mul_nonneg (laneTheta_nonneg q k_end r') (zpow_nonneg (by norm_num) _))
          (hst_nn j)
  have hwide_le_m : ∀ b : Fin 11, RankStep.wideCount (R b) ≤ noncentralActCount K R b := by
    intro b
    unfold RankStep.wideCount noncentralActCount
    refine Finset.card_le_card fun h hh => ?_
    have hw : (R b h).wide = true := (mem_filter_iff.mp hh).2
    have hch : Reentry.Paired.Choice.plain (R b h) ∈
        Reentry.ChainBins.choices u b.val
          (Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h)) := by
      have h1 := (hvp.2.2 b).1 h
      rwa [hR_ext] at h1
    refine mem_filter_iff.mpr ⟨Finset.mem_univ h, ?_, ?_⟩
    · intro hcen
      rw [hcen] at hch
      have hnw := center_not_wide_of_mem_choices hch
      rw [hnw] at hw; cases hw
    · intro hdark
      rw [hdark] at hw; cases hw
  have hb0_m0 : noncentralActCount K R ⟨0, by norm_num⟩ = 0 ∧
      RankStep.wideCount (R ⟨0, by norm_num⟩) = 0 := by
    have hm0 : noncentralActCount K R ⟨0, by norm_num⟩ = 0 := by
      unfold noncentralActCount
      rw [Finset.card_eq_zero, filter_eq_empty_iff']
      intro h _ ⟨hnc, hnd⟩
      have hch := (hvp.2.2 ⟨0, by norm_num⟩).1 h
      rw [hR_ext] at hch
      exact hnd (blockZero_noncentral_dark rfl hnc hch)
    have hw0 : RankStep.wideCount (R ⟨0, by norm_num⟩) = 0 := by
      have := hwide_le_m ⟨0, by norm_num⟩
      omega
    exact ⟨hm0, hw0⟩
  show ∀ j ≤ 11, ∀ r' : ℕ,
    Moment.fee (θ_from j r') (m_from j * g_val) ≤
      foldRowFrom R K ys v_q (fun r'' => Moment.fee (laneTheta q k_end r'') g_val) j r'
  intro j hj11
  induction hj11 using Nat.decreasingInduction with
  | self =>
      intro r'
      have hemp : (Finset.univ : Finset (Fin 11)).filter (fun b => 11 ≤ b.val) = ∅ := by
        ext b; simp [Nat.not_le.mpr b.isLt]
      have hall11 : ∀ b : Fin 11, 11 ≤ b.val → Reentry.ChainBins.retained (R b) :=
        fun b hb => (Nat.not_le.mpr b.isLt hb).elim
      have hE11 : E_from 11 = 0 := by dsimp only [E_from]; rw [hemp, Finset.sum_empty]
      have hm11 : m_from 11 = 1 := by dsimp only [m_from]; rw [hemp, Finset.prod_empty]
      have hst11 : st_from 11 = 1 := by dsimp only [st_from]; norm_num
      have hθ11 : θ_from 11 r' = laneTheta q k_end r' := by
        dsimp only [θ_from]
        rw [if_neg (not_not.mpr hall11), hE11, hst11]
        simp
      rw [hθ11, hm11, one_mul, foldRowFrom_eleven]
  | of_succ j hj ih =>
      intro r'
      let b : Fin 11 := ⟨j, hj⟩
      let N := Paths.radix j
      let F := Reentry.Frame.outcome j (R b) (ys b)
      let z₁ := m_from (j + 1) * g_val
      have hz₁ : 0 ≤ z₁ := mul_nonneg (hm_nn (j + 1)) hg
      have hlim := Paths.limits j
      have hF_le : F ≤ N := Uniform2754.ChainActive.bounded (R b) (ys b)
      have hins : (Finset.univ : Finset (Fin 11)).filter (fun b' => j ≤ b'.val) =
          insert b ((Finset.univ : Finset (Fin 11)).filter (fun b' => j + 1 ≤ b'.val)) := by
        ext b'
        simp only [mem_filter_iff, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        dsimp only [b]
        omega
      have hnot : b ∉ (Finset.univ : Finset (Fin 11)).filter (fun b' => j + 1 ≤ b'.val) := by
        simp [b]
      have hm_split : m_from j * g_val = ((F : ℚ) / (N : ℚ)) * z₁ := by
        dsimp only [m_from, z₁, F, N]
        rw [hins, Finset.prod_insert hnot, mul_assoc]
      have hE_split : E_from j =
          (noncentralActCount K R b - RankStep.wideCount (R b)) + E_from (j + 1) := by
        dsimp only [E_from]
        rw [hins, Finset.sum_insert hnot]
      rw [foldRowFrom_step _ _ _ _ _ hj, hm_split]
      by_cases hret_b : ¬ Reentry.ChainBins.retained (R b)
      · -- Block `j` is not retained: `θ_from j r' = 0` and continuation switches to lane 0
        have hnall : ¬ (∀ b' : Fin 11, j ≤ b'.val → Reentry.ChainBins.retained (R b')) :=
          fun hall => hret_b (hall b le_rfl)
        have hθ0 : θ_from j r' = 0 := if_pos hnall
        have hθ_next0 : θ_from (j + 1) 0 = 0 := by
          dsimp only [θ_from]
          split_ifs
          all_goals first
            | rfl
            | (have hl0 : laneTheta q k_end 0 = 0 := if_pos (Or.inl rfl)
               rw [hl0, zero_mul, zero_mul])
        rw [hθ0, Draw2754P.DiagLemmas.fee_zero
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz₁)]
        unfold rowV2
        rw [if_pos hret_b]
        have hih0 := ih 0
        rw [hθ_next0, Draw2754P.DiagLemmas.fee_zero hz₁] at hih0
        exact mul_le_mul_of_nonneg_left hih0
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · -- Block `j` is retained
        have hret_b' : Reentry.ChainBins.retained (R b) := Classical.not_not.mp hret_b
        by_cases hsuf : ¬ (∀ b' : Fin 11, j + 1 ≤ b'.val → Reentry.ChainBins.retained (R b'))
        · -- Suffix `≥ j + 1` is not retained: `θ_from j r' = 0` and `θ_from (j + 1) r'' = 0` for all `r''`
          have hnall : ¬ (∀ b' : Fin 11, j ≤ b'.val → Reentry.ChainBins.retained (R b')) :=
            fun hall => hsuf (fun b' hb' => hall b' (by omega))
          have hθ0 : θ_from j r' = 0 := if_pos hnall
          rw [hθ0, Draw2754P.DiagLemmas.fee_zero
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz₁)]
          have hih_const : ∀ r'' ≤ 48,
              z₁ ≤ foldRowFrom R K ys v_q
                (fun r3 => Moment.fee (laneTheta q k_end r3) g_val) (j + 1) r'' := by
            intro r'' _
            have hθ_next0 : θ_from (j + 1) r'' = 0 := if_pos hsuf
            have h1 := ih r''
            rwa [hθ_next0, Draw2754P.DiagLemmas.fee_zero hz₁] at h1
          rw [← rowV2_const hj (noncentralActCount K R b) r' (if j = 3 then v_q else 0)
            (R b) (ys b) z₁ (fun h0 => hb0_cap ⟨j, hj⟩ h0)]
          exact rowV2_mono j _ r' _ (R b) (ys b) (fun _ => z₁) _
            (fun h0 => hb0_cap ⟨j, hj⟩ h0) hih_const
        · -- Both block `j` and suffix `≥ j + 1` are retained
          have hsuf' : ∀ b' : Fin 11, j + 1 ≤ b'.val → Reentry.ChainBins.retained (R b') :=
            Classical.not_not.mp hsuf
          have hall_j : ∀ b' : Fin 11, j ≤ b'.val → Reentry.ChainBins.retained (R b') := by
            intro b' hb'
            rcases eq_or_lt_of_le hb' with heq | hlt
            · have hbeq : b' = b := Fin.ext heq.symm
              rwa [hbeq]
            · exact hsuf' b' (by omega)
          have hbin := binFee hlim.1 hlim.2 hF_le (hθ_nn j r') hz₁
          rw [mul_comm z₁ ((F : ℚ) / (N : ℚ))] at hbin
          refine hbin.trans ?_
          unfold rowV2
          rw [if_neg hret_b]
          by_cases hj0 : j = 0
          · -- Block `0`: `binFee` + `fee_sigma0_split` + `laneTheta_cl_le`
            subst hj0
            rw [if_pos rfl]
            have hk₁_ge1 : 1 ≤ k₁ := by
              obtain ⟨h₀, hh₀⟩ := hret_b'.2.2
              exact Finset.card_pos.mpr ⟨h₀, mem_filter_iff.mpr ⟨Finset.mem_univ h₀, hh₀⟩⟩
            have hE01 : E_from 0 = E_from 1 := by
              rw [hE_split]
              dsimp only [b]
              rw [hb0_m0.1, hb0_m0.2]
              simp
            have hst01 : st_from 0 = Reentry.sigma0 k₁ * st_from 1 := by
              dsimp only [st_from]; norm_num
            have hθ0_eq : θ_from 0 r' =
                Reentry.sigma0 k₁ *
                  (laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1) := by
              dsimp only [θ_from]
              rw [if_neg (not_not.mpr hall_j), hE01, hst01]
              try ring
            refine Finset.sum_le_sum fun jb _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
            rw [hθ0_eq]
            let baseθ : ℚ :=
              (2 : ℚ) ^ jb * (laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1)
            have hbaseθ_nn : 0 ≤ baseθ :=
              mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg (laneTheta_nonneg q k_end r')
                  (zpow_nonneg (by norm_num) _)) (hst_nn 1))
            have harg_rw : (2 : ℚ) ^ jb *
                (Reentry.sigma0 k₁ *
                  (laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1)) =
                Reentry.sigma0 k₁ * baseθ := by
              dsimp only [baseθ]; ring
            rw [harg_rw]
            obtain ⟨hlo_nn, hhi_nn, _, _, hsig_le⟩ :=
              fee_sigma0_split hk₁_ge1 hk₁_le8 hbaseθ_nn hz₁
            refine hsig_le.trans ?_
            have hshift_le : ∀ d : ℤ,
                Moment.fee ((2 : ℚ) ^ d * baseθ) z₁ ≤
                  foldRowFrom R K ys v_q
                    (fun r3 => Moment.fee (laneTheta q k_end r3) g_val) 1
                    (cl r' ((jb : ℤ) + d)) := by
              intro d
              have hθ1_cl : θ_from 1 (cl r' ((jb : ℤ) + d)) ≤ (2 : ℚ) ^ d * baseθ := by
                dsimp only [θ_from, baseθ]
                rw [if_neg (not_not.mpr hsuf')]
                have hcl := laneTheta_cl_le q k_end r' ((jb : ℤ) + d)
                have hpow_add : (2 : ℚ) ^ ((jb : ℤ) + d) = (2 : ℚ) ^ jb * (2 : ℚ) ^ d := by
                  rw [zpow_add₀ (by norm_num), zpow_natCast]
                rw [hpow_add] at hcl
                have hfac_nn : 0 ≤ ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1 :=
                  mul_nonneg (zpow_nonneg (by norm_num) _) (hst_nn 1)
                calc laneTheta q k_end (cl r' ((jb : ℤ) + d)) *
                      ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1
                    = laneTheta q k_end (cl r' ((jb : ℤ) + d)) *
                        (((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1) := by ring
                  _ ≤ (((2 : ℚ) ^ jb * (2 : ℚ) ^ d) * laneTheta q k_end r') *
                        (((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1) :=
                      mul_le_mul_of_nonneg_right hcl hfac_nn
                  _ = (2 : ℚ) ^ d * ((2 : ℚ) ^ jb *
                        (laneTheta q k_end r' * ((2 : ℚ) ^ (-(E_from 1 : ℤ))) * st_from 1)) := by
                      ring
              exact (Draw2754P.DiagLemmas.fee_antitone
                (hθ_nn 1 (cl r' ((jb : ℤ) + d))) hθ1_cl hz₁).trans (ih _)
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hshift_le (sigmaShift k₁)) hlo_nn)
              (mul_le_mul_of_nonneg_left (hshift_le (sigmaShift k₁ + 1)) hhi_nn)
          · -- Blocks `1 ≤ j ≤ 10`: `binFee` + `laneTheta_cl_le`
            rw [if_neg hj0]
            let m_b := noncentralActCount K R b
            let e_b := RankStep.wideCount (R b)
            let vsh : ℕ := if j = 3 then v_q else 0
            have heb_le : e_b ≤ m_b := hwide_le_m b
            have hst_split : st_from j = (2 : ℚ) ^ vsh * st_from (j + 1) := by
              dsimp only [st_from, vsh]
              rw [if_neg hj0, if_neg (Nat.succ_ne_zero j)]
              by_cases hj3 : j = 3
              · subst hj3; norm_num
              · rw [if_neg hj3]
                by_cases hle3 : j ≤ 3
                · have hle2 : j + 1 ≤ 3 := by omega
                  rw [if_pos hle3, if_pos hle2]; norm_num
                · have hnle : ¬ (j + 1 ≤ 3) := by omega
                  rw [if_neg hle3, if_neg hnle]; norm_num
            refine Finset.sum_le_sum fun jb _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (by positivity))
            let d_sh : ℤ := (jb : ℤ) + (e_b : ℤ) - (m_b : ℤ) + (vsh : ℤ)
            have hθ_next_cl : θ_from (j + 1) (cl r' d_sh) ≤ (2 : ℚ) ^ jb * θ_from j r' := by
              dsimp only [θ_from]
              rw [if_neg (not_not.mpr hsuf'), if_neg (not_not.mpr hall_j), hE_split, hst_split]
              have hcl := laneTheta_cl_le q k_end r' d_sh
              have hexp_eq :
                  (2 : ℚ) ^ d_sh * (2 : ℚ) ^ (-(E_from (j + 1) : ℤ)) =
                  (2 : ℚ) ^ jb *
                    ((2 : ℚ) ^ (-((((m_b - e_b : ℕ) + E_from (j + 1) : ℕ)) : ℤ)) *
                      (2 : ℚ) ^ vsh) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
                  ← zpow_natCast 2 jb, ← zpow_natCast 2 vsh,
                  ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
                  ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
                congr 1
                dsimp only [d_sh]
                omega
              have hfac_nn : 0 ≤ ((2 : ℚ) ^ (-(E_from (j + 1) : ℤ))) * st_from (j + 1) :=
                mul_nonneg (zpow_nonneg (by norm_num) _) (hst_nn (j + 1))
              calc laneTheta q k_end (cl r' d_sh) *
                    ((2 : ℚ) ^ (-(E_from (j + 1) : ℤ))) * st_from (j + 1)
                  = laneTheta q k_end (cl r' d_sh) *
                      (((2 : ℚ) ^ (-(E_from (j + 1) : ℤ))) * st_from (j + 1)) := by ring
                _ ≤ ((2 : ℚ) ^ d_sh * laneTheta q k_end r') *
                      (((2 : ℚ) ^ (-(E_from (j + 1) : ℤ))) * st_from (j + 1)) :=
                    mul_le_mul_of_nonneg_right hcl hfac_nn
                _ = laneTheta q k_end r' *
                      ((2 : ℚ) ^ d_sh * (2 : ℚ) ^ (-(E_from (j + 1) : ℤ))) *
                      st_from (j + 1) := by ring
                _ = (2 : ℚ) ^ jb *
                      (laneTheta q k_end r' *
                        (2 : ℚ) ^ (-(((m_b - e_b + E_from (j + 1) : ℕ) : ℤ))) *
                        ((2 : ℚ) ^ vsh * st_from (j + 1))) := by
                    rw [hexp_eq]; ring
            exact (Draw2754P.DiagLemmas.fee_antitone
              (hθ_nn (j + 1) (cl r' d_sh)) hθ_next_cl hz₁).trans (ih _)

/-- Base Case (`j = 11`) of the stopped-tree induction: bounds any complete 11-block valid plain-run
    record `R` by `prefixFactor k K R * prefixApply u K R (scaledCst k q Oe 11 s₁₁) r`. -/
theorem complete_record_leaf_le {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (Oe : ExactOffers) (hOe_nn : OffersNonneg Oe)
    (z : Reentry.Core k) {K : Finset (Fin q)} (hK1 : 1 ≤ K.card)
    (R : Fin 11 → Fin q → Reentry.Run) (hvp : ValidPrefix (Event.width k) K R)
    {r : ℕ} (hr : r ≤ 48) :
    (∑ a ∈ Fintype.piFinset (recSet k z K (extRun R) 11),
      (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
    prefixFactor k K R *
      prefixApply (Event.width k) K R
        (scaledCst k q Oe 11 (statusToMix 11 (recStatus K (extRun R) 11))) r := by
  let u := Event.width k
  let v := Reentry.coreWord k z
  have hu_16_32 := width_16_or_32 hk
  rw [extRun_eleven R]
  by_cases hne : ∀ h : Fin q, (recSet k z K R 11 h).Nonempty
  · let s₁₁ := statusToMix 11 (recStatus K R 11)
    let k₁ := (Finset.univ.filter fun h : Fin q => ((R 0 h).atSlot 3).live = true).card
    let E₀ : ℕ := ∑ b : Fin 11, (noncentralActCount K R b - RankStep.wideCount (R b))
    let m_R (ys : Reentry.Strip (Fin q)) : ℚ :=
      ∏ b : Fin 11, ((Reentry.Frame.outcome b.val (R b) (ys b) : ℚ) / (Paths.radix b.val : ℚ))
    let θ₀ : ℚ :=
      if ∀ b : Fin 11, Reentry.ChainBins.retained (R b) then
        laneTheta q s₁₁.k r * ((2 : ℚ) ^ (-(E₀ : ℤ))) * Reentry.sigma0 k₁
      else 0
    have hθ₀_nn : 0 ≤ θ₀ := by
      dsimp only [θ₀]
      split_ifs
      · exact mul_nonneg (mul_nonneg (laneTheta_nonneg q s₁₁.k r) (zpow_nonneg (by norm_num) _))
          (sigma0_nonneg_root k₁)
      · exact le_rfl
    have hm_R_nn : ∀ ys, 0 ≤ m_R ys := fun _ =>
      Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- On `piFinset (recSet 11)`, `suffixMass` = `m_R ys` and `blockThetaV2` yields `θ₀ * chiQuota`
    have ha_score : ∀ a ∈ Fintype.piFinset (recSet k z K R 11),
        (suffixScoreAtV2 k a v 0 r : ℚ) =
          Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
            (Reentry.guardLaw (Fin q)).ev fun col =>
              Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
                (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col)) := by
      intro a ha
      have hm_all : ∀ (b : Fin 11) (h : Fin q),
          Reentry.Models (Reentry.routeOf k (a h))
            (Contacts.fromRoute v) (4 * b.val) (R b h) :=
        fun b h => ((mem_recSet_eleven_iff k z K R h (a h)).mp (Fintype.mem_piFinset.mp ha h)).2 b
      rw [suffixScoreAtV2_zero_coe]
      refine congrArg Reentry.avg (funext fun ys => ?_)
      have hms := suffixMass_eq_prod_from k a z R hm_all ys 0 (Nat.zero_le 11)
      have hfilt0 : (Finset.univ : Finset (Fin 11)).filter (fun b => 0 ≤ b.val) = Finset.univ := by
        ext b; simp
      rw [hfilt0] at hms
      have hff := fullFrom_iff_all_retained (Reentry.routeOf k ∘ a) v R hm_all
      have hk_end := count_end_eq_recStatus_k k z K R ha
      have hk₁_eq := count_four_eq_live_card (Reentry.routeOf k ∘ a) v (R 0) (hm_all 0)
      have hE_eq := suffixEntries_zero_eq_sum k z K R ha
      have hfee_eq : ∀ col,
          Moment.fee (blockThetaV2 k q a v 0 r)
            (suffixMass k a v 0 ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col) =
          Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
            (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col) := by
        intro col
        rw [hms]
        congr 2
        unfold blockThetaV2
        by_cases hret_all : ∀ b : Fin 11, Reentry.ChainBins.retained (R b)
        · have hff_true : Reentry.fullFrom (Reentry.routeOf k ∘ a) (Contacts.fromRoute v) 0 :=
            hff.mpr hret_all
          dsimp only [θ₀]
          rw [if_pos hret_all]
          by_cases hr0 : r = 0
          · subst hr0
            rw [if_pos (Or.inl rfl)]
            have hl0 : laneTheta q s₁₁.k 0 = 0 := if_pos (Or.inl rfl)
            rw [hl0]; ring
          · rw [if_neg (by tauto)]
            unfold Reentry.stageFactor
            rw [if_pos rfl, hk_end, hk₁_eq, hE_eq]
            dsimp only [s₁₁, E₀, k₁]
            ring
        · have hff_false : ¬ Reentry.fullFrom (Reentry.routeOf k ∘ a) (Contacts.fromRoute v) 0 :=
            fun hf => hret_all (hff.mp hf)
          rw [if_pos (Or.inr hff_false)]
          dsimp only [θ₀]
          rw [if_neg hret_all, zero_mul]
      exact congrArg (Reentry.guardLaw (Fin q)).ev (funext hfee_eq)
    rw [Finset.sum_congr rfl ha_score]
    -- Swap `∑ a` and `Reentry.avg` over `ys : Strip (Fin q)`
    have hswap_avg :
        (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
          Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
            (Reentry.guardLaw (Fin q)).ev fun col =>
              Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
                (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col))) =
        Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
          ∑ a ∈ Fintype.piFinset (recSet k z K R 11),
            (Reentry.guardLaw (Fin q)).ev fun col =>
              Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
                (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col)) := by
      unfold Reentry.avg
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [hswap_avg]
    -- Apply `record_quota_fee_le` + `fee_peel_from` inside each `ys`, then average and bound leaf
    let w_R := recordWitness k z K R
    let normW : ℚ := ((rhoNN ^ witnessNPend w_R : ℚ≥0) : ℚ) / (witnessDen k w_R : ℚ)
    have hnormW_nn : 0 ≤ normW := div_nonneg (NNRat.coe_nonneg _) (NNRat.coe_nonneg _)
    let L_w (r' : ℕ) : ℚ :=
      normW * ∑ a' ∈ witnessSupport k w_R,
        (Reentry.guardLaw (Fin q)).ev fun col =>
          Moment.fee (laneTheta q s₁₁.k r')
            ((Reentry.guardData (Reentry.routeOf k ∘ a')).g v col)
    have hL_w_le : ∀ r' ≤ 48, L_w r' ≤ scaledCst k q Oe 11 s₁₁ r' := fun r' hr' =>
      witness_guard_le_cstPhysV2 k Oe (recordWitness_valid k z K R hne) hr'
    let Base_q : ℚ :=
      (∏ h : Fin q, Reentry.rootMass u K h) * recTotalPrice k K R *
        ((39 : ℚ) / 40) ^ quietSlotCount K R
    have hBase_nn : 0 ≤ Base_q := by
      dsimp only [Base_q]
      refine mul_nonneg (mul_nonneg ?_ (recTotalPrice_nonneg k K R)) (by positivity)
      exact Finset.prod_nonneg fun h _ => by unfold Reentry.rootMass; split_ifs <;> positivity
    have hper_ys : ∀ ys : Reentry.Strip (Fin q),
        (∑ a ∈ Fintype.piFinset (recSet k z K R 11),
          (Reentry.guardLaw (Fin q)).ev fun col =>
            Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
              (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col)) ≤
        Base_q *
          ∑ v_q : Fin 4,
            analyticQuotaU u q (seenAtThree K R) v_q *
              foldRowFrom R K ys v_q.val L_w 0 r := by
      intro ys
      have hrec := record_quota_fee_le k hq2 hq28 z hK1 R (θ₀ := θ₀) (z₀ := m_R ys)
        hθ₀_nn (hm_R_nn ys)
      refine hrec.trans (mul_le_mul_of_nonneg_left ?_ hBase_nn)
      refine Finset.sum_le_sum fun v_q _ => ?_
      have hana_nn : 0 ≤ analyticQuotaU u q (seenAtThree K R) v_q := by
        unfold analyticQuotaU
        have h0 := quotaStepWt_nonneg_u hu_16_32 hq2 hq28 (seenAtThree K R) (idx := 0) (by norm_num) v_q
        have h1 := quotaStepWt_nonneg_u hu_16_32 hq2 hq28 (seenAtThree K R) (idx := 1) (by norm_num) v_q
        have h2 := quotaStepWt_nonneg_u hu_16_32 hq2 hq28 (seenAtThree K R) (idx := 2) (by norm_num) v_q
        have h3 := quotaStepWt_nonneg_u hu_16_32 hq2 hq28 (seenAtThree K R) (idx := 3) (by norm_num) v_q
        linarith
      refine mul_le_mul_of_nonneg_left ?_ hana_nn
      -- Peel 11 blocks on each `(a', col)` via `fee_peel_from` at `j = 0`
      have hpeel_each : ∀ a' ∈ witnessSupport k w_R,
          (Reentry.guardLaw (Fin q)).ev (fun col =>
            Moment.fee ((2 : ℚ) ^ v_q.val * θ₀)
              (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a')).g v col)) ≤
          foldRowFrom R K ys v_q.val
            (fun r' => (Reentry.guardLaw (Fin q)).ev fun col =>
              Moment.fee (laneTheta q s₁₁.k r')
                ((Reentry.guardData (Reentry.routeOf k ∘ a')).g v col)) 0 r := by
        intro a' _
        unfold Short2755.Primary.RateAudit.Law.ev
        have hcol_le : ∀ col ∈ (Finset.univ : Finset (Fin q → PhysicalRanks.Column)),
            (Reentry.guardLaw (Fin q)).wt col *
              Moment.fee ((2 : ℚ) ^ v_q.val * θ₀)
                (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a')).g v col) ≤
            foldRowFrom R K ys v_q.val
              (fun r' => (Reentry.guardLaw (Fin q)).wt col *
                Moment.fee (laneTheta q s₁₁.k r')
                  ((Reentry.guardData (Reentry.routeOf k ∘ a')).g v col)) 0 r := by
          intro col _
          rw [congrFun (foldRowFrom_mul R K ys v_q.val ((Reentry.guardLaw (Fin q)).wt col) _
            (Nat.zero_le 11)) r]
          refine mul_le_mul_of_nonneg_left ?_ ((Reentry.guardLaw (Fin q)).pos col)
          have hp0 := fee_peel_from R K hvp ys v_q.val s₁₁.k
            ((Reentry.guardData (Reentry.routeOf k ∘ a')).obs v col) 0 (Nat.zero_le 11) r
          have hfilt0 : (Finset.univ : Finset (Fin 11)).filter (fun b => 0 ≤ b.val) =
              Finset.univ := by
            ext b; simp
          have hθ_match :
              (if ¬ (∀ b : Fin 11, 0 ≤ b.val → Reentry.ChainBins.retained (R b)) then 0
               else laneTheta q s₁₁.k r *
                 ((2 : ℚ) ^ (-((∑ b ∈ Finset.univ.filter (fun b : Fin 11 => 0 ≤ b.val),
                   (noncentralActCount K R b - RankStep.wideCount (R b)) : ℕ) : ℤ))) *
                 (if (0 : ℕ) = 0 then Reentry.sigma0 k₁ * (2 : ℚ) ^ v_q.val
                  else if (0 : ℕ) ≤ 3 then (2 : ℚ) ^ v_q.val else 1)) =
              (2 : ℚ) ^ v_q.val * θ₀ := by
            rw [hfilt0, if_pos rfl]
            dsimp only [θ₀, E₀, k₁]
            by_cases hall : ∀ b : Fin 11, Reentry.ChainBins.retained (R b)
            · have hall' : ∀ b : Fin 11, 0 ≤ b.val → Reentry.ChainBins.retained (R b) :=
                fun b _ => hall b
              rw [if_neg (not_not.mpr hall'), if_pos hall]
              try ring
            · have hnall' : ¬ (∀ b : Fin 11, 0 ≤ b.val → Reentry.ChainBins.retained (R b)) :=
                fun h => hall (fun b => h b (Nat.zero_le _))
              rw [if_pos hnall', if_neg hall, mul_zero]
          have hm_match :
              (∏ b ∈ Finset.univ.filter (fun b : Fin 11 => 0 ≤ b.val),
                ((Reentry.Frame.outcome b.val (R b) (ys b) : ℚ) / (Paths.radix b.val : ℚ))) =
              m_R ys := by
            rw [hfilt0]
          beta_reduce at hp0
          rwa [hθ_match, hm_match] at hp0
        refine (Finset.sum_le_sum hcol_le).trans (le_of_eq ?_)
        exact foldRowFrom_sum Finset.univ R K ys v_q.val _ (Nat.zero_le 11) r
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpeel_each) hnormW_nn).trans
        (le_of_eq ?_)
      rw [foldRowFrom_sum (witnessSupport k w_R) R K ys v_q.val _ (Nat.zero_le 11) r,
        ← congrFun (foldRowFrom_mul R K ys v_q.val normW _ (Nat.zero_le 11)) r]
      try rfl
    have havg_le :
        Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
          ∑ a ∈ Fintype.piFinset (recSet k z K R 11),
            (Reentry.guardLaw (Fin q)).ev fun col =>
              Moment.fee (θ₀ * Reentry.chiQuota q (Reentry.tau4 k a))
                (m_R ys * (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col)) ≤
        Base_q * prefixApply u K R L_w r := by
      unfold Reentry.avg
      refine (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun ys _ => hper_ys ys) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [← Finset.mul_sum, mul_div_assoc]
      have h1 : ∀ v_q : Fin 4,
          (∑ ys : Reentry.Strip (Fin q), foldRowFrom R K ys v_q.val L_w 0 r) /
            (Fintype.card (Reentry.Strip (Fin q)) : ℚ) =
          avgFoldFrom R K v_q.val L_w 0 r :=
        fun v_q => avg_foldRowFrom_eq R K v_q.val L_w 0 (Nat.zero_le 11) r
      simp_rw [h1]
      exact congrFun (sum_quota_avgFoldFrom_eq_prefixApply u R K L_w) r
    refine havg_le.trans ?_
    have hpre_le : prefixApply u K R L_w r ≤ prefixApply u K R (scaledCst k q Oe 11 s₁₁) r :=
      prefixApply_mono u hu_16_32 hq2 hq28 K R hvp L_w (scaledCst k q Oe 11 s₁₁) hL_w_le hr
    have hpre_nn : 0 ≤ prefixApply u K R (scaledCst k q Oe 11 s₁₁) r :=
      prefixApply_nonneg u hu_16_32 hq2 hq28 K R hvp (scaledCst k q Oe 11 s₁₁)
        (fun r' _ => div_nonneg (cstPhysV2_nonneg_all k q Oe hOe_nn 11 s₁₁ r') (by positivity))
        hr
    have hbase_le : Base_q ≤ prefixFactor k K R := by
      unfold prefixFactor
      rw [extRun_eleven R]
      dsimp only
      rw [Finset.prod_mul_distrib]
      dsimp only [Base_q, recTotalPrice, noncentralActCount]
      have hqd := quiet_discount_le_activations K R
      have hrm_nn : 0 ≤ (∏ h : Fin q, Reentry.rootMass u K h) * recTotalPrice k K R :=
        mul_nonneg
          (Finset.prod_nonneg fun h _ => by unfold Reentry.rootMass; split_ifs <;> positivity)
          (recTotalPrice_nonneg k K R)
      calc (∏ h : Fin q, Reentry.rootMass u K h) * recTotalPrice k K R *
              ((39 : ℚ) / 40) ^ quietSlotCount K R
          ≤ (∏ h : Fin q, Reentry.rootMass u K h) * recTotalPrice k K R *
              (((39 : ℚ) / 40) ^ (q - K.card) *
                ∏ b : Fin 11, rho ^ noncentralActCount K R b) :=
            mul_le_mul_of_nonneg_left hqd hrm_nn
        _ = _ := by
          dsimp only [u, recTotalPrice, noncentralActCount]
          ring
    exact (mul_le_mul_of_nonneg_left hpre_le hBase_nn).trans
      (mul_le_mul_of_nonneg_right hbase_le hpre_nn)
  · -- Empty slot: `piFinset = ∅`, LHS = 0 ≤ RHS
    obtain ⟨h₀, hh₀⟩ := Classical.not_forall.mp hne
    rw [Finset.not_nonempty_iff_eq_empty] at hh₀
    have hemp : Fintype.piFinset (recSet k z K R 11) = ∅ := by
      ext a
      simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
      intro hall
      have := hall h₀
      rw [hh₀] at this
      exact Finset.notMem_empty _ this
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (prefixFactor_nonneg k K R)
      (prefixApply_nonneg u hu_16_32 hq2 hq28 K R hvp _
        (fun r' _ => div_nonneg (cstPhysV2_nonneg_all k q Oe hOe_nn 11 _ r') (by positivity)) hr)

end StepsR
end
end Uniform2754.ChainDetailed.Product
