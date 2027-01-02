import Uniform2752FinalPProductStepsR2
/-!
Statement and proofs; built by the lead before landing.

Part 3 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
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

theorem blockThetaV2_zero_nonneg (k : Fin 3) (q : ℕ)
    (a : Fin q → Reentry.Core k) (v : Word44) (r : ℕ) :
    0 ≤ blockThetaV2 k q a v 0 r := by
  unfold blockThetaV2
  dsimp only
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (mul_nonneg (laneTheta_nonneg q _ r) (zpow_nonneg (by norm_num) _)) ?_
    unfold Reentry.stageFactor
    rw [if_pos rfl]
    exact mul_nonneg (sigma0_nonneg_root _) (chiQuota_nonneg _ _)

theorem suffixScoreAtV2_zero_coe (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (r : ℕ) :
    (suffixScoreAtV2 k a v 0 r : ℚ) =
      Reentry.avg (fun ys : Reentry.Strip (Fin q) =>
        (Reentry.guardLaw (Fin q)).ev fun col =>
          Moment.fee (blockThetaV2 k q a v 0 r)
            (suffixMass k a v 0 ys *
              (Reentry.guardData (Reentry.routeOf k ∘ a)).g v col)) := by
  change max 0 (Reentry.avg _) = _
  refine max_eq_right ?_
  unfold Reentry.avg
  refine div_nonneg (Finset.sum_nonneg fun ys _ => ?_) (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun col _ =>
    mul_nonneg ((Reentry.guardLaw (Fin q)).pos col)
      (fee_nonneg_of_nonneg (blockThetaV2_zero_nonneg k q a v r)
        (mul_nonneg (Lanes.massPos _) ((Reentry.guardData _).obs v col)))

theorem suffixScoreAtV2_le_zero_lane (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (r : ℕ) :
    (suffixScoreAtV2 k a v 0 r : ℚ) ≤ (suffixScoreAtV2 k a v 0 0 : ℚ) := by
  rw [suffixScoreAtV2_zero_coe, suffixScoreAtV2_zero_coe]
  have hth0 : blockThetaV2 k q a v 0 0 = 0 := by
    unfold blockThetaV2; exact if_pos (Or.inl rfl)
  rw [hth0]
  unfold Reentry.avg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ys _ => ?_) (Nat.cast_nonneg _)
  refine Reentry.ev_mono _ fun col => ?_
  exact Draw2754P.DiagLemmas.fee_antitone le_rfl (blockThetaV2_zero_nonneg k q a v r)
    (mul_nonneg (Lanes.massPos _) ((Reentry.guardData _).obs v col))

/-- Per-strip backward 11-block `rowV2` fold helper indexed by `rem = 11 - j`. -/
def foldRowAux {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, r' => L_end r'
  | rem + 1, r' =>
      let j := 11 - (rem + 1)
      if hj : j < 11 then
        rowV2 j (noncentralActCount K R ⟨j, hj⟩) r' (if j = 3 then v_q else 0)
          (R ⟨j, hj⟩) (ys ⟨j, hj⟩) (foldRowAux R K ys v_q L_end rem)
      else 0

/-- Per-strip backward `rowV2` fold from block `j ≤ 11` to `11`. -/
def foldRowFrom {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ℕ → ℚ) (j r' : ℕ) : ℚ :=
  foldRowAux R K ys v_q L_end (11 - j) r'

theorem foldRowFrom_eleven {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ℕ → ℚ) (r' : ℕ) :
    foldRowFrom R K ys v_q L_end 11 r' = L_end r' := rfl

theorem foldRowFrom_step {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ℕ → ℚ) {j : ℕ} (hj : j < 11) (r' : ℕ) :
    foldRowFrom R K ys v_q L_end j r' =
      rowV2 j (noncentralActCount K R ⟨j, hj⟩) r' (if j = 3 then v_q else 0)
        (R ⟨j, hj⟩) (ys ⟨j, hj⟩) (foldRowFrom R K ys v_q L_end (j + 1)) := by
  obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
  have hj_eq : 11 - (rem + 1) = j := by omega
  have hrem_eq : 11 - (j + 1) = rem := by omega
  unfold foldRowFrom
  rw [hrem, foldRowAux]
  subst hj_eq
  rw [dif_pos hj, hrem_eq]

theorem foldRowFrom_ys_congr {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys₁ ys₂ : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ℕ → ℚ)
    {j : ℕ} (hj11 : j ≤ 11) (heq : ∀ b : Fin 11, j ≤ b.val → ys₁ b = ys₂ b) :
    foldRowFrom R K ys₁ v_q L_end j = foldRowFrom R K ys₂ v_q L_end j := by
  induction hj11 using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih =>
      funext r'
      rw [foldRowFrom_step R K ys₁ v_q L_end hj r',
        foldRowFrom_step R K ys₂ v_q L_end hj r',
        heq ⟨j, hj⟩ le_rfl,
        ih (fun b hb => heq b (Nat.le_of_succ_le hb))]

theorem foldRowFrom_add {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L₁ L₂ : ℕ → ℚ) {j : ℕ} (hj11 : j ≤ 11) :
    foldRowFrom R K ys v_q (fun r' => L₁ r' + L₂ r') j =
      fun r' => foldRowFrom R K ys v_q L₁ j r' + foldRowFrom R K ys v_q L₂ j r' := by
  induction hj11 using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih =>
      funext r'
      rw [foldRowFrom_step _ _ _ _ _ hj, foldRowFrom_step _ _ _ _ _ hj,
        foldRowFrom_step _ _ _ _ _ hj, ih, rowV2_add]

theorem foldRowFrom_mul {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (c : ℚ) (L_end : ℕ → ℚ) {j : ℕ} (hj11 : j ≤ 11) :
    foldRowFrom R K ys v_q (fun r' => c * L_end r') j =
      fun r' => c * foldRowFrom R K ys v_q L_end j r' := by
  induction hj11 using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih =>
      funext r'
      rw [foldRowFrom_step _ _ _ _ _ hj, foldRowFrom_step _ _ _ _ _ hj, ih, rowV2_mul]

theorem foldRowFrom_sum {ι : Type} (S : Finset ι) {q : ℕ}
    (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (ys : Reentry.Strip (Fin q)) (v_q : ℕ) (L_end : ι → ℕ → ℚ)
    {j : ℕ} (hj11 : j ≤ 11) (r' : ℕ) :
    (∑ x ∈ S, foldRowFrom R K ys v_q (L_end x) j r') =
      foldRowFrom R K ys v_q (fun r'' => ∑ x ∈ S, L_end x r'') j r' := by
  letI : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty =>
      have h0 := congrFun (foldRowFrom_mul R K ys v_q 0 (fun _ => 0) hj11) r'
      simpa using h0.symm
  | @insert x S hx ih =>
      simp only [Finset.sum_insert hx, ih]
      exact (congrFun (foldRowFrom_add R K ys v_q (L_end x)
        (fun r'' => ∑ y ∈ S, L_end y r'') hj11) r').symm

theorem foldRowFrom_mono {u q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (hvp : ValidPrefix u K R) (ys : Reentry.Strip (Fin q)) (v_q : ℕ)
    (L₁ L₂ : ℕ → ℚ) (hle : ∀ r' ≤ 48, L₁ r' ≤ L₂ r')
    {j : ℕ} (hj11 : j ≤ 11) {r' : ℕ} (hr' : r' ≤ 48) :
    foldRowFrom R K ys v_q L₁ j r' ≤ foldRowFrom R K ys v_q L₂ j r' := by
  have hb0_cap := (validPrefix_k_le_eight hvp).2
  have haux : ∀ n ≤ 11, ∀ r'' ≤ 48,
      foldRowFrom R K ys v_q L₁ n r'' ≤ foldRowFrom R K ys v_q L₂ n r'' := by
    intro n hn11
    induction hn11 using Nat.decreasingInduction with
    | self => exact hle
    | of_succ n hn ih =>
        intro r'' _
        rw [foldRowFrom_step _ _ _ _ _ hn, foldRowFrom_step _ _ _ _ _ hn]
        exact rowV2_mono n _ r'' _ _ _ _ _ (fun h0 => hb0_cap ⟨n, hn⟩ h0) ih
  exact haux j hj11 r' hr'

/-- Block-averaged backward `rowV2` fold helper indexed by `rem = 11 - j`. -/
def avgFoldAux {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (v_q : ℕ) (L_end : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, r' => L_end r'
  | rem + 1, r' =>
      let j := 11 - (rem + 1)
      if hj : j < 11 then
        (∑ z_j : Fin q → Fin (Paths.radix j),
          rowV2 j (noncentralActCount K R ⟨j, hj⟩) r' (if j = 3 then v_q else 0)
            (R ⟨j, hj⟩) z_j (avgFoldAux R K v_q L_end rem)) /
        (Paths.radix j : ℚ) ^ q
      else 0

def avgFoldFrom {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (v_q : ℕ) (L_end : ℕ → ℚ) (j r' : ℕ) : ℚ :=
  avgFoldAux R K v_q L_end (11 - j) r'

theorem avgFoldFrom_step {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (v_q : ℕ) (L_end : ℕ → ℚ) {j : ℕ} (hj : j < 11) (r' : ℕ) :
    avgFoldFrom R K v_q L_end j r' =
      (∑ z_j : Fin q → Fin (Paths.radix j),
        rowV2 j (noncentralActCount K R ⟨j, hj⟩) r' (if j = 3 then v_q else 0)
          (R ⟨j, hj⟩) z_j (avgFoldFrom R K v_q L_end (j + 1))) /
      (Paths.radix j : ℚ) ^ q := by
  obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
  have hj_eq : 11 - (rem + 1) = j := by omega
  have hrem_eq : 11 - (j + 1) = rem := by omega
  unfold avgFoldFrom
  rw [hrem, avgFoldAux]
  subst hj_eq
  rw [dif_pos hj, hrem_eq]

/-- Averaging `foldRowFrom` over `ys : Strip (Fin q)` yields `avgFoldFrom`. -/
theorem avg_foldRowFrom_eq {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (v_q : ℕ) (L_end : ℕ → ℚ) :
    ∀ j ≤ 11, ∀ r' : ℕ,
      Reentry.avg (fun ys : Reentry.Strip (Fin q) => foldRowFrom R K ys v_q L_end j r') =
        avgFoldFrom R K v_q L_end j r' := by
  have hno : Nonempty (Reentry.Strip (Fin q)) := ⟨fun _ _ => ⟨0, (Paths.limits _).1⟩⟩
  intro j hj11
  induction hj11 using Nat.decreasingInduction with
  | self =>
      intro r'
      exact Reentry.avgConst (L_end r')
  | of_succ j hj ih =>
      intro r'
      rw [Reentry.stripSplit (⟨j, hj⟩ : Fin 11), Fintype.card_fin,
        avgFoldFrom_step R K v_q L_end hj r']
      congr 1
      refine Finset.sum_congr rfl fun z_j _ => ?_
      have hupd : ∀ ys : Reentry.Strip (Fin q),
          foldRowFrom R K (Function.update ys ⟨j, hj⟩ z_j) v_q L_end j r' =
            rowV2 j (noncentralActCount K R ⟨j, hj⟩) r' (if j = 3 then v_q else 0)
              (R ⟨j, hj⟩) z_j (foldRowFrom R K ys v_q L_end (j + 1)) := by
        intro ys
        rw [foldRowFrom_step _ _ _ _ _ hj]
        have hself : Function.update ys (⟨j, hj⟩ : Fin 11) z_j ⟨j, hj⟩ = z_j :=
          Function.update_self ..
        have htail : foldRowFrom R K (Function.update ys ⟨j, hj⟩ z_j) v_q L_end (j + 1) =
            foldRowFrom R K ys v_q L_end (j + 1) :=
          foldRowFrom_ys_congr R K _ ys v_q L_end hj (fun b hb =>
            Function.update_of_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega) ..)
        rw [hself, htail]
      simp_rw [hupd]
      unfold Reentry.avg
      rw [rowV2_sum, div_eq_mul_one_div, mul_comm, ← rowV2_mul]
      congr 1
      funext r''
      rw [← ih r'']
      unfold Reentry.avg
      rw [one_div_mul_eq_div]
      try rfl

/-- Block-`b` count of free/older non-dark hypertrees (the `t` argument of `stepRowAvg`). -/
def tAtOf {q : ℕ} (K : Finset (Fin q)) (R : Fin 11 → Fin q → Reentry.Run) (b : Fin 11) : ℕ :=
  (Finset.univ.filter fun h : Fin q =>
    (Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) = .free ∨
     Reentry.Paired.ChainHistory.kind b.val (recStatus K R b.val h) = .older) ∧
    R b h ≠ .dark).card

/-- Backward `stepRowAvg` fold over the full run `R`, indexed by `rem = 11 - j`. -/
def vsufAux (u : ℕ) {q : ℕ} (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q))
    (L_end : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, r' => L_end r'
  | rem + 1, r' =>
      let j := 11 - (rem + 1)
      if hj : j < 11 then
        stepRowAvg u j (statusToMix j (recStatus K R j))
          (noncentralActCount K R ⟨j, hj⟩) (tAtOf K R ⟨j, hj⟩) (R ⟨j, hj⟩)
          (vsufAux u R K L_end rem) r'
      else 0

/-- Summing `analyticQuotaU u q (seenAtThree K R)` against `avgFoldFrom` equals `prefixApply u K R`. -/
theorem sum_quota_avgFoldFrom_eq_prefixApply (u : ℕ) {q : ℕ}
    (R : Fin 11 → Fin q → Reentry.Run) (K : Finset (Fin q)) (L_end : ℕ → ℚ) :
    (fun r => ∑ v_q : Fin 4,
      analyticQuotaU u q (seenAtThree K R) v_q * avgFoldFrom R K v_q.val L_end 0 r) =
    prefixApply u K R L_end := by
  let tAt (b : Fin 11) : ℕ := tAtOf K R b
  let vsuf (j : ℕ) : ℕ → ℚ := vsufAux u R K L_end (11 - j)
  have hvsuf_step : ∀ {j : ℕ} (hj : j < 11),
      vsuf j =
        stepRowAvg u j (statusToMix j (recStatus K R j))
          (noncentralActCount K R ⟨j, hj⟩) (tAt ⟨j, hj⟩) (R ⟨j, hj⟩) (vsuf (j + 1)) := by
    intro j hj
    funext r'
    obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
    have hj_eq : 11 - (rem + 1) = j := by omega
    have hrem_eq : 11 - (j + 1) = rem := by omega
    dsimp only [vsuf]
    rw [hrem, vsufAux]
    subst hj_eq
    rw [dif_pos hj, hrem_eq]
  -- 1. `prefixApply u K (Rp_n) (vsuf n) = vsuf 0` for all `n ≤ 11`
  let Rp_of (n : ℕ) (hn : n ≤ 11) : Fin n → Fin q → Reentry.Run :=
    fun b => R ⟨b.val, lt_of_lt_of_le b.isLt hn⟩
  have hpre_inv : ∀ (n : ℕ) (hn : n ≤ 11),
      prefixApply u K (Rp_of n hn) (vsuf n) = vsuf 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn11
        have hn : n < 11 := by omega
        unfold prefixApply
        have hpre_eq : (fun b : Fin n =>
            Rp_of (n + 1) hn11 ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) = Rp_of n hn.le := rfl
        have hlast_eq : Rp_of (n + 1) hn11 ⟨n, Nat.lt_succ_self n⟩ = R ⟨n, hn⟩ := rfl
        have hg_eq : recStatus K (extRun (Rp_of n hn.le)) n = recStatus K R n :=
          recStatus_congr_prefix K _ _ hn.le (fun b hb => by
            funext h; unfold extRun; exact dif_pos hb)
        simp only [hpre_eq, hlast_eq, hg_eq]
        change prefixApply u K (Rp_of n hn.le)
          (stepRowAvg u n (statusToMix n (recStatus K R n))
            (noncentralActCount K R ⟨n, hn⟩) (tAt ⟨n, hn⟩) (R ⟨n, hn⟩) (vsuf (n + 1))) = vsuf 0
        rw [← hvsuf_step hn]
        exact ih hn.le
  have hpre_11 : prefixApply u K R L_end = vsuf 0 := by
    have hR : Rp_of 11 le_rfl = R := rfl
    have hv11 : vsuf 11 = L_end := rfl
    simpa only [hR, hv11] using hpre_inv 11 le_rfl
  rw [hpre_11]
  -- 2. On `4 ≤ j ≤ 11`, `avgFoldFrom R K v_q L_end j = vsuf j` (independent of `v_q`)
  have hge4 : ∀ j : ℕ, (hj11 : j ≤ 11) → 4 ≤ j → ∀ v_q : ℕ,
      avgFoldFrom R K v_q L_end j = vsuf j := by
    intro j hj11
    induction hj11 using Nat.decreasingInduction with
    | self => intros; rfl
    | of_succ j hj ih =>
        intro hj4 v_q
        have hj3 : j ≠ 3 := by omega
        funext r'
        rw [avgFoldFrom_step R K v_q L_end hj r', if_neg hj3,
          ih (by omega) v_q, hvsuf_step hj]
        unfold stepRowAvg
        rw [if_neg hj3]
  -- 3. At `j = 3`, summing over `v_q : Fin 4` gives `vsuf 3`
  have hat3 : (fun r' => ∑ v_q : Fin 4,
      analyticQuotaU u q (seenAtThree K R) v_q * avgFoldFrom R K v_q.val L_end 3 r') =
      vsuf 3 := by
    funext r'
    rw [hvsuf_step (by norm_num : 3 < 11)]
    unfold stepRowAvg
    rw [if_pos rfl]
    refine Finset.sum_congr rfl fun v_q _ => ?_
    rw [avgFoldFrom_step R K v_q.val L_end (by norm_num : 3 < 11) r', if_pos rfl,
      hge4 4 (by norm_num) le_rfl v_q.val]
    try rfl
  -- 4. Step from `3` down to `2, 1, 0` by linearity of `rowV2`
  have hstep_lt3 : ∀ {j : ℕ} (hj3 : j < 3),
      (fun r' => ∑ v_q : Fin 4,
        analyticQuotaU u q (seenAtThree K R) v_q * avgFoldFrom R K v_q.val L_end (j + 1) r') =
        vsuf (j + 1) →
      (fun r' => ∑ v_q : Fin 4,
        analyticQuotaU u q (seenAtThree K R) v_q * avgFoldFrom R K v_q.val L_end j r') =
        vsuf j := by
    intro j hj3 hnext
    have hj11 : j < 11 := by omega
    have hj_ne3 : j ≠ 3 := by omega
    funext r'
    rw [hvsuf_step hj11, ← hnext]
    unfold stepRowAvg
    rw [if_neg hj_ne3]
    simp_rw [avgFoldFrom_step R K _ L_end hj11 r', if_neg hj_ne3, ← mul_div_assoc,
      Finset.mul_sum, ← rowV2_mul, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z_j _ => rowV2_sum _ _ _ _ _ _ _ _
  exact hstep_lt3 (by norm_num : 0 < 3)
    (hstep_lt3 (by norm_num : 1 < 3)
      (hstep_lt3 (by norm_num : 2 < 3) hat3))

end StepsR
end
end Uniform2754.ChainDetailed.Product
