import Uniform2752FinalPProductStepsR6
/-!
Statement and proofs; built by the lead before landing.

Part 7 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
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

-- Both rank routes use these six lemmas before choosing the retained step.

theorem mix_foldl_val_gen (m role older w1 d1 s1 e1 : ℕ)
    (mix : List (ℕ × ℕ × ℕ)) (a3 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ) (hd1 : d1 ≠ 0) (he1 : e1 ≠ 0)
    (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((mix.foldl (fun acc mx =>
      if mx.2.1 = 0 then acc else
      let wtNum := (w1 * s1 * mx.2.1) <<< 20
      let wtDen := d1 * e1 * mx.2.2
      (m, role, older, mx.1, wtNum, wtDen) :: acc) a3).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a3.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (((w1 : ℚ) * (2 : ℚ) ^ 20) / (d1 : ℚ)) *
        (((s1 : ℚ) / (e1 : ℚ)) *
          (mix.map (fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m role older mx.1)).sum) := by
  induction mix generalizing a3 with
  | nil => simp
  | cons mx mxs ih =>
      have hmx0 : mx.2.2 ≠ 0 := hmx_den mx (List.mem_cons_self ..)
      have hmxs : ∀ y ∈ mxs, y.2.2 ≠ 0 := fun y hy => hmx_den y (List.mem_cons_of_mem _ hy)
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h0 : mx.2.1 = 0
      · rw [if_pos h0, ih a3 hmxs, h0]; simp
      · rw [if_neg h0, ih _ hmxs]
        have hd1q : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd1
        have he1q : (e1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he1
        have hmxq : (mx.2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmx0
        have key : ((((w1 * s1 * mx.2.1) <<< 20 : ℕ) : ℚ) / ((d1 * e1 * mx.2.2 : ℕ) : ℚ)) =
            ((w1 : ℚ) * (2 : ℚ) ^ 20 / (d1 : ℚ)) * ((s1 : ℚ) / (e1 : ℚ)) *
              ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) := by
          rw [Nat.shiftLeft_eq]
          push_cast
          field_simp
          try ring
        dsimp only
        simp only [List.map_cons, List.sum_cons]
        rw [key]
        ring

theorem chord_foldl_val_gen (m role w1 d1 : ℕ)
    (chord mix : List (ℕ × ℕ × ℕ)) (a2 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ) (hd1 : d1 ≠ 0)
    (hch_den : ∀ ch ∈ chord, ch.2.2 ≠ 0) (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((chord.foldl (fun acc ch =>
      if ch.2.1 = 0 then acc else
      mix.foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
        let wtDen := d1 * ch.2.2 * mx.2.2
        (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a2.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (((w1 : ℚ) * (2 : ℚ) ^ 20) / (d1 : ℚ)) *
        (chord.map (fun ch =>
          ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
            (mix.map (fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m role ch.1 mx.1)).sum)).sum := by
  induction chord generalizing a2 with
  | nil => simp
  | cons ch chs ih =>
      have hch0 : ch.2.2 ≠ 0 := hch_den ch (List.mem_cons_self ..)
      have hchs : ∀ c ∈ chs, c.2.2 ≠ 0 := fun c hc => hch_den c (List.mem_cons_of_mem _ hc)
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h0 : ch.2.1 = 0
      · rw [if_pos h0, ih a2 hchs, h0]; simp
      · rw [if_neg h0, ih _ hchs,
          mix_foldl_val_gen m role ch.1 w1 d1 ch.2.1 ch.2.2 mix a2 cv hd1 hch0 hmx_den]
        try ring

theorem raw_foldl_val_gen (m : ℕ)
    (raw chord mix : List (ℕ × ℕ × ℕ)) (a1 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hrw_den : ∀ rw0 ∈ raw, rw0.2.2 ≠ 0)
    (hch_den : ∀ ch ∈ chord, ch.2.2 ≠ 0)
    (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((raw.foldl (fun acc rw0 =>
      if rw0.2.1 = 0 then acc else
      chord.foldl (fun a2 ch =>
        if ch.2.1 = 0 then a2 else
        mix.foldl (fun a3 mx =>
          if mx.2.1 = 0 then a3 else
          let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
          let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
          (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a1.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (raw.map (fun rw0 =>
        (((rw0.2.1 : ℚ) * (2 : ℚ) ^ 20) / (rw0.2.2 : ℚ)) *
          (chord.map (fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              (mix.map (fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m rw0.1 ch.1 mx.1)).sum)).sum)).sum := by
  induction raw generalizing a1 with
  | nil => simp
  | cons rw0 rws ih =>
      have hrw0 : rw0.2.2 ≠ 0 := hrw_den rw0 (List.mem_cons_self ..)
      have hrws : ∀ r' ∈ rws, r'.2.2 ≠ 0 := fun r' hr' => hrw_den r' (List.mem_cons_of_mem _ hr')
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h0 : rw0.2.1 = 0
      · rw [if_pos h0, ih a1 hrws, h0]; simp
      · rw [if_neg h0, ih _ hrws,
          chord_foldl_val_gen m rw0.1 rw0.2.1 rw0.2.2 chord mix a1 cv hrw0 hch_den hmx_den]
        try ring

theorem sum_items_reverse_gen {α : Type} (xs : List α) (g : α → ℚ) :
    (xs.reverse.map g).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.reverse_cons, List.map_append, List.sum_append, ih]
      simp [add_comm]

/-- Grouped sector sum across all `(a, q_w, l)` is bounded by `scaledCst k q Oe j st r_j`
    for all `0 ≤ j < 11` and `r_j ≤ 48`. -/
theorem lsum_div {β : Type} (M : List β) (f : β → ℚ) (D : ℚ) :
    (M.map fun x => f x / D).sum = (M.map f).sum / D := by
  induction M with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem grouped_sectors_le_scaledCst {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    {j : ℕ} (hj : j < 11)
    (s_kind : Fin q → Reentry.Paired.ChainHistory.Kind)
    (hj0_w0 : j = 0 → (ChainDetailed.state s_kind).w = 0)
    {r_j : ℕ} (hr_j : r_j ≤ 48) :
    let u := Event.width k
    let Oe := exactOffersOf q u rad quota sharedEBank
    let st := ChainDetailed.state s_kind
    let n := q - st.k - st.x - st.y - st.h
    let n_free := (Reentry.ChainBins.Group.pool s_kind .free).card
    let p_j1 := 40 + 12 * (11 - (j + 1))
    let secBound (a_c w_c l : ℕ) : ℚ :=
      let t := a_c + w_c
      let m := t + l
      let rem := st.h - l
      if st.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then
        Reentry.ChainBins.Group.scalar u j a_c w_c l *
          Reentry.ChainBins.Spill.uplift a_c w_c l *
          ((rad j st.k m : ℚ) / (2 : ℚ) ^ 244) *
          Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind l *
          rho ^ n
      else
        let outR : ℕ :=
          if Reentry.ChainBins.Group.spikeW a_c w_c l then 1
          else if l = 1 then 2 else 0
        let maxW := min q 9 - st.k - st.x - st.y - m
        let chord : List (ℕ × ℕ × ℕ) :=
          if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
            [(0, maxW - rem, maxW), (maxW, rem, maxW)]
          else [(rem, 1, 1)]
        let mix : List (ℕ × ℕ × ℕ) :=
          if j = 3 then quota (min q (q - n + st.w + t)) else [(0, 1, 1)]
        Reentry.ChainBins.Group.scalar u j a_c w_c l * rho ^ m *
          ((chord.map fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              ((mix.map fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
                    laneMix (CstPhysV2 k q Oe) (j + 1)
                      (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
                      (edgeVec e)).sum) /
                    ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))).sum)).sum)
    Reentry.ChainBins.Group.grouped n_free st.w st.h secBound ≤
      scaledCst k q Oe j st r_j := by
  intro u
  intro Oe
  intro st
  intro n
  intro n_free
  let p_j := 40 + 12 * (11 - j)
  intro p_j1
  let prec := 40 + 12 * (10 - j) + 80
  have hu : Reentry.Width u := Reentry.widthOK k
  have hu1 := width_gt_one hk
  have hOe_nn := exactOffersOf_nonneg q u rad quota sharedEBank
  have hCst_nn := cstPhysV2_nonneg_all k q Oe hOe_nn
  obtain ⟨haDen_pos, hrFee_eq, ha_ge1⟩ := rFee_eq_alphaOf hu hj
  let aNum := (alphaOf u j).1
  let aDen := (alphaOf u j).2
  let R_alpha : ℚ := (aNum : ℚ) / (aDen : ℚ)
  have hR_nn : 0 ≤ R_alpha := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbal := Uniform2754.Small.sizes s_kind
  rw [Fintype.card_fin] at hbal
  have hn_eq : n_free + st.w = n := by
    have hk_s : st.k = Uniform2754.Small.size s_kind .center := rfl
    have hx_s : st.x = Uniform2754.Small.size s_kind .one := rfl
    have hy_s : st.y = Uniform2754.Small.size s_kind .two := rfl
    have hh_s : st.h = Uniform2754.Small.size s_kind .fresh := rfl
    have hw_s : st.w = Uniform2754.Small.size s_kind .older := rfl
    have hf_s : n_free = Uniform2754.Small.size s_kind .free := rfl
    dsimp only [n]
    omega
  have hw_le_n : st.w ≤ n := by omega
  have hnf_sub : n_free = n - st.w := by omega
  -- Evaluate `stepSum` on `exactOffersOf`
  let sh := shapeOf u j
  let cv (m' role older shift : ℕ) : ℚ :=
    (((sharedEBank.get (groupIdx sh role st.k m')).map fun e =>
      laneMix (CstPhysV2 k q Oe) (j + 1)
        (nextStateKXY st.k st.x st.y m' older e) r_j shift
        (edgeVec e)).sum)
  have hcv_nn : ∀ m' role older shift, 0 ≤ cv m' role older shift := by
    intro m' role older shift
    dsimp only [cv]
    refine List.sum_nonneg fun v hv => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    unfold laneMix
    exact add_nonneg
      (mul_nonneg (edgeVec_nonneg e 0) (hCst_nn (j + 1) _ 0))
      (Finset.sum_nonneg fun ν _ =>
        mul_nonneg (edgeVec_nonneg e (ν + 1)) (hCst_nn (j + 1) _ _))
  let chordList (m' rem' : ℕ) : List (ℕ × ℕ × ℕ) :=
    let maxW := min q 9 - st.k - st.x - st.y - m'
    if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem' ∧ rem' < maxW then
      [(0, maxW - rem', maxW), (maxW, rem', maxW)]
    else [(rem', 1, 1)]
  have hchord_den : ∀ m' rem', ∀ ch ∈ chordList m' rem', ch.2.2 ≠ 0 := by
    intro m' rem' ch hch
    dsimp only [chordList] at hch
    split_ifs at hch with hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl <;> (try dsimp only; exact Nat.ne_of_gt (lt_trans hc.2.2.1 hc.2.2.2))
    · simp only [List.mem_singleton] at hch
      rcases hch with rfl; exact Nat.one_ne_zero
  let mixList (t' : ℕ) : List (ℕ × ℕ × ℕ) :=
    if j = 3 then quota (min q (q - n + st.w + t')) else [(0, 1, 1)]
  have hmix_den : ∀ t', ∀ mx ∈ mixList t', mx.2.2 ≠ 0 := by
    intro t' mx hmx
    dsimp only [mixList] at hmx
    by_cases hj3 : j = 3
    · rw [if_pos hj3] at hmx
      unfold checkQuotaTable at hquota
      have hrow := List.all_eq_true.mp hquota (min q (q - n + st.w + t'))
        (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_left q _)))
      unfold checkQuotaRow at hrow
      obtain ⟨hall, _⟩ := Bool.and_eq_true_iff.mp hrow
      exact (of_decide_eq_true (List.all_eq_true.mp hall mx hmx)).2
    · rw [if_neg hj3] at hmx
      simp only [List.mem_singleton] at hmx
      rcases hmx with rfl; exact Nat.one_ne_zero
  let cmVal (m' rem' t' role : ℕ) : ℚ :=
    ((chordList m' rem').map fun ch =>
      ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
        ((mixList t').map fun mx =>
          ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m' role ch.1 mx.1).sum).sum
  have hcmVal_nn : ∀ m' rem' t' role, 0 ≤ cmVal m' rem' t' role := by
    intro m' rem' t' role
    dsimp only [cmVal]
    refine List.sum_nonneg fun v1 hv1 => ?_
    obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hv1
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (List.sum_nonneg fun v2 hv2 => ?_)
    obtain ⟨mx, _, rfl⟩ := List.mem_map.mp hv2
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hcv_nn ..)
  let payFactor : ℚ :=
    (((40 : ℚ) ^ n * (111 : ℚ) ^ (2 * (st.x + st.y))) /
      ((100 : ℚ) ^ st.h * (39 : ℚ) ^ n * (100 : ℚ) ^ (2 * (st.x + st.y)) *
        (2 : ℚ) ^ (244 - prec)))
  let dropCond (t' l' : ℕ) : Prop := st.k + (t' + l') > 8 ∨ (t' + l') > 4 ∨ q - n + t' > 9
  let cFree : ℚ :=
    if dropCond 1 0 then 0
    else (((aNum : ℚ) * 40 * (2 : ℚ) ^ 20) / ((aDen : ℚ) * 39)) * cmVal 1 st.h 1 0
  let cOlder : ℚ :=
    if dropCond 1 0 then 0
    else (((aNum : ℚ) * 40 * (2 : ℚ) ^ 20) / ((aDen : ℚ) * 39)) * cmVal 1 st.h 1 1
  let aff10 : ℚ := ((n_free : ℚ) * cFree) + ((st.w : ℚ) * cOlder)
  let singleTL (t' l' : ℕ) : ℚ :=
    let m' := t' + l'
    let rem' := st.h - l'
    if dropCond t' l' then
      ((Nat.choose st.h l' * 4 ^ l' * 111 ^ rem' * 100 ^ (st.h - rem') *
        rad j st.k m' : ℕ) : ℚ) * payFactor
    else if t' = 1 ∧ l' = 0 then 0
    else
      let mult := if l' ≥ 2 then 4 ^ l' else 1
      let role := if l' = 1 then 2 else 0
      (((Nat.choose st.h l' * 40 ^ m' * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 / ((39 : ℚ) ^ m')) *
        cmVal m' rem' t' role
  let F_sel (t' : ℕ) : ℚ := ((List.range (st.h + 1)).map (singleTL t')).sum
  -- Exact evaluation of `(2^68 * CstPhysV2 k q Oe j st r_j)`
  have hstep_exact :
      (2 : ℚ) ^ 68 * CstPhysV2 k q Oe j st r_j =
        Uniform2754.Small.many 2 st.w (Uniform2754.Small.many R_alpha n_free F_sel) 0 +
          (if 1 ≤ n then aff10 else 0) := by
    rw [CstPhysV2_step k q Oe hj st hr_j]
    let selP := selectionNum u j n st.w
    let sel := selP.1
    let selDen := selP.2
    have hselDen_pos : 0 < selDen := Nat.pow_pos haDen_pos
    have hselDen_ne : (selDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr hselDen_pos).ne'
    have hsel_len : sel.length = n + 1 := by
      dsimp only [sel, selP, selectionNum]
      rw [polyPow_length, polyPow_length]
      change 1 + st.w + (n - st.w) = n + 1
      omega
    let tmVal (tm : ExactRawTerm) : ℚ :=
      ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) * cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1
    let stepInner (t' z_t : ℕ) (da : ℕ × List ExactRawTerm) (l' : ℕ) :
        ℕ × List ExactRawTerm :=
      let m' := t' + l'
      let rem' := st.h - l'
      if st.k + m' > 8 ∨ m' > 4 ∨ q - n + t' > 9 then
        let termDrop := z_t * Nat.choose st.h l' * 4 ^ l' * 111 ^ rem' *
          100 ^ (st.h - rem') * rad j st.k m'
        (da.1 + termDrop, da.2)
      else
        let raw : List (ℕ × ℕ × ℕ) :=
          if t' = 1 ∧ l' = 0 then
            [(0, (n - st.w) * aNum * 40, aDen * 39), (1, st.w * aNum * 40, aDen * 39)]
          else
            let mult := if l' ≥ 2 then 4 ^ l' else 1
            [(if l' = 1 then 2 else 0,
              z_t * Nat.choose st.h l' * 40 ^ m' * mult, selDen * 39 ^ m')]
        let chord := chordList m' rem'
        let mix := mixList t'
        let tA' := raw.foldl (fun a1 rw0 =>
          if rw0.2.1 = 0 then a1 else
          chord.foldl (fun a2 ch =>
            if ch.2.1 = 0 then a2 else
            mix.foldl (fun a3 mx =>
              if mx.2.1 = 0 then a3 else
              let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
              let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
              (m', rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2
        (da.1, tA')
    have hinner_val : ∀ (t' z_t : ℕ) (xs : List ℕ) (da : ℕ × List ExactRawTerm),
        (((xs.foldl (stepInner t' z_t) da).1 : ℚ) / (selDen : ℚ)) * payFactor +
          (((xs.foldl (stepInner t' z_t) da).2).map tmVal).sum =
          (((da.1 : ℚ) / (selDen : ℚ)) * payFactor + (da.2.map tmVal).sum) +
            ((z_t : ℚ) / (selDen : ℚ)) * ((xs.map (singleTL t')).sum) +
            ((xs.map (fun l' => if t' = 1 ∧ l' = 0 then aff10 else 0)).sum) := by
      intro t' z_t xs
      induction xs with
      | nil => intro da; simp
      | cons l' ls ih =>
          intro da
          rw [List.foldl_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ih (stepInner t' z_t da l')]
          have hstep_one :
              (((stepInner t' z_t da l').1 : ℚ) / (selDen : ℚ)) * payFactor +
                (((stepInner t' z_t da l').2).map tmVal).sum =
              (((da.1 : ℚ) / (selDen : ℚ)) * payFactor + (da.2.map tmVal).sum) +
                ((z_t : ℚ) / (selDen : ℚ)) * singleTL t' l' +
                (if t' = 1 ∧ l' = 0 then aff10 else 0) := by
            by_cases hdrop : st.k + (t' + l') > 8 ∨ (t' + l') > 4 ∨ q - n + t' > 9
            · have hsi : stepInner t' z_t da l' =
                  (da.1 + z_t * Nat.choose st.h l' * 4 ^ l' * 111 ^ (st.h - l') *
                    100 ^ (st.h - (st.h - l')) * rad j st.k (t' + l'), da.2) := by
                dsimp only [stepInner]; exact if_pos hdrop
              rw [hsi]
              try dsimp only
              have hsTL : singleTL t' l' =
                  ((Nat.choose st.h l' * 4 ^ l' * 111 ^ (st.h - l') *
                    100 ^ (st.h - (st.h - l')) * rad j st.k (t' + l') : ℕ) : ℚ) * payFactor := by
                dsimp only [singleTL]; exact if_pos hdrop
              have haff0 : (if t' = 1 ∧ l' = 0 then aff10 else 0) = 0 := by
                by_cases h10 : t' = 1 ∧ l' = 0
                · rcases h10 with ⟨rfl, rfl⟩
                  have hd10 : dropCond 1 0 := hdrop
                  rw [if_pos ⟨rfl, rfl⟩]
                  dsimp only [aff10, cFree, cOlder]
                  rw [if_pos hd10, if_pos hd10]; ring
                · exact if_neg h10
              rw [hsTL, haff0]
              push_cast; ring
            · by_cases h10 : t' = 1 ∧ l' = 0
              · rcases h10 with ⟨rfl, rfl⟩
                let raw10 : List (ℕ × ℕ × ℕ) :=
                  [(0, (n - st.w) * aNum * 40, aDen * 39), (1, st.w * aNum * 40, aDen * 39)]
                have hsi : stepInner 1 z_t da 0 =
                    (da.1,
                     raw10.foldl (fun a1 rw0 =>
                       if rw0.2.1 = 0 then a1 else
                       (chordList (1 + 0) (st.h - 0)).foldl (fun a2 ch =>
                         if ch.2.1 = 0 then a2 else
                         (mixList 1).foldl (fun a3 mx =>
                           if mx.2.1 = 0 then a3 else
                           let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                           let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                           (1 + 0, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2) := by
                  dsimp only [stepInner, raw10]
                  rw [if_neg hdrop, if_pos (⟨rfl, rfl⟩ : 1 = 1 ∧ 0 = 0)]
                rw [hsi]
                try dsimp only
                have hsTL : singleTL 1 0 = 0 := by
                  dsimp only [singleTL]; rw [if_neg hdrop, if_pos ⟨rfl, rfl⟩]
                have hden39 : (aDen * 39 : ℕ) ≠ 0 := Nat.mul_ne_zero haDen_pos.ne' (by norm_num)
                have hrw_den : ∀ rw0 ∈ raw10, rw0.2.2 ≠ 0 := by
                  intro rw0 hrw0
                  dsimp only [raw10] at hrw0
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrw0
                  rcases hrw0 with rfl | rfl <;> exact hden39
                dsimp only [tmVal]
                rw [hsTL, if_pos ⟨rfl, rfl⟩,
                  raw_foldl_val_gen (1 + 0) raw10 (chordList (1 + 0) (st.h - 0)) (mixList 1)
                    da.2 cv hrw_den (hchord_den _ _) (hmix_den 1)]
                dsimp only [raw10]
                rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
                simp only [Nat.add_zero, Nat.sub_zero]
                have hd10 : ¬ dropCond 1 0 := hdrop
                dsimp only [aff10, cFree, cOlder, cmVal]
                rw [if_neg hd10, if_neg hd10, hnf_sub]
                have haDen_ne : (aDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr haDen_pos).ne'
                push_cast
                field_simp [haDen_ne]
                ring
              · let mult : ℕ := if l' ≥ 2 then 4 ^ l' else 1
                let role : ℕ := if l' = 1 then 2 else 0
                let rawGen : List (ℕ × ℕ × ℕ) :=
                  [(role, z_t * Nat.choose st.h l' * 40 ^ (t' + l') * mult,
                    selDen * 39 ^ (t' + l'))]
                have hsi : stepInner t' z_t da l' =
                    (da.1,
                     rawGen.foldl (fun a1 rw0 =>
                       if rw0.2.1 = 0 then a1 else
                       (chordList (t' + l') (st.h - l')).foldl (fun a2 ch =>
                         if ch.2.1 = 0 then a2 else
                         (mixList t').foldl (fun a3 mx =>
                           if mx.2.1 = 0 then a3 else
                           let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                           let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                           (t' + l', rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2) := by
                  dsimp only [stepInner, rawGen, mult, role]
                  rw [if_neg hdrop, if_neg h10]
                rw [hsi]
                try dsimp only
                have hsTL : singleTL t' l' =
                    (((Nat.choose st.h l' * 40 ^ (t' + l') * mult : ℕ) : ℚ) *
                      (2 : ℚ) ^ 20 / ((39 : ℚ) ^ (t' + l'))) *
                      cmVal (t' + l') (st.h - l') t' role := by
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
                  raw_foldl_val_gen (t' + l') rawGen (chordList (t' + l') (st.h - l'))
                    (mixList t') da.2 cv hrw_den (hchord_den _ _) (hmix_den t')]
                dsimp only [rawGen]
                simp only [List.map_singleton, List.sum_singleton]
                dsimp only [cmVal]
                have h39_ne : (39 : ℚ) ^ (t' + l') ≠ 0 := by positivity
                push_cast
                field_simp [hselDen_ne, h39_ne]
                ring
          rw [hstep_one]; ring
    have hrange_aff : ∀ t' : ℕ,
        ((List.range (st.h + 1)).map (fun l' => if t' = 1 ∧ l' = 0 then aff10 else 0)).sum =
          if t' = 1 then aff10 else 0 := by
      intro t'
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, List.map_map]
      have htail : ((List.range st.h).map
          ((fun l' => if t' = 1 ∧ l' = 0 then aff10 else 0) ∘ Nat.succ)).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨l', _, rfl⟩ := List.mem_map.mp hv
        dsimp only [Function.comp]
        exact if_neg (fun h1 => Nat.succ_ne_zero l' h1.2)
      rw [htail, add_zero]
      by_cases ht1 : t' = 1 <;> simp [ht1]
    -- Notice: if `z_t = 0` in `sel`, then `j = 0` (since `j ≥ 1` has all `z_t > 0`),
    -- and when `j = 0`, `aNum = 0` and `st.w = 0`, so `aff10 = 0`!
    have hz0_aff0 : ∀ z_t ∈ sel, z_t = 0 → aff10 = 0 := by
      intro z_t hmem hz0
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · have hw0 := hj0_w0 hj0
        have haNum0 : aNum = 0 := by dsimp only [aNum]; subst hj0; simp [alphaOf]
        dsimp only [aff10, cFree, cOlder]
        rw [haNum0, hw0]
        simp
      · obtain ⟨haNum_pos, _⟩ := alphaOf_pos hu1 hj_pos
        have hp1 := polyPow_pos (by norm_num : 0 < 1) (by norm_num : 0 < 2) st.w
          (by simp : ([1] : List ℕ) ≠ [])
          (fun z' hz' => by simp only [List.mem_singleton] at hz'; omega)
        have hp2 := polyPow_pos haDen_pos haNum_pos (n - st.w) hp1.1 hp1.2
        exact (Nat.ne_of_gt (hp2.2 z_t hmem) hz0).elim
    let stepOuter (st0 : ℕ × ℕ × List ExactRawTerm) (z_t : ℕ) :
        ℕ × ℕ × List ExactRawTerm :=
      let t' := st0.1
      let dropAcc := st0.2.1
      let acc := st0.2.2
      if z_t = 0 then (t' + 1, dropAcc, acc)
      else
        let inner := (List.range (st.h + 1)).foldl (stepInner t' z_t) (dropAcc, acc)
        (t' + 1, inner.1, inner.2)
    have houter_val : ∀ (zs : List ℕ) (t0 : ℕ) (da0 : ℕ × List ExactRawTerm),
        (∀ z_t ∈ zs, z_t = 0 → aff10 = 0) →
        let res := zs.foldl stepOuter (t0, da0.1, da0.2)
        ((res.2.1 : ℚ) / (selDen : ℚ)) * payFactor + (res.2.2.map tmVal).sum =
          (((da0.1 : ℚ) / (selDen : ℚ)) * payFactor + (da0.2.map tmVal).sum) +
            evalSelList zs F_sel t0 / (selDen : ℚ) +
            (if t0 ≤ 1 ∧ 1 < t0 + zs.length then aff10 else 0) := by
      intro zs
      induction zs with
      | nil =>
          intro t0 da0 _
          have hnot : ¬ (t0 ≤ 1 ∧ 1 < t0) := by omega
          rw [List.length_nil, Nat.add_zero, if_neg hnot]
          simp [evalSelList]
      | cons z_t zs ih =>
          intro t0 da0 hcond
          have hzs_cond : ∀ y ∈ zs, y = 0 → aff10 = 0 :=
            fun y hy => hcond y (List.mem_cons_of_mem _ hy)
          have hif_split :
              (if t0 = 1 then aff10 else 0) +
                (if t0 + 1 ≤ 1 ∧ 1 < t0 + 1 + zs.length then aff10 else 0) =
              (if t0 ≤ 1 ∧ 1 < t0 + (zs.length + 1) then aff10 else 0) := by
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
          by_cases hz0 : z_t = 0
          · have haff_z : aff10 = 0 := hcond z_t (List.mem_cons_self ..) hz0
            simp only [List.foldl_cons, List.length_cons, evalSelList]
            dsimp only [stepOuter]
            rw [if_pos hz0, ih (t0 + 1) da0 hzs_cond, hz0, haff_z]
            simp
          · simp only [List.foldl_cons, List.length_cons, evalSelList]
            dsimp only [stepOuter]
            rw [if_neg hz0]
            let inner := (List.range (st.h + 1)).foldl (stepInner t0 z_t) (da0.1, da0.2)
            rw [ih (t0 + 1) inner hzs_cond]
            have hin := hinner_val t0 z_t (List.range (st.h + 1)) (da0.1, da0.2)
            rw [hrange_aff t0] at hin
            dsimp only [inner]
            rw [hin, add_div, ← hif_split, mul_div_right_comm (z_t : ℚ) (F_sel t0) (selDen : ℚ)]
            try ring
    have htot := houter_val sel 0 (0, []) hz0_aff0
    simp only [Nat.cast_zero, zero_div, zero_mul, List.map_nil, List.sum_nil,
      add_zero, zero_add, hsel_len] at htot
    have h1_iff : (0 ≤ 1 ∧ 1 < n + 1) ↔ 1 ≤ n := by omega
    have hif_n : (if 0 ≤ 1 ∧ 1 < n + 1 then aff10 else 0) = if 1 ≤ n then aff10 else 0 :=
      if_congr h1_iff rfl rfl
    rw [hif_n] at htot
    unfold stepSum
    have hOe_pay : Oe.exactPayment j st =
        ((rawOffersExact q u rad quota j st).1.1 : ℚ) /
          ((rawOffersExact q u rad quota j st).1.2 : ℚ) := rfl
    have hOe_it : Oe.exactItems j st =
        ((rawOffersExact q u rad quota j st).2).map
          (mkExactItemOf sharedEBank sh st) := rfl
    rw [hOe_pay, hOe_it, List.map_map]
    have hitem_eq :
        (Item.value (CstPhysV2 k q Oe) (j + 1) r_j ∘ mkExactItemOf sharedEBank sh st) = tmVal := by
      funext tm
      unfold Function.comp Item.value mkExactItemOf
      dsimp only [tmVal, cv]
      try rw [List.map_map]
      try rfl
    rw [hitem_eq]
    let res := sel.foldl stepOuter (0, 0, [])
    have hraw_eq : rawOffersExact q u rad quota j st =
        ((res.2.1 * 40 ^ n * 111 ^ (2 * (st.x + st.y)),
          selDen * 100 ^ st.h * 39 ^ n * 100 ^ (2 * (st.x + st.y)) * 2 ^ (244 - prec)),
         res.2.2.reverse) := rfl
    rw [hraw_eq]
    try dsimp only
    rw [sum_items_reverse_gen]
    have hpay_eq :
        ((res.2.1 * 40 ^ n * 111 ^ (2 * (st.x + st.y)) : ℕ) : ℚ) /
          ((selDen * 100 ^ st.h * 39 ^ n * 100 ^ (2 * (st.x + st.y)) *
            2 ^ (244 - prec) : ℕ) : ℚ) =
        ((res.2.1 : ℚ) / (selDen : ℚ)) * payFactor := by
      dsimp only [payFactor]
      push_cast; ring
    rw [hpay_eq, htot]
    have heval_eq : evalSelList sel F_sel 0 / (selDen : ℚ) =
        Uniform2754.Small.many 2 st.w (Uniform2754.Small.many R_alpha n_free F_sel) 0 := by
      dsimp only [sel, selDen, selP, selectionNum]
      rw [Nat.cast_pow, evalSelList_polyPow_div haDen_pos, hnf_sub]
      have h1 := evalSelList_polyPow_div (by norm_num : 0 < 1) 2 st.w [1]
        (Uniform2754.Small.many R_alpha (n - st.w) F_sel) 0
      simp only [Nat.cast_one, one_pow, div_one, Nat.cast_ofNat] at h1
      rw [h1]
      simp only [evalSelList, Nat.cast_one, one_mul, add_zero]
    rw [heval_eq]
  -- Now divide `hstep_exact` by `2 ^ (p_j + 68)` and compare pointwise via `Small.grouped_mono`!
  have hp_prec : prec = p_j + 68 := by dsimp only [prec, p_j]; omega
  have hp_244 : prec ≤ 244 := by dsimp only [prec]; omega
  have hp_60 : p_j + 68 = 20 + (60 + p_j1) := by dsimp only [p_j, p_j1]; omega
  have hlist_range_sum : ∀ (N : ℕ) (f : ℕ → ℚ),
      ((List.range N).map f).sum = ∑ l' ∈ Finset.range N, f l' := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  let unitTL (l' t' : ℕ) : ℚ :=
    let m' := t' + l'
    let rem' := st.h - l'
    if dropCond t' l' then
      ((4 ^ l' * 111 ^ rem' * 100 ^ (st.h - rem') * rad j st.k m' : ℕ) : ℚ) * payFactor /
        (2 : ℚ) ^ (p_j + 68)
    else if t' = 1 ∧ l' = 0 then 0
    else
      let mult := if l' ≥ 2 then 4 ^ l' else 1
      let role := if l' = 1 then 2 else 0
      (((40 ^ m' * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 / ((39 : ℚ) ^ m')) *
        cmVal m' rem' t' role / (2 : ℚ) ^ (p_j + 68)
  have hsingle_eq : ∀ t' l',
      singleTL t' l' / (2 : ℚ) ^ (p_j + 68) = (st.h.choose l' : ℚ) * unitTL l' t' := by
    intro t' l'
    by_cases hdrop : dropCond t' l'
    · have hs : singleTL t' l' =
          ((Nat.choose st.h l' * 4 ^ l' * 111 ^ (st.h - l') * 100 ^ (st.h - (st.h - l')) *
            rad j st.k (t' + l') : ℕ) : ℚ) * payFactor := by
        dsimp only [singleTL]; exact if_pos hdrop
      have hu_eq : unitTL l' t' =
          ((4 ^ l' * 111 ^ (st.h - l') * 100 ^ (st.h - (st.h - l')) *
            rad j st.k (t' + l') : ℕ) : ℚ) * payFactor / (2 : ℚ) ^ (p_j + 68) := by
        dsimp only [unitTL]; exact if_pos hdrop
      rw [hs, hu_eq]; push_cast; ring
    · by_cases h10 : t' = 1 ∧ l' = 0
      · have hs : singleTL t' l' = 0 := by
          dsimp only [singleTL]; rw [if_neg hdrop, if_pos h10]
        have hu_eq : unitTL l' t' = 0 := by
          dsimp only [unitTL]; rw [if_neg hdrop, if_pos h10]
        rw [hs, hu_eq, zero_div, mul_zero]
      · let mult := if l' ≥ 2 then 4 ^ l' else 1
        let role := if l' = 1 then 2 else 0
        have hs : singleTL t' l' =
            (((Nat.choose st.h l' * 40 ^ (t' + l') * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 /
              ((39 : ℚ) ^ (t' + l'))) * cmVal (t' + l') (st.h - l') t' role := by
          dsimp only [singleTL, mult, role]; rw [if_neg hdrop, if_neg h10]
        have hu_eq : unitTL l' t' =
            (((40 ^ (t' + l') * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 /
              ((39 : ℚ) ^ (t' + l'))) * cmVal (t' + l') (st.h - l') t' role /
              (2 : ℚ) ^ (p_j + 68) := by
          dsimp only [unitTL, mult, role]; rw [if_neg hdrop, if_neg h10]
        rw [hs, hu_eq]; push_cast; ring
  have hbasic_eq :
      Reentry.ChainBins.Group.grouped n_free st.w st.h
        (Uniform2754.Small.basic R_alpha unitTL) =
      Uniform2754.Small.many 2 st.w (Uniform2754.Small.many R_alpha n_free F_sel) 0 /
        (2 : ℚ) ^ (p_j + 68) := by
    rw [Uniform2754.Small.basic_eq]
    have hsub_nf : (n_free + st.w) - st.w = n_free := Nat.add_sub_cancel n_free st.w
    conv_rhs =>
      rw [← hsub_nf, ← Uniform2754.Small.selected_eq]
    unfold Uniform2754.Small.selected
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, mul_div_assoc]
    have hF_div : ∀ t', F_sel t' / (2 : ℚ) ^ (p_j + 68) =
        ∑ l' ∈ Finset.range (st.h + 1), (st.h.choose l' : ℚ) * unitTL l' t' := by
      intro t'
      dsimp only [F_sel]
      rw [hlist_range_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun l' _ => hsingle_eq t' l'
    simp_rw [hF_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring
  let excFree (z_val : ℚ) (a_c w_c l' : ℕ) : ℚ :=
    if a_c = 1 ∧ w_c = 0 ∧ l' = 0 then z_val else 0
  have hexcFree : ∀ z_val : ℚ,
      Reentry.ChainBins.Group.grouped n_free st.w st.h (excFree z_val) =
        (n_free : ℚ) * z_val := by
    intro z_val
    unfold Reentry.ChainBins.Group.grouped
    cases n_free with
    | zero =>
        rw [Finset.range_one, Finset.sum_singleton]
        simp [excFree]
    | succ nf =>
        rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
        · rw [Nat.choose_one_right,
            Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
          · rw [Nat.choose_zero_right, Nat.cast_one, one_mul,
              Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
            · simp [excFree]
            · intro l' _ hl'; simp [excFree, hl']
          · intro w_c _ hw_c; simp [excFree, hw_c]
        · intro a_c _ ha_c; simp [excFree, ha_c]
  have haff_if : (if 1 ≤ n then aff10 else 0) = aff10 := by
    by_cases hn1 : 1 ≤ n
    · exact if_pos hn1
    · have hnf0 : n_free = 0 := by omega
      have hw0 : st.w = 0 := by omega
      rw [if_neg hn1]
      dsimp only [aff10]
      rw [hnf0, hw0]; simp
  have hscaled_eq :
      scaledCst k q Oe j st r_j =
        Reentry.ChainBins.Group.grouped n_free st.w st.h (fun a_c w_c l' =>
          Uniform2754.Small.basic R_alpha unitTL a_c w_c l' +
            excFree (cFree / (2 : ℚ) ^ (p_j + 68)) a_c w_c l' +
            Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68)) a_c w_c l') := by
    unfold scaledCst
    have h68_div : CstPhysV2 k q Oe j st r_j / (2 : ℚ) ^ (40 + 12 * (11 - j)) =
        ((2 : ℚ) ^ 68 * CstPhysV2 k q Oe j st r_j) / (2 : ℚ) ^ (p_j + 68) := by
      change CstPhysV2 k q Oe j st r_j / (2 : ℚ) ^ p_j = _
      rw [pow_add (2 : ℚ) p_j 68, mul_comm ((2 : ℚ) ^ p_j) ((2 : ℚ) ^ 68),
        mul_div_mul_left _ _ (by positivity)]
    rw [h68_div, hstep_exact, haff_if, add_div, ← hbasic_eq]
    have haff_grp : aff10 / (2 : ℚ) ^ (p_j + 68) =
        Reentry.ChainBins.Group.grouped n_free st.w st.h
          (excFree (cFree / (2 : ℚ) ^ (p_j + 68))) +
        Reentry.ChainBins.Group.grouped n_free st.w st.h
          (Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68))) := by
      rw [hexcFree, Uniform2754.Small.exception]
      dsimp only [aff10]
      ring
    rw [haff_grp, ← Uniform2754.Small.grouped_add, ← Uniform2754.Small.grouped_add]
    simp only [add_assoc]
  rw [hscaled_eq]
  refine Uniform2754.Small.grouped_mono fun a_c ha_c w_c hw_c l' hl' => ?_
  have hsc_up : Reentry.ChainBins.Group.scalar u j a_c w_c l' *
      Reentry.ChainBins.Spill.uplift a_c w_c l' =
      R_alpha ^ a_c * (2 : ℚ) ^ w_c * (4 : ℚ) ^ l' := by
    unfold Reentry.ChainBins.Group.scalar Reentry.ChainBins.Spill.uplift
    rw [hrFee_eq]
    have hw_eq : Reentry.ChainBins.Group.wFee
        (Reentry.ChainBins.Group.spikeW a_c w_c l') ^ w_c *
        (if Reentry.ChainBins.Group.spikeW a_c w_c l' then (2 : ℚ) else 1) =
        (2 : ℚ) ^ w_c := by
      by_cases hsw : Reentry.ChainBins.Group.spikeW a_c w_c l' = true
      · obtain ⟨_, rfl, _⟩ := of_decide_eq_true hsw
        rw [hsw]; norm_num [Reentry.ChainBins.Group.wFee]
      · have hswf : Reentry.ChainBins.Group.spikeW a_c w_c l' = false :=
          Bool.eq_false_iff.mpr hsw
        rw [hswf]; simp [Reentry.ChainBins.Group.wFee]
    have hl_eq : Reentry.ChainBins.Group.hFee
        (Reentry.ChainBins.Group.spikeH l') ^ l' *
        (if l' = 1 then (4 : ℚ) else 1) = (4 : ℚ) ^ l' := by
      by_cases hl1 : l' = 1
      · subst hl1; norm_num [Reentry.ChainBins.Group.spikeH, Reentry.ChainBins.Group.hFee]
      · have hshf : Reentry.ChainBins.Group.spikeH l' = false := decide_eq_false hl1
        rw [hshf, if_neg hl1]; simp [Reentry.ChainBins.Group.hFee]
    calc R_alpha ^ a_c *
          Reentry.ChainBins.Group.wFee (Reentry.ChainBins.Group.spikeW a_c w_c l') ^ w_c *
          Reentry.ChainBins.Group.hFee (Reentry.ChainBins.Group.spikeH l') ^ l' *
          ((if Reentry.ChainBins.Group.spikeW a_c w_c l' then 2 else 1) *
            (if l' = 1 then 4 else 1))
        = R_alpha ^ a_c *
            (Reentry.ChainBins.Group.wFee
              (Reentry.ChainBins.Group.spikeW a_c w_c l') ^ w_c *
              (if Reentry.ChainBins.Group.spikeW a_c w_c l' then 2 else 1)) *
            (Reentry.ChainBins.Group.hFee (Reentry.ChainBins.Group.spikeH l') ^ l' *
              (if l' = 1 then 4 else 1)) := by ring
      _ = R_alpha ^ a_c * (2 : ℚ) ^ w_c * (4 : ℚ) ^ l' := by rw [hw_eq, hl_eq]
  have hp_pow60 : (2 : ℚ) ^ (p_j + 68) = (2 : ℚ) ^ 20 * ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1) := by
    rw [hp_60, pow_add, pow_add]
  by_cases hdrop : st.k + (a_c + w_c + l') > 8 ∨ (a_c + w_c + l') > 4 ∨ q - n + (a_c + w_c) > 9
  · -- Failing / drop sector: exact equality with `basic R_alpha unitTL`, and `excFree = exceptional = 0`
    have hexc0 : excFree (cFree / (2 : ℚ) ^ (p_j + 68)) a_c w_c l' = 0 := by
      dsimp only [excFree]
      by_cases hc : a_c = 1 ∧ w_c = 0 ∧ l' = 0
      · rcases hc with ⟨rfl, rfl, rfl⟩
        have hd10 : dropCond 1 0 := hdrop
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        dsimp only [cFree]
        rw [if_pos hd10, zero_div]
      · exact if_neg hc
    have hexc1 : Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68)) a_c w_c l' = 0 := by
      unfold Uniform2754.Small.exceptional
      by_cases hc : a_c = 0 ∧ w_c = 1 ∧ l' = 0
      · rcases hc with ⟨rfl, rfl, rfl⟩
        have hd10 : dropCond 1 0 := hdrop
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        dsimp only [cOlder]
        rw [if_pos hd10, zero_div]
      · exact if_neg hc
    rw [hexc0, hexc1, add_zero, add_zero]
    refine le_of_eq ?_
    try dsimp only
    rw [if_pos hdrop]
    unfold Uniform2754.Small.basic
    have hu_drop : unitTL l' (a_c + w_c) =
        ((4 ^ l' * 111 ^ (st.h - l') * 100 ^ (st.h - (st.h - l')) *
          rad j st.k (a_c + w_c + l') : ℕ) : ℚ) * payFactor / (2 : ℚ) ^ (p_j + 68) := by
      dsimp only [unitTL]; exact if_pos hdrop
    rw [hu_drop]
    have hsc_assoc :
        Reentry.ChainBins.Group.scalar u j a_c w_c l' *
          Reentry.ChainBins.Spill.uplift a_c w_c l' *
          ((rad j st.k (a_c + w_c + l') : ℚ) / (2 : ℚ) ^ 244) *
          Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind l' *
          rho ^ n =
        (R_alpha ^ a_c * (2 : ℚ) ^ w_c * (4 : ℚ) ^ l') *
          ((rad j st.k (a_c + w_c + l') : ℚ) / (2 : ℚ) ^ 244) *
          Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind l' *
          rho ^ n := by
      rw [hsc_up]
    rw [hsc_assoc]
    unfold Reentry.ChainBins.Spill.afterFee
    have hpop_xy : Reentry.Paired.ChainHistory.population s_kind .one +
        Reentry.Paired.ChainHistory.population s_kind .two = st.x + st.y := rfl
    have hpop_h : Reentry.Paired.ChainHistory.population s_kind .fresh = st.h := rfl
    rw [hpop_xy, hpop_h, ← pow_mul]
    simp only [div_pow]
    have hrho_pow : rho ^ n = (40 : ℚ) ^ n / (39 : ℚ) ^ n := by
      unfold rho; exact div_pow 40 39 n
    have h100_split : (100 : ℚ) ^ st.h =
        (100 : ℚ) ^ (st.h - l') * (100 : ℚ) ^ (st.h - (st.h - l')) := by
      rw [← pow_add]; congr 1; omega
    have h244_split : (2 : ℚ) ^ 244 =
        (2 : ℚ) ^ (244 - prec) * (2 : ℚ) ^ (p_j + 68) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [payFactor]
    rw [hrho_pow, h100_split, h244_split]
    have h100_ne1 : (100 : ℚ) ^ (st.h - l') ≠ 0 := by positivity
    have h100_ne2 : (100 : ℚ) ^ (st.h - (st.h - l')) ≠ 0 := by positivity
    have h100_ne3 : (100 : ℚ) ^ (2 * (st.x + st.y)) ≠ 0 := by positivity
    have h39_ne : (39 : ℚ) ^ n ≠ 0 := by positivity
    have h2a_ne : (2 : ℚ) ^ (244 - prec) ≠ 0 := by positivity
    have h2b_ne : (2 : ℚ) ^ (p_j + 68) ≠ 0 := by positivity
    push_cast
    field_simp [h100_ne1, h100_ne2, h100_ne3, h39_ne, h2a_ne, h2b_ne]
    try ring
  · -- Retained sector (`¬ hdrop`)
    by_cases h100 : a_c = 1 ∧ w_c = 0 ∧ l' = 0
    · -- Free single entry `(1, 0, 0)`
      rcases h100 with ⟨rfl, rfl, rfl⟩
      have hd10 : ¬ dropCond 1 0 := hdrop
      have hu0 : unitTL 0 (1 + 0) = 0 := by
        dsimp only [unitTL]; rw [if_neg hd10, if_pos ⟨rfl, rfl⟩]
      have hbas0 : Uniform2754.Small.basic R_alpha unitTL 1 0 0 = 0 := by
        unfold Uniform2754.Small.basic; rw [hu0, mul_zero]
      have hexc0 : excFree (cFree / (2 : ℚ) ^ (p_j + 68)) 1 0 0 =
          cFree / (2 : ℚ) ^ (p_j + 68) := if_pos ⟨rfl, rfl, rfl⟩
      have hexc1 : Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68)) 1 0 0 = 0 :=
        if_neg (by decide)
      rw [hbas0, hexc0, hexc1, zero_add, add_zero]
      refine le_of_eq ?_
      dsimp only [cFree]
      rw [if_neg hdrop, if_neg hd10]
      have hsw_f : Reentry.ChainBins.Group.spikeW 1 0 0 = false := by decide
      have hsc_100 : Reentry.ChainBins.Group.scalar u j 1 0 0 = R_alpha := by
        unfold Reentry.ChainBins.Group.scalar
        rw [hrFee_eq, hsw_f]; simp [Reentry.ChainBins.Group.wFee, Reentry.ChainBins.Group.hFee]
        try rfl
      rw [hsw_f, if_neg Bool.false_ne_true, if_neg (by decide : (0 : ℕ) ≠ 1), hsc_100]
      refine Eq.trans
        (?_ : _ = R_alpha * rho * (cmVal 1 st.h 1 0 / ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))) ?_
      · dsimp only [cmVal, chordList, mixList, cv, sh]
        simp only [Nat.add_zero, Nat.sub_zero, pow_one, mul_div_assoc', lsum_div]
      · have haDen_ne : (aDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr haDen_pos).ne'
        have h2_20 : (2 : ℚ) ^ 20 ≠ 0 := by positivity
        have h2_60 : (2 : ℚ) ^ 60 ≠ 0 := by positivity
        have h2_p1 : (2 : ℚ) ^ p_j1 ≠ 0 := by positivity
        dsimp only [R_alpha]
        unfold rho
        rw [hp_pow60, add_zero]
        field_simp [haDen_ne, h2_20, h2_60, h2_p1]
        try ring
    · by_cases h010 : a_c = 0 ∧ w_c = 1 ∧ l' = 0
      · -- Marked-older single entry `(0, 1, 0)`: `1 ≤ st.w` implies `1 ≤ j`, hence `1 ≤ R_alpha`!
        rcases h010 with ⟨rfl, rfl, rfl⟩
        have hd10 : ¬ dropCond 1 0 := hdrop
        have hj_pos : 1 ≤ j := by
          by_contra hnot1
          have hw0 : st.w = 0 := hj0_w0 (by omega)
          omega
        have hR1 : 1 ≤ R_alpha := ha_ge1 hj_pos
        have hu0 : unitTL 0 (0 + 1) = 0 := by
          dsimp only [unitTL]; rw [if_neg hd10, if_pos ⟨rfl, rfl⟩]
        have hbas0 : Uniform2754.Small.basic R_alpha unitTL 0 1 0 = 0 := by
          unfold Uniform2754.Small.basic; rw [hu0, mul_zero]
        have hexc0 : excFree (cFree / (2 : ℚ) ^ (p_j + 68)) 0 1 0 = 0 :=
          if_neg (by decide)
        have hexc1 : Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68)) 0 1 0 =
            cOlder / (2 : ℚ) ^ (p_j + 68) := if_pos ⟨rfl, rfl, rfl⟩
        rw [hbas0, hexc0, hexc1, zero_add, zero_add]
        dsimp only [cOlder]
        rw [if_neg hdrop, if_neg hd10]
        have hsw_t : Reentry.ChainBins.Group.spikeW 0 1 0 = true := by decide
        have hsc_010 : Reentry.ChainBins.Group.scalar u j 0 1 0 = 1 := by
          unfold Reentry.ChainBins.Group.scalar
          rw [hsw_t]; simp [Reentry.ChainBins.Group.wFee, Reentry.ChainBins.Group.hFee]
        rw [hsw_t, if_pos rfl, hsc_010]
        simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, pow_one, one_mul]
        refine Eq.trans_le
          (?_ : _ = rho * (cmVal 1 st.h 1 1 / ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))) ?_
        · dsimp only [cmVal, chordList, mixList, cv, sh]
          simp only [mul_div_assoc', lsum_div]
        have hrhs_eq :
            (((aNum : ℚ) * 40 * (2 : ℚ) ^ 20) / ((aDen : ℚ) * 39)) * cmVal 1 st.h 1 1 /
              (2 : ℚ) ^ (p_j + 68) =
            R_alpha * (rho * (cmVal 1 st.h 1 1 / ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))) := by
          dsimp only [R_alpha]
          unfold rho
          rw [hp_pow60]
          have haDen_ne : (aDen : ℚ) ≠ 0 := (Nat.cast_pos.mpr haDen_pos).ne'
          have h2_20 : (2 : ℚ) ^ 20 ≠ 0 := by positivity
          have h2_60 : (2 : ℚ) ^ 60 ≠ 0 := by positivity
          have h2_p1 : (2 : ℚ) ^ p_j1 ≠ 0 := by positivity
          field_simp [haDen_ne, h2_20, h2_60, h2_p1]
          try ring
        rw [hrhs_eq]
        have hfac_nn : 0 ≤ rho * (cmVal 1 st.h 1 1 / ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1)) :=
          mul_nonneg (by unfold rho; norm_num)
            (div_nonneg (hcmVal_nn 1 st.h 1 1) (by positivity))
        simpa only [one_mul, zero_add] using mul_le_mul_of_nonneg_right hR1 hfac_nn
      · -- Generic retained sector (`¬ (t' = 1 ∧ l' = 0)`)
        have hn10 : ¬ (a_c + w_c = 1 ∧ l' = 0) := by
          rintro ⟨ht1, rfl⟩
          have hcases : (a_c = 1 ∧ w_c = 0) ∨ (a_c = 0 ∧ w_c = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h100 ⟨rfl, rfl, rfl⟩
          · exact h010 ⟨rfl, rfl, rfl⟩
        have hexc0 : excFree (cFree / (2 : ℚ) ^ (p_j + 68)) a_c w_c l' = 0 := if_neg h100
        have hexc1 : Uniform2754.Small.exceptional (cOlder / (2 : ℚ) ^ (p_j + 68)) a_c w_c l' = 0 :=
          if_neg h010
        rw [hexc0, hexc1, add_zero, add_zero]
        refine le_of_eq ?_
        try dsimp only
        rw [if_neg hdrop]
        have hsw_f : Reentry.ChainBins.Group.spikeW a_c w_c l' = false :=
          decide_eq_false h010
        rw [hsw_f, if_neg Bool.false_ne_true]
        unfold Uniform2754.Small.basic
        let mult : ℕ := if l' ≥ 2 then 4 ^ l' else 1
        let role : ℕ := if l' = 1 then 2 else 0
        have hu_gen : unitTL l' (a_c + w_c) =
            (((40 ^ (a_c + w_c + l') * mult : ℕ) : ℚ) * (2 : ℚ) ^ 20 /
              ((39 : ℚ) ^ (a_c + w_c + l'))) *
              cmVal (a_c + w_c + l') (st.h - l') (a_c + w_c) role /
              (2 : ℚ) ^ (p_j + 68) := by
          dsimp only [unitTL, mult, role]; rw [if_neg hdrop, if_neg hn10]
        rw [hu_gen]
        have hsc_gen : Reentry.ChainBins.Group.scalar u j a_c w_c l' =
            R_alpha ^ a_c * (2 : ℚ) ^ w_c * (mult : ℚ) := by
          unfold Reentry.ChainBins.Group.scalar
          rw [hrFee_eq, hsw_f]
          have hw_f : Reentry.ChainBins.Group.wFee false = 2 := rfl
          have hh_eq : Reentry.ChainBins.Group.hFee (Reentry.ChainBins.Group.spikeH l') ^ l' =
              (mult : ℚ) := by
            dsimp only [mult]
            rcases l' with _ | _ | l''
            · norm_num [Reentry.ChainBins.Group.spikeH, Reentry.ChainBins.Group.hFee]
            · norm_num [Reentry.ChainBins.Group.spikeH, Reentry.ChainBins.Group.hFee]
            · have hsh_f : Reentry.ChainBins.Group.spikeH (l'' + 2) = false :=
                decide_eq_false (by omega)
              have hge2 : l'' + 2 ≥ 2 := by omega
              rw [hsh_f, if_pos hge2]
              unfold Reentry.ChainBins.Group.hFee
              push_cast; rfl
          rw [hw_f, hh_eq]
        rw [hsc_gen]
        have hrho_m : rho ^ (a_c + w_c + l') =
            (40 : ℚ) ^ (a_c + w_c + l') / (39 : ℚ) ^ (a_c + w_c + l') := by
          unfold rho; exact div_pow 40 39 _
        rw [hrho_m, hp_pow60]
        refine Eq.trans (?_ : _ = R_alpha ^ a_c * (2 : ℚ) ^ w_c * (mult : ℚ) *
            ((40 : ℚ) ^ (a_c + w_c + l') / (39 : ℚ) ^ (a_c + w_c + l')) *
            (cmVal (a_c + w_c + l') (st.h - l') (a_c + w_c) role /
              ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))) ?_
        · dsimp only [cmVal, chordList, mixList, cv, sh, role, mult]
          simp only [mul_div_assoc', lsum_div]
        have h39_ne : (39 : ℚ) ^ (a_c + w_c + l') ≠ 0 := by positivity
        have h2_20 : (2 : ℚ) ^ 20 ≠ 0 := by positivity
        have h2_60 : (2 : ℚ) ^ 60 ≠ 0 := by positivity
        have h2_p1 : (2 : ℚ) ^ p_j1 ≠ 0 := by positivity
        push_cast
        field_simp [h39_ne, h2_20, h2_60, h2_p1]
        try ring

#print axioms mix_foldl_val_gen
#print axioms chord_foldl_val_gen
#print axioms raw_foldl_val_gen
#print axioms sum_items_reverse_gen
#print axioms lsum_div
#print axioms grouped_sectors_le_scaledCst

end StepsR
end
end Uniform2754.ChainDetailed.Product
