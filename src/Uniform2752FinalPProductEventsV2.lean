import Uniform2752FinalPProductEventsV2Fee
import Uniform2752FinalPProductEventsV2Anti
import Uniform2752FinalPProductEventsV2Select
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

#print axioms fee_secant_nonneg
#print axioms fee_z_secant
#print axioms fee_diff_mono
#print axioms fee_dyadic_secant
#print axioms binFee
#print axioms binSum_eq
#print axioms fee_sigma0_split
#print axioms laneTheta_cl_le
#print axioms cstPhysV2_nonneg_all
#print axioms cstPhysV2_anti_all
#print axioms sum_antitone_le_of_prefix_le
#print axioms evalSelList_selectionNum_div
#print axioms cstPhysV2_older_chord
end
end Uniform2754.ChainDetailed.Product
