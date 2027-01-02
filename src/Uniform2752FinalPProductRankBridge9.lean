import Uniform2752FinalPProductRankBridge8

/-!
Statement and proofs; built by the lead before landing.

Port of part 9 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 4941-5435):
`sigmaSplitSpec`, `slotWeightAt`, `checkRowAgainstEdges` domination (carbon §5b). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

/-! #### `sigmaSplitSpec`, `slotWeightAt`, and `checkRowAgainstEdges` Domination -/

theorem sigmaSplitSpec_props {sh i : ℕ} (hi8 : i ≤ 8) :
    let sp := sigmaSplitSpec sh i
    0 < sp.2 ∧
      (sp.1.map Prod.snd).sum = sp.2 ∧
      (sh ≠ 0 → sp = ([(0, 1)], 1)) ∧
      (sh = 0 → 1 ≤ i →
        ∀ g : ℤ → ℚ,
          (sp.1.map fun sw => ((sw.2 : ℚ) / (sp.2 : ℚ)) * g sw.1).sum =
            sigmaLoWt i * g (sigmaShift i) + sigmaHiWt i * g (sigmaShift i + 1)) := by
  intro sp
  simp only [sp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sigmaSplitSpec
    by_cases hsh : (sh == 0) = true
    · rw [if_pos hsh]
      by_cases hi1 : (i == 1) = true
      · rw [if_pos hi1]; norm_num
      · rw [if_neg hi1]
        by_cases hi3 : 3 ≤ i
        · rw [if_pos hi3]; dsimp only; omega
        · rw [if_neg hi3]; norm_num
    · rw [if_neg hsh]; norm_num
  · unfold sigmaSplitSpec
    by_cases hsh : (sh == 0) = true
    · rw [if_pos hsh]
      by_cases hi1 : (i == 1) = true
      · rw [if_pos hi1]; rfl
      · rw [if_neg hi1]
        by_cases hi3 : 3 ≤ i
        · rw [if_pos hi3]
          by_cases hi4 : i ≤ 4 <;>
            simp only [hi4, ite_true, ite_false, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] <;> omega
        · rw [if_neg hi3]; rfl
    · rw [if_neg hsh]; rfl
  · intro hne
    unfold sigmaSplitSpec
    have hfb : (sh == 0) = false := beq_eq_false_iff_ne.mpr hne
    rw [if_neg (by simpa [hfb])]
  · intro hsh0 hi1 g
    subst hsh0
    interval_cases i <;>
      unfold sigmaSplitSpec sigmaLoWt sigmaHiWt sigmaShift Reentry.sigma0 <;>
      norm_num [sigmaShift] <;> ring

theorem foldl_sp_eq (targetM beta d idx : ℕ) :
    ∀ (xs : List (ℤ × ℕ)) (init : ℕ),
      xs.foldl (fun acc2 sw =>
        if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 == (idx : ℤ) then
          acc2 + sw.2 * d
        else acc2) init =
      init + (xs.map fun sw =>
        if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = (idx : ℤ) then
          sw.2 * d
        else 0).sum
  | [], init => by simp
  | sw :: rest, init => by
      rw [List.foldl_cons, foldl_sp_eq targetM beta d idx rest]
      simp only [List.map_cons, List.sum_cons]
      by_cases he : (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = (idx : ℤ)
      · rw [if_pos (beq_iff_eq.mpr he), if_pos he]; omega
      · rw [if_neg (mt beq_iff_eq.mp he), if_neg he]; omega

theorem slotWeightAt_succ_eq (targetM : ℕ) (pref : List ℕ)
    (sp : List (ℤ × ℕ) × ℕ) (ν : ℕ) :
    slotWeightAt targetM pref sp (ν + 1) =
      ∑ beta ∈ Finset.range 16,
        (sp.1.map fun sw =>
          if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
            sw.2 * (pref.getD (beta + 1) 0 - pref.getD beta 0)
          else 0).sum := by
  unfold slotWeightAt
  have hne : ((ν + 1 == 0) = true) ↔ False := by simp
  rw [if_neg (by simp)]
  have haux : ∀ (n init : ℕ),
      (List.range n).foldl (fun acc beta =>
        let d := pref.getD (beta + 1) 0 - pref.getD beta 0
        if d == 0 then acc
        else
          sp.1.foldl (fun acc2 sw =>
            if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 == ((ν + 1 : ℕ) : ℤ) then
              acc2 + sw.2 * d
            else acc2) acc) init =
      init + ∑ beta ∈ Finset.range n,
        (sp.1.map fun sw =>
          if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
            sw.2 * (pref.getD (beta + 1) 0 - pref.getD beta 0)
          else 0).sum := by
    intro n
    induction n with
    | zero => intro init; simp
    | succ n ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih init, Finset.sum_range_succ]
        let d := pref.getD (n + 1) 0 - pref.getD n 0
        by_cases hd0 : (d == 0) = true
        · change (if (d == 0) = true then _ else _) = _
          rw [if_pos hd0]
          have hd_eq : pref.getD (n + 1) 0 - pref.getD n 0 = 0 := beq_iff_eq.mp hd0
          have hsum0 : (sp.1.map fun sw : ℤ × ℕ =>
              if (5 : ℤ) + (n : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
                sw.2 * (pref.getD (n + 1) 0 - pref.getD n 0)
              else 0).sum = 0 := by
            rw [hd_eq]
            induction sp.1 with
            | nil => rfl
            | cons sw rest ihr => simp [ihr]
          rw [hsum0]
          simp only [Nat.add_zero]
        · change (if (d == 0) = true then _ else _) = _
          rw [if_neg hd0, foldl_sp_eq, Nat.add_assoc]
  rw [haux 16 0, Nat.zero_add]

theorem checkPrefLoop_spec (scale : ℕ) (cFn eFn : ℕ → ℕ) :
    ∀ (n : ℕ),
      let res := (List.range n).foldl (fun (st : Bool × ℕ × ℕ) idx =>
        let cP := st.2.1 + cFn idx
        let eP := st.2.2 + eFn idx
        (st.1 && decide ((cP <<< 60) ≤ scale * eP), cP, eP)) (true, 0, 0)
      res.2.1 = ∑ idx ∈ Finset.range n, cFn idx ∧
      res.2.2 = ∑ idx ∈ Finset.range n, eFn idx ∧
      (res.1 = true → ∀ m < n,
        (∑ idx ∈ Finset.range (m + 1), cFn idx) * 2 ^ 60 ≤
          scale * ∑ idx ∈ Finset.range (m + 1), eFn idx)
  | 0 => ⟨by simp, by simp, fun _ _ hm => (Nat.not_lt_zero _ hm).elim⟩
  | n + 1 => by
      obtain ⟨hc, he, hok⟩ := checkPrefLoop_spec scale cFn eFn n
      dsimp only at hc he hok ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (fun (st : Bool × ℕ × ℕ) idx =>
        (st.1 && decide (((st.2.1 + cFn idx) <<< 60) ≤ scale * (st.2.2 + eFn idx)),
          st.2.1 + cFn idx, st.2.2 + eFn idx)) (true, 0, 0) = st at hc he hok ⊢
      obtain ⟨ok, cP, eP⟩ := st
      dsimp only at hc he hok ⊢
      subst hc he
      refine ⟨(Finset.sum_range_succ _ _).symm, (Finset.sum_range_succ _ _).symm,
        fun hall m hm => ?_⟩
      obtain ⟨hprev, hcur⟩ := Bool.and_eq_true_iff.mp hall
      by_cases hlt : m < n
      · exact hok hprev m hlt
      · have hmn : m = n := by omega
        subst hmn
        have hdec := of_decide_eq_true hcur
        rw [Nat.shiftLeft_eq] at hdec
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact hdec

theorem checkRowAgainstEdges_dom {sh k targetM N : ℕ}
    (hN : 0 < N) (hkm : k + targetM ≤ 8)
    {es : List CompactEdge} (hwf : checkEdgesWellFormed es = true)
    {ea eb : ℕ} (heb16 : eb < 16)
    {pref : List ℕ} (hvp : ValidPref pref)
    (hchk : checkRowAgainstEdges sh k targetM
      (2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ targetM))
      es (16 * ea + eb) pref = true)
    (cFlat : ℕ) (cBin : ℕ → ℕ)
    (hpref_dom : ∀ idx ≤ 16, cFlat + ∑ β ∈ Finset.range idx, cBin β ≤ pref.getD idx 0)
    {r : ℕ} (_hr : r ≤ 48) (vShift : ℕ)
    (V_succ : ℕ → ℚ)
    (hV_nn : ∀ r' ≤ 48, 0 ≤ V_succ r')
    (hV_anti : ∀ r' < 48, V_succ (r' + 1) ≤ V_succ r') :
    let den := 2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ targetM)
    let i := k + targetM - ea - eb
    let sp := sigmaSplitSpec sh i
    let Y17 : ℕ → ℚ
      | 0 => V_succ 0
      | β + 1 =>
          (sp.1.map fun sw =>
            ((sw.2 : ℚ) / (sp.2 : ℚ)) *
              V_succ (cl r ((β : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ)))).sum
    ∃ e ∈ es, e.a = ea ∧ e.b = eb ∧
      ((cFlat : ℚ) * Y17 0 + ∑ β ∈ Finset.range 16, (cBin β : ℚ) * Y17 (β + 1)) / (den : ℚ) ≤
        laneMix (fun _ _ r' => V_succ r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift (edgeVec e) / (2 : ℚ) ^ 60 := by
  intro den i sp Y17
  have hden_pos : 0 < den := by
    dsimp only [den]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.pow_pos (Nat.mul_pos (by norm_num) hN)))
      (Nat.pow_pos (Nat.mul_pos (by norm_num) hN))
  unfold checkRowAgainstEdges at hchk
  obtain ⟨n1, n2⟩ := nibble_of_pair (a := ea) heb16
  rw [n1, n2] at hchk
  by_cases hguard : (!((pref.length == 17) && decide (ea + eb ≤ k + targetM))) = true
  · rw [if_pos hguard] at hchk; cases hchk
  · rw [if_neg hguard] at hchk
    cases hfind : es.find? (fun e => e.a == ea && e.b == eb) with
    | none => rw [hfind] at hchk; cases hchk
    | some e =>
        rw [hfind] at hchk
        try dsimp only at hchk
        obtain ⟨hrange_ok, hloop_ok⟩ := Bool.and_eq_true_iff.mp hchk
        have he_mem : e ∈ es := List.mem_of_find?_eq_some hfind
        have he_pred : (e.a == ea && e.b == eb) = true := by
          have h := List.find?_some hfind
          exact h
        obtain ⟨hea_b, heb_b⟩ := Bool.and_eq_true_iff.mp he_pred
        have hi8 : i ≤ 8 := by omega
        obtain ⟨hsp_pos, hsp_sum, _, _⟩ := sigmaSplitSpec_props (sh := sh) hi8
        let Y21 : ℕ → ℚ
          | 0 => V_succ 0
          | ν + 1 => V_succ (cl r (((ν : ℤ) + 1) - 5 + (vShift : ℤ)))
        have hV_anti_le : ∀ {r1 r2 : ℕ}, r1 ≤ r2 → r2 ≤ 48 → V_succ r2 ≤ V_succ r1 := by
          intro r1 r2 h12 h2_48
          induction r2, h12 using Nat.le_induction with
          | base => exact le_rfl
          | succ n _ ihn => exact (hV_anti n (by omega)).trans (ihn (by omega))
        -- Antitonicity & nonnegativity of `Y17`
        have hY17_nn : 0 ≤ Y17 16 := by
          dsimp only [Y17]
          refine List.sum_nonneg ?_
          intro x hx
          obtain ⟨sw, _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (hV_nn _ (cl_le r _))
        have hY17_anti : ∀ m < 16, Y17 (m + 1) ≤ Y17 m := by
          intro m hm16
          cases m with
          | zero =>
              dsimp only [Y17]
              have hle_zero : ∀ sw ∈ sp.1,
                  ((sw.2 : ℚ) / (sp.2 : ℚ)) *
                    V_succ (cl r ((0 : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ))) ≤
                  ((sw.2 : ℚ) / (sp.2 : ℚ)) * V_succ 0 :=
                fun sw _ => mul_le_mul_of_nonneg_left
                  (hV_anti_le (Nat.zero_le _) (cl_le r _))
                  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              refine (List.sum_le_sum hle_zero).trans (le_of_eq ?_)
              have hsum_w : (sp.1.map fun sw : ℤ × ℕ => ((sw.2 : ℚ) / (sp.2 : ℚ)) * V_succ 0).sum =
                  (((sp.1.map Prod.snd).sum : ℕ) : ℚ) / (sp.2 : ℚ) * V_succ 0 := by
                induction sp.1 with
                | nil => simp
                | cons sw rest ihr =>
                    simp only [List.map_cons, List.sum_cons, ihr, Nat.cast_add]
                    ring
              rw [hsum_w, hsp_sum, div_self (Nat.cast_pos.mpr hsp_pos).ne', one_mul]
          | succ β =>
              dsimp only [Y17]
              refine List.sum_le_sum fun sw _ => ?_
              refine mul_le_mul_of_nonneg_left ?_
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              exact hV_anti_le (cl_mono r (by push_cast; omega)) (cl_le r _)
        -- Step 1: `sum_antitone_le_of_prefix_le 16` from `c` to `d` (`pref` differences)
        let cVec : ℕ → ℚ
          | 0 => (cFlat : ℚ)
          | β + 1 => (cBin β : ℚ)
        let dNat : ℕ → ℕ
          | 0 => pref.getD 0 0
          | β + 1 => pref.getD (β + 1) 0 - pref.getD β 0
        let dVec (pos : ℕ) : ℚ := (dNat pos : ℚ)
        have hdNat_pref : ∀ idx ≤ 16, ∑ pos ∈ Finset.range (idx + 1), dNat pos = pref.getD idx 0 := by
          intro idx
          induction idx with
          | zero => intro _; simp [dNat]
          | succ idx ih =>
              intro hle
              rw [Finset.sum_range_succ, ih (by omega)]
              have hmono := hvp.2 idx (by omega)
              dsimp only [dNat]
              omega
        have hstep1 := sum_antitone_le_of_prefix_le 16 cVec dVec Y17 hY17_anti hY17_nn
          (fun idx hidx => by
            have hc_sum : ∑ pos ∈ Finset.range (idx + 1), cVec pos =
                ((cFlat + ∑ β ∈ Finset.range idx, cBin β : ℕ) : ℚ) := by
              rw [Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
              try rfl
            have hd_sum : ∑ pos ∈ Finset.range (idx + 1), dVec pos = (pref.getD idx 0 : ℚ) := by
              dsimp only [dVec]
              rw [← Nat.cast_sum, hdNat_pref idx hidx]
            rw [hc_sum, hd_sum]
            exact Nat.cast_le.mpr (hpref_dom idx hidx))
        -- Identity: `(sp.2 : ℚ) * ∑_{pos < 17} dVec pos * Y17 pos = ∑_{idx < 21} slotWeightAt idx * Y21 idx`
        have hsp_ne : (sp.2 : ℚ) ≠ 0 := (Nat.cast_pos.mpr hsp_pos).ne'
        have hreorg :
            (sp.2 : ℚ) * (∑ pos ∈ Finset.range 17, dVec pos * Y17 pos) =
              ∑ idx ∈ Finset.range 21, (slotWeightAt targetM pref sp idx : ℚ) * Y21 idx := by
          rw [Finset.sum_range_succ' _ 16, Finset.sum_range_succ' _ 20, add_comm _ (dVec 0 * Y17 0),
            add_comm _ ((slotWeightAt targetM pref sp 0 : ℚ) * Y21 0), mul_add]
          have h0_eq : (sp.2 : ℚ) * (dVec 0 * Y17 0) =
              (slotWeightAt targetM pref sp 0 : ℚ) * Y21 0 := by
            unfold slotWeightAt
            rw [if_pos (show ((0 : ℕ) == 0) = true from rfl)]
            dsimp only [dVec, dNat, Y17, Y21]
            push_cast
            ring
          rw [h0_eq]
          refine congrArg (((slotWeightAt targetM pref sp 0 : ℚ) * Y21 0) + ·) ?_
          rw [Finset.mul_sum]
          simp_rw [slotWeightAt_succ_eq, Nat.cast_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun beta hbeta => ?_
          have hbeta16 : beta < 16 := Finset.mem_range.mp hbeta
          let d_b := pref.getD (beta + 1) 0 - pref.getD beta 0
          dsimp only [dVec, dNat, Y17, Y21]
          change (sp.2 : ℚ) * ((d_b : ℚ) *
              (sp.1.map fun sw =>
                ((sw.2 : ℚ) / (sp.2 : ℚ)) *
                  V_succ (cl r ((beta : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ)))).sum) =
            ∑ ν ∈ Finset.range 20,
              (((sp.1.map fun sw =>
                if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
                  sw.2 * d_b
                else 0).sum : ℕ) : ℚ) *
              V_succ (cl r (((ν : ℤ) + 1) - 5 + (vShift : ℤ)))
          by_cases hdb0 : d_b = 0
          · have hl0 : (sp.2 : ℚ) * ((d_b : ℚ) *
                (sp.1.map fun sw =>
                  ((sw.2 : ℚ) / (sp.2 : ℚ)) *
                    V_succ (cl r ((beta : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ)))).sum) = 0 := by
              rw [hdb0]; simp
            have hr0 : ∀ ν ∈ Finset.range 20,
                (((sp.1.map fun sw : ℤ × ℕ =>
                  if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
                    sw.2 * d_b
                  else 0).sum : ℕ) : ℚ) *
                V_succ (cl r (((ν : ℤ) + 1) - 5 + (vShift : ℤ))) = 0 := by
              intro ν _
              have hs0 : (sp.1.map fun sw : ℤ × ℕ =>
                  if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
                    sw.2 * d_b
                  else 0).sum = 0 := by
                rw [hdb0]
                induction sp.1 with
                | nil => rfl
                | cons sw rest ihr => simp [ihr]
              rw [hs0]; simp
            rw [hl0, Finset.sum_eq_zero hr0]
          · -- `d_b ≠ 0`: extract range `[1, 20]` from `slotRangeOk`
            unfold slotRangeOk at hrange_ok
            have hb_ok := List.all_eq_true.mp hrange_ok beta (List.mem_range.mpr hbeta16)
            have hdb_false : ((pref.getD (beta + 1) 0 - pref.getD beta 0 == 0) = true) ↔ False := by
              rw [beq_iff_eq]; exact ⟨fun h => hdb0 h, False.elim⟩
            try dsimp only at hb_ok
            rw [if_neg (by simpa [d_b] using beq_eq_false_iff_ne.mpr hdb0)] at hb_ok
            have hsw_range : ∀ sw ∈ sp.1, sw.2 ≠ 0 →
                (1 : ℤ) ≤ (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 ∧
                (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 ≤ 20 := by
              intro sw hsw hsw_nz
              have hs := List.all_eq_true.mp hb_ok sw hsw
              try dsimp only at hs
              rw [if_neg (by simpa using beq_eq_false_iff_ne.mpr hsw_nz)] at hs
              obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp hs
              exact ⟨of_decide_eq_true lo, of_decide_eq_true hi⟩
            -- Prove by induction on `ls : List (ℤ × ℕ)` with the range property
            have hls_eq : ∀ (ls : List (ℤ × ℕ)),
                (∀ sw ∈ ls, sw.2 ≠ 0 →
                  (1 : ℤ) ≤ (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 ∧
                  (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 ≤ 20) →
                (sp.2 : ℚ) * ((d_b : ℚ) *
                  (ls.map fun sw =>
                    ((sw.2 : ℚ) / (sp.2 : ℚ)) *
                      V_succ (cl r ((beta : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ)))).sum) =
                ∑ ν ∈ Finset.range 20,
                  (((ls.map fun sw =>
                    if (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν + 1 : ℕ) : ℤ) then
                      sw.2 * d_b
                    else 0).sum : ℕ) : ℚ) *
                  V_succ (cl r (((ν : ℤ) + 1) - 5 + (vShift : ℤ))) := by
              intro ls
              induction ls with
              | nil => intro _; simp
              | cons sw rest ihr =>
                  intro hls
                  simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul,
                    Finset.sum_add_distrib, mul_add]
                  rw [ihr (fun u hu => hls u (List.mem_cons_of_mem _ hu))]
                  refine congrArg (· + _) ?_
                  by_cases hsw0 : sw.2 = 0
                  · rw [hsw0]; simp
                  · obtain ⟨hlo, hhi⟩ := hls sw (List.mem_cons_self ..) hsw0
                    let ν₀ : ℕ := ((5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 - 1).toNat
                    have hν₀_lt : ν₀ < 20 ∧
                        (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 = ((ν₀ + 1 : ℕ) : ℤ) := by
                      let idxZ : ℤ := (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1
                      change (idxZ - 1).toNat < 20 ∧ idxZ = (((idxZ - 1).toNat + 1 : ℕ) : ℤ)
                      have hnn : 0 ≤ idxZ - 1 := by dsimp only [idxZ] at hlo ⊢; omega
                      have hto : ((idxZ - 1).toNat : ℤ) = idxZ - 1 := Int.toNat_of_nonneg hnn
                      have hltZ : ((idxZ - 1).toNat : ℤ) < 20 := by
                        rw [hto]; dsimp only [idxZ] at hhi ⊢; omega
                      exact ⟨by exact_mod_cast hltZ, by push_cast; omega⟩
                    rw [Finset.sum_eq_single ν₀]
                    · rw [if_pos (by exact_mod_cast hν₀_lt.2)]
                      have hshift_eq :
                          (((ν₀ : ℤ) + 1) - 5 + (vShift : ℤ)) =
                            (beta : ℤ) - (targetM : ℤ) + sw.1 + (vShift : ℤ) := by
                        have hcast := hν₀_lt.2
                        push_cast at hcast
                        omega
                      rw [hshift_eq]
                      push_cast
                      field_simp [hsp_ne]
                    · intro ν _ hne
                      have hneZ : (5 : ℤ) + (beta : ℤ) - (targetM : ℤ) + sw.1 ≠ ((ν + 1 : ℕ) : ℤ) := by
                        rw [hν₀_lt.2]
                        exact_mod_cast fun h => hne (Nat.succ.inj h).symm
                      rw [if_neg (by exact_mod_cast hneZ)]; simp
                    · intro hna
                      exact (hna (Finset.mem_range.mpr hν₀_lt.1)).elim
            exact hls_eq sp.1 hsw_range
        -- Step 2: `sum_antitone_le_of_prefix_le 20` on `Y21`
        have hY21_nn : 0 ≤ Y21 20 := hV_nn _ (cl_le r _)
        have hY21_anti : ∀ m < 20, Y21 (m + 1) ≤ Y21 m := by
          intro m _
          cases m with
          | zero =>
              dsimp only [Y21]
              exact hV_anti_le (Nat.zero_le _) (cl_le r _)
          | succ ν =>
              dsimp only [Y21]
              exact hV_anti_le (cl_mono r (by push_cast; omega)) (cl_le r _)
        have hloop : ∀ m < 21,
            (∑ idx ∈ Finset.range (m + 1), slotWeightAt targetM pref sp idx) * 2 ^ 60 ≤
              den * sp.2 * ∑ idx ∈ Finset.range (m + 1), edgeSlotAt e idx := by
          have hspec := (checkPrefLoop_spec (den * sp.2)
            (slotWeightAt targetM pref sp) (edgeSlotAt e) 21).2.2
          generalize List.range 21 = l at hspec hloop_ok
          exact hspec hloop_ok
        have hden_sp_pos : (0 : ℚ) < (den : ℚ) * (sp.2 : ℚ) := by
          exact_mod_cast Nat.mul_pos hden_pos hsp_pos
        have hstep2 := sum_antitone_le_of_prefix_le 20
          (fun idx => (slotWeightAt targetM pref sp idx : ℚ) / ((den : ℚ) * (sp.2 : ℚ)))
          (fun idx => (edgeSlotAt e idx : ℚ) / (2 : ℚ) ^ 60)
          Y21 hY21_anti hY21_nn
          (fun m hm20 => by
            have hnat := hloop m (Nat.lt_succ_of_le hm20)
            have hrat : (∑ idx ∈ Finset.range (m + 1), (slotWeightAt targetM pref sp idx : ℚ)) *
                (2 : ℚ) ^ 60 ≤
              ((den : ℚ) * (sp.2 : ℚ)) *
                (∑ idx ∈ Finset.range (m + 1), (edgeSlotAt e idx : ℚ)) := by
              exact_mod_cast hnat
            rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff₀ hden_sp_pos (by positivity)]
            exact hrat.trans_eq (mul_comm _ _))
        -- Assemble `hstep1`, `hreorg`, and `hstep2`
        refine ⟨e, he_mem, beq_iff_eq.mp hea_b, beq_iff_eq.mp heb_b, ?_⟩
        have hlhs_c :
            ((cFlat : ℚ) * Y17 0 + ∑ β ∈ Finset.range 16, (cBin β : ℚ) * Y17 (β + 1)) /
              (den : ℚ) =
            (∑ pos ∈ Finset.range 17, cVec pos * Y17 pos) / (den : ℚ) := by
          rw [Finset.sum_range_succ' (fun pos => cVec pos * Y17 pos) 16]
          exact congrArg (· / (den : ℚ)) (add_comm _ _)
        have hmid_eq :
            (∑ pos ∈ Finset.range 17, dVec pos * Y17 pos) / (den : ℚ) =
              ∑ idx ∈ Finset.range 21,
                ((slotWeightAt targetM pref sp idx : ℚ) / ((den : ℚ) * (sp.2 : ℚ))) * Y21 idx := by
          simp_rw [div_mul_eq_mul_div]
          rw [← Finset.sum_div, ← hreorg, mul_comm (den : ℚ) (sp.2 : ℚ),
            mul_div_mul_left _ _ hsp_ne]
        have hrhs_edge :
            (∑ idx ∈ Finset.range 21, ((edgeSlotAt e idx : ℚ) / (2 : ℚ) ^ 60) * Y21 idx) =
              laneMix (fun _ _ r' => V_succ r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift (edgeVec e) /
                (2 : ℚ) ^ 60 := by
          simp_rw [div_mul_eq_mul_div]
          rw [← Finset.sum_div, Finset.sum_range_succ', add_comm]
          refine congrArg (· / (2 : ℚ) ^ 60) ?_
          unfold laneMix edgeSlotAt edgeVec
          simp
          rfl
        rw [hlhs_c]
        exact (div_le_div_of_nonneg_right hstep1 (Nat.cast_nonneg _)).trans
          (hmid_eq.trans_le (hstep2.trans_eq hrhs_edge))

theorem noDupEdges_subsum {S : Finset (ℕ × ℕ)} (val : ℕ × ℕ → ℚ) :
    ∀ (es : List CompactEdge),
      noDupEdges es = true →
      ∀ (g : CompactEdge → ℚ),
        (∀ e ∈ es, 0 ≤ g e) →
        (∀ p ∈ S, val p ≤ 0 ∨ ∃ e ∈ es, e.a = p.1 ∧ e.b = p.2 ∧ val p ≤ g e) →
        ∑ p ∈ S, val p ≤ (es.map g).sum
  | [], _, _, _, hall => by
      simp only [List.map_nil, List.sum_nil]
      refine Finset.sum_nonpos fun p hp => ?_
      rcases hall p hp with hle | ⟨_, hm, _⟩
      · exact hle
      · exact (List.not_mem_nil hm).elim
  | e₀ :: rest, hnd, g, hgnn, hall => by
      unfold noDupEdges at hnd
      obtain ⟨hneq_all, hnd_rest⟩ := Bool.and_eq_true_iff.mp hnd
      have hrest_ne : ∀ e' ∈ rest, ¬ (e'.a = e₀.a ∧ e'.b = e₀.b) := by
        intro e' he' ⟨ha, hb⟩
        have h := List.all_eq_true.mp hneq_all e' he'
        rw [ha, hb] at h
        simp at h
      have hsub_rest :
          ∑ p ∈ S.erase (e₀.a, e₀.b), val p ≤ (rest.map g).sum := by
        refine noDupEdges_subsum val rest hnd_rest g
          (fun e he => hgnn e (List.mem_cons_of_mem _ he))
          (fun p hp => ?_)
        obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
        rcases hall p hpS with hle | ⟨e, he_mem, hea, heb, hval⟩
        · exact Or.inl hle
        · rcases List.mem_cons.mp he_mem with rfl | he_rest
          · exact (hp_ne (Prod.ext hea.symm heb.symm)).elim
          · exact Or.inr ⟨e, he_rest, hea, heb, hval⟩
      simp only [List.map_cons, List.sum_cons]
      have hg0 : 0 ≤ g e₀ := hgnn e₀ (List.mem_cons_self ..)
      by_cases hmem0 : (e₀.a, e₀.b) ∈ S
      · rw [← Finset.add_sum_erase S val hmem0]
        refine add_le_add ?_ hsub_rest
        rcases hall (e₀.a, e₀.b) hmem0 with hle | ⟨e, he_mem, hea, heb, hval⟩
        · exact hle.trans hg0
        · rcases List.mem_cons.mp he_mem with rfl | he_rest
          · exact hval
          · exact (hrest_ne e he_rest ⟨hea, heb⟩).elim
      · rw [Finset.erase_eq_of_notMem hmem0] at hsub_rest
        linarith

end Uniform2754.ChainDetailed.Product.RankCert
