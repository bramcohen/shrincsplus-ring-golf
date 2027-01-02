import Uniform2752FinalPProductRankBridge9
import Uniform2752FinalPProductRankStepNarrow

/-!
Statement and proofs; built by the lead before landing.

Final part of the port of carbon-a1 `Uniform2752FinalPProductRanksV2` (§1 dispatch, lines 91-122 and
a rewritten `certified_group_ok`; `rankGroup_step_le`, lines 5579-6056). `rowV2` is main's
`RankStep.rowV2` (identical to carbon's, lines 5441-5457).

* `RankCert.fullSlices`, `RankCert.FullSlicesHold` and `RankStepHoldsNarrow` are defined in
  `Uniform2752FinalPProductRankStepNarrow`. `FullSlicesHold` (`checkShapeSlice` is `true` on the 21
  full slices `(sh, m, 0, 8 - m)`) is the one NAMED INPUT here, taken as a hypothesis; it is to be
  discharged by the per-slice kernel certificates.
* The `hzero` premise of `decodeOneAB_exact_counts` (bins vanish outside `0 < k' ∧ ea + eb < k' + m`)
  is discharged by `htrueBin_zero`, from `ChainActive.pattern` and conservation. The bound
  `fBin β < uBaseNat` is not a hypothesis: `decodeOneAB_exact_counts` derives it from the decoder's
  own `allBins.toNat < uBaseNat` check, i.e. from `hdec`.
* `rankStepHoldsNarrow_of_slices : FullSlicesHold → RankStepHoldsNarrow sharedEBank`.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankCert
open RankStep (rowV2)
open scoped Classical BigOperators

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

theorem RankCert.extract_slice {sh m kLo kHi k outR : ℕ}
    (hslice : checkShapeSlice sh m kLo kHi = true)
    (hlo : kLo ≤ k) (hhi : k ≤ kHi)
    (hr : if sh < 4 ∨ m = 0 then outR = 0 else outR < 3) :
    checkOneGroup sh outR k m (shapeRadix sh)
      (accumCorners sh m kLo kHi).1 (accumCorners sh m kLo kHi).2 (k - kLo) = true := by
  unfold checkShapeSlice at hslice
  dsimp only at hslice
  have hkIdx : k - kLo ∈ List.range (kHi + 1 - kLo) :=
    List.mem_range.mpr (by omega)
  have hallR := List.all_eq_true.mp hslice (k - kLo) hkIdx
  have hk_eq : kLo + (k - kLo) = k := by omega
  rw [hk_eq] at hallR
  have hmemR : outR ∈ (if sh < 4 || m == 0 then [0] else [0, 1, 2]) := by
    by_cases hc : sh < 4 ∨ m = 0
    · rw [if_pos hc] at hr
      have hcb : (decide (sh < 4) || (m == 0)) = true := by
        rcases hc with h1 | h2
        · rw [decide_eq_true h1, Bool.true_or]
        · subst h2; simp
      change outR ∈ (if (decide (sh < 4) || (m == 0)) = true then [0] else [0, 1, 2])
      rw [if_pos hcb, hr]
      simp
    · rw [if_neg hc] at hr
      have hcb : ¬ ((decide (sh < 4) || (m == 0)) = true) := by
        intro hb
        rcases Bool.or_eq_true_iff.mp hb with h1 | h2
        · exact hc (Or.inl (of_decide_eq_true h1))
        · exact hc (Or.inr (beq_iff_eq.mp h2))
      change outR ∈ (if (decide (sh < 4) || (m == 0)) = true then [0] else [0, 1, 2])
      rw [if_neg hcb]
      interval_cases outR <;> simp
  exact List.all_eq_true.mp hallR outR hmemR

theorem RankCert.certified_group_ok (hS : RankCert.FullSlicesHold) {sh outR k m : ℕ}
    (hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 4 ∨ sh = 5)
    (hm4 : m ≤ 4) (h0 : sh = 0 → m = 0) (hkm : k + m ≤ 8)
    (hr : if sh < 4 ∨ m = 0 then outR = 0 else outR < 3) :
    ∃ kLo kHi : ℕ, kLo ≤ k ∧ k ≤ kHi ∧
      checkOneGroup sh outR k m (shapeRadix sh)
        (accumCorners sh m kLo kHi).1 (accumCorners sh m kLo kHi).2 (k - kLo) = true := by
  have hmem : (sh, m, 0, 8 - m) ∈ RankCert.fullSlices := by
    rcases hsh with rfl | rfl | rfl | rfl | rfl
    · rw [h0 rfl]; decide
    all_goals (interval_cases m <;> decide)
  exact ⟨0, 8 - m, Nat.zero_le k, by omega,
    RankCert.extract_slice (hS _ hmem) (Nat.zero_le k) (by omega) hr⟩

/-- Rearrangement for the retained branch of `rankGroup_step_le`. -/
theorem RankCert.retained_rearrange {Z : Type} [Fintype Z] (M D1 c d : ℚ) (C : Z → ℕ → ℚ)
    (Y : ℕ → ℚ) (hD1 : D1 ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    M / D1 * ((∑ z, ∑ β ∈ Finset.range 16, C z β * Y β) / c / d) =
      (∑ β ∈ Finset.range 16, (∑ z, M * C z β) * Y β) / (D1 * (d * c)) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range 16)]
  have hM : (∑ z, ∑ β ∈ Finset.range 16, M * C z β * Y β) =
      M * ∑ z, ∑ β ∈ Finset.range 16, C z β * Y β := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hM]
  field_simp

/-- The role-combined basis polynomial of `checkOneGroup` (role row `rr`). -/
def RankCert.polyT (tb : List (List PolyAB)) (kIdx rr : ℕ) : PolyAB :=
  combineRolePoly rr (getBasisPoly tb 0 kIdx) (getBasisPoly tb 1 kIdx) (getBasisPoly tb 2 kIdx)
    (getBasisPoly tb 3 kIdx) (getBasisPoly tb 4 kIdx)

/-- What a passing `checkOneGroup` gives: well-formed edges, and a row list `rows` that passes
`checkRowAgainstEdges` and is produced by `pairPrefs` (merged over `rr = 2..5` for role 2). -/
theorem RankCert.checkOneGroup_spec {sh outR k targetM N : ℕ} {tb sb : List (List PolyAB)}
    {kIdx : ℕ} (h : checkOneGroup sh outR k targetM N tb sb kIdx = true) :
    checkEdgesWellFormed (sharedEBank.get (groupIdx sh outR k targetM)) = true ∧
    ∃ rows : List (ℕ × List ℕ),
      (∀ pr ∈ rows, checkRowAgainstEdges sh k targetM
        (2048 * N * ((16 * N) ^ k) * ((32768 * N) ^ targetM))
        (sharedEBank.get (groupIdx sh outR k targetM)) pr.1 pr.2 = true) ∧
      (outR = 0 → pairPrefs k targetM (getBasisPoly tb 0 kIdx) (getBasisPoly sb 0 kIdx) =
        some rows) ∧
      (outR = 1 → pairPrefs k targetM (RankCert.polyT tb kIdx 1) (RankCert.polyT sb kIdx 1) =
        some rows) ∧
      (outR ≠ 0 → outR ≠ 1 → ∃ r2 r3 r4 r5,
        pairPrefs k targetM (RankCert.polyT tb kIdx 2) (RankCert.polyT sb kIdx 2) = some r2 ∧
        pairPrefs k targetM (RankCert.polyT tb kIdx 3) (RankCert.polyT sb kIdx 3) = some r3 ∧
        pairPrefs k targetM (RankCert.polyT tb kIdx 4) (RankCert.polyT sb kIdx 4) = some r4 ∧
        pairPrefs k targetM (RankCert.polyT tb kIdx 5) (RankCert.polyT sb kIdx 5) = some r5 ∧
        rows = mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5)) := by
  unfold checkOneGroup at h
  dsimp only at h
  by_cases hwf : checkEdgesWellFormed (sharedEBank.get (groupIdx sh outR k targetM)) = true
  · rw [if_neg (by simp [hwf])] at h
    refine ⟨hwf, ?_⟩
    split at h
    · exact absurd h (by decide)
    · rename_i rows hopt
      refine ⟨rows, fun pr hpr => List.all_eq_true.mp h pr hpr, ?_, ?_, ?_⟩
      · intro h0
        subst h0
        simpa using hopt
      · intro h1
        subst h1
        simpa [RankCert.polyT] using hopt
      · intro h0 h1
        rw [if_neg (by simpa using h0), if_neg (by simpa using h1)] at hopt
        generalize e2 : pairPrefs k targetM
          (combineRolePoly 2 (getBasisPoly tb 0 kIdx) (getBasisPoly tb 1 kIdx) (getBasisPoly tb 2 kIdx)
            (getBasisPoly tb 3 kIdx) (getBasisPoly tb 4 kIdx))
          (combineRolePoly 2 (getBasisPoly sb 0 kIdx) (getBasisPoly sb 1 kIdx) (getBasisPoly sb 2 kIdx)
            (getBasisPoly sb 3 kIdx) (getBasisPoly sb 4 kIdx)) = o2 at hopt
        generalize e3 : pairPrefs k targetM
          (combineRolePoly 3 (getBasisPoly tb 0 kIdx) (getBasisPoly tb 1 kIdx) (getBasisPoly tb 2 kIdx)
            (getBasisPoly tb 3 kIdx) (getBasisPoly tb 4 kIdx))
          (combineRolePoly 3 (getBasisPoly sb 0 kIdx) (getBasisPoly sb 1 kIdx) (getBasisPoly sb 2 kIdx)
            (getBasisPoly sb 3 kIdx) (getBasisPoly sb 4 kIdx)) = o3 at hopt
        generalize e4 : pairPrefs k targetM
          (combineRolePoly 4 (getBasisPoly tb 0 kIdx) (getBasisPoly tb 1 kIdx) (getBasisPoly tb 2 kIdx)
            (getBasisPoly tb 3 kIdx) (getBasisPoly tb 4 kIdx))
          (combineRolePoly 4 (getBasisPoly sb 0 kIdx) (getBasisPoly sb 1 kIdx) (getBasisPoly sb 2 kIdx)
            (getBasisPoly sb 3 kIdx) (getBasisPoly sb 4 kIdx)) = o4 at hopt
        generalize e5 : pairPrefs k targetM
          (combineRolePoly 5 (getBasisPoly tb 0 kIdx) (getBasisPoly tb 1 kIdx) (getBasisPoly tb 2 kIdx)
            (getBasisPoly tb 3 kIdx) (getBasisPoly tb 4 kIdx))
          (combineRolePoly 5 (getBasisPoly sb 0 kIdx) (getBasisPoly sb 1 kIdx) (getBasisPoly sb 2 kIdx)
            (getBasisPoly sb 3 kIdx) (getBasisPoly sb 4 kIdx)) = o5 at hopt
        rcases o2 with _ | r2 <;> rcases o3 with _ | r3 <;> rcases o4 with _ | r4 <;>
          rcases o5 with _ | r5 <;> simp only [Option.some.injEq, reduceCtorEq] at hopt
        exact ⟨r2, r3, r4, r5, e2, e3, e4, e5, hopt.symm⟩
  · rw [if_pos (by simp [hwf])] at h
    exact absurd h (by decide)

theorem rankGroup_step_le (hS : RankCert.FullSlicesHold)
    {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11)
    (s : H → Reentry.Paired.ChainHistory.Kind)
    {A W L : Finset H}
    (hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
    {outR : ℕ} {sw sh_bool : Bool}
    (hmode : RankCert.RoleModeMatch A W L outR sw sh_bool)
    (hkm : Reentry.Paired.ChainHistory.population s .center + (A.card + W.card + L.card) ≤ 8)
    (hm4 : A.card + W.card + L.card ≤ 4)
    {vShift : ℕ} (hb0 : b = 0 → A.card + W.card + L.card = 0 ∧ vShift = 0)
    (hrole : if shapeOf u b < 4 ∨ A.card + W.card + L.card = 0 then outR = 0 else outR < 3)
    (d : Fin 4) {r : ℕ} (hr : r ≤ 48)
    (V_exit : ℕ → ℕ → ℕ → ℚ)
    (hV_nn : ∀ ea eb r', r' ≤ 48 → 0 ≤ V_exit ea eb r')
    (hV_anti : ∀ ea eb r', r' < 48 → V_exit ea eb (r' + 1) ≤ V_exit ea eb r') :
    let P := Reentry.ChainBins.Group.roster s A W L
    let k' := Reentry.Paired.ChainHistory.population s .center
    let m := A.card + W.card + L.card
    (∑ p : Reentry.ChainBins.Group.Pick u b s P,
      (∏ j : ↥P, Reentry.ChainBins.Group.localCost sw sh_bool d (s j.val)
        (Reentry.ChainBins.Group.emit p j)) *
      ((∑ z : ↥P → Fin (Paths.radix b),
        rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z
          (V_exit (Uniform2754.ChainActive.counts p .two)
            (Uniform2754.ChainActive.counts p .one))) /
        (Paths.radix b : ℚ) ^ P.card)) ≤
    (((sharedEBank.get (groupIdx (shapeOf u b) outR k' m)).map fun e =>
      laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
        (edgeVec e)).sum) / (2 : ℚ) ^ 60 := by
  intro P k' m
  let sh := shapeOf u b
  let N := Paths.radix b
  obtain ⟨hsh_cases, hsh0_iff, hN, _, _, _⟩ := RankCert.shapeOf_cases hu hb
  have hn : Uniform2754.ChainActive.centers s P = k' :=
    Uniform2754.ChainActive.allCenters s P (fun _ e =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ e)))
  have hm_card : P.card = k' + m := by
    rw [Reentry.ChainBins.Group.rosterCard hA hW hL]
    dsimp only [k', m]
    omega
  obtain ⟨kLo, kHi, hklo, hkhi, hgrp_ok⟩ := RankCert.certified_group_ok hS hsh_cases hm4
    (fun hs0 => (hb0 (hsh0_iff.mp hs0)).1) hkm hrole
  rw [hN] at hgrp_ok
  let den := 2048 * N * ((16 * N) ^ k') * ((32768 * N) ^ m)
  let es := sharedEBank.get (groupIdx sh outR k' m)
  -- Partition LHS over exit pairs `(ea, eb) ∈ exitPairs` (`ea + eb ≤ k' + m`)
  let exitPairs : Finset (ℕ × ℕ) :=
    ((Finset.range (k' + m + 1)) ×ˢ (Finset.range (k' + m + 1))).filter
      fun ab => ab.1 + ab.2 ≤ k' + m
  let pickVal (ea eb : ℕ) : ℚ :=
    ∑ p : Reentry.ChainBins.Group.Pick u b s P,
      if Uniform2754.ChainActive.counts p .two = ea ∧
         Uniform2754.ChainActive.counts p .one = eb then
        (∏ j : ↥P, Reentry.ChainBins.Group.localCost sw sh_bool d (s j.val)
          (Reentry.ChainBins.Group.emit p j)) *
        ((∑ z : ↥P → Fin N,
          rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z (V_exit ea eb)) /
          (N : ℚ) ^ P.card)
      else 0
  have hlhs_part :
      (∑ p : Reentry.ChainBins.Group.Pick u b s P,
        (∏ j : ↥P, Reentry.ChainBins.Group.localCost sw sh_bool d (s j.val)
          (Reentry.ChainBins.Group.emit p j)) *
        ((∑ z : ↥P → Fin N,
          rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z
            (V_exit (Uniform2754.ChainActive.counts p .two)
              (Uniform2754.ChainActive.counts p .one))) /
          (N : ℚ) ^ P.card)) =
      ∑ ab ∈ exitPairs, pickVal ab.1 ab.2 := by
    dsimp only [pickVal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hbal := (Uniform2754.ChainActive.conservation p).1
    have hmem_p : (Uniform2754.ChainActive.counts p .two,
        Uniform2754.ChainActive.counts p .one) ∈ exitPairs := by
      dsimp only [exitPairs]
      rw [mem_filter_iff, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (Uniform2754.ChainActive.counts p .two,
        Uniform2754.ChainActive.counts p .one)]
    · simp
    · intro ab _ hne
      refine if_neg ?_
      rintro ⟨e1, e2⟩
      exact hne (Prod.ext e1.symm e2.symm)
    · intro hna; exact (hna hmem_p).elim
  -- Rewrite `pickVal ea eb` in terms of `trueFlat` and `trueBin`
  have hpickVal_eq : ∀ ea eb, ea + eb ≤ k' + m →
      let i := k' + m - ea - eb
      let sp := sigmaSplitSpec sh i
      let Y17 : ℕ → ℚ
        | 0 => V_exit ea eb 0
        | β + 1 =>
            (sp.1.map fun sw =>
              ((sw.2 : ℚ) / (sp.2 : ℚ)) *
                V_exit ea eb (cl r ((β : ℤ) - (m : ℤ) + sw.1 + (vShift : ℤ)))).sum
      pickVal ea eb =
        ((RankCert.trueFlat u b s P sw sh_bool d ea eb : ℚ) * Y17 0 +
          ∑ β ∈ Finset.range 16,
            (RankCert.trueBin u b s P sw sh_bool d ea eb β : ℚ) * Y17 (β + 1)) /
        (den : ℚ) := by
    intro ea eb heab
    let i := k' + m - ea - eb
    let sp := sigmaSplitSpec sh i
    let Y17 : ℕ → ℚ
      | 0 => V_exit ea eb 0
      | β + 1 =>
          (sp.1.map fun sw =>
            ((sw.2 : ℚ) / (sp.2 : ℚ)) *
              V_exit ea eb (cl r ((β : ℤ) - (m : ℤ) + sw.1 + (vShift : ℤ)))).sum
    have hN_ne : (N : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Paths.limits b).1).ne'
    have hden_eq : (den : ℚ) =
        ((16 : ℚ) ^ k' * (32768 : ℚ) ^ m) * ((N : ℚ) ^ P.card * ((N : ℚ) * 2048)) := by
      dsimp only [den]
      rw [hm_card]
      push_cast
      rw [mul_pow (16 : ℚ) (N : ℚ) k', mul_pow (32768 : ℚ) (N : ℚ) m, pow_add (N : ℚ) k' m]
      try ring
    dsimp only [pickVal]
    unfold RankCert.trueFlat RankCert.trueBin
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range 16), ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hab : Uniform2754.ChainActive.counts p .two = ea ∧
        Uniform2754.ChainActive.counts p .one = eb
    · rw [if_pos hab, Uniform2754.ChainActive.productCost p sw sh_bool d hn hm_card]
      change ((Uniform2754.ChainActive.mass p sw sh_bool d : ℚ) / ((16 : ℚ) ^ k' * 32768 ^ m)) *
          ((∑ z : ↥P → Fin N,
            rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z (V_exit ea eb)) /
            (N : ℚ) ^ P.card) = _
      by_cases hret : Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p)
      · -- Retained pick
        simp only [hab, hret, and_self, not_true_eq_false, and_false, ite_false, ite_true,
          zero_mul, zero_add]
        have hlive_card :
            (Finset.univ.filter fun j : ↥P =>
              ((Uniform2754.ChainActive.runs p j).atSlot 3).live = true).card = i := by
          have hbal := (Uniform2754.ChainActive.conservation p).1
          have hcen_eq : Uniform2754.ChainActive.counts p .center =
              (Finset.univ.filter fun j : ↥P =>
                ((Uniform2754.ChainActive.runs p j).atSlot 3).live = true).card := by
            unfold Uniform2754.ChainActive.counts Reentry.Paired.ChainHistory.population
            refine congrArg Finset.card (filter_congr_iff fun j _ => ?_)
            have hax := Uniform2754.ChainActive.assigned (u := u) (b := b) (c := s j.val)
              (r := Reentry.ChainBins.Group.emit p j) (List.get_mem ..) (p j).property
            unfold Reentry.Paired.ChainHistory.output Uniform2754.ChainActive.runs
            simp only [hax.1]
            split_ifs with hl hl2 <;> simp [hl]
          rw [← hcen_eq]
          rw [hm_card, hab.1, hab.2] at hbal
          dsimp only [i]
          omega
        have hi1 : 1 ≤ i := by
          rw [← hlive_card]
          obtain ⟨j₀, hj₀⟩ := hret.2.2
          exact Finset.card_pos.mpr ⟨j₀, mem_filter_iff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
        have hi8 : i ≤ 8 := by dsimp only [i]; omega
        obtain ⟨_, _, hsp_nz, hsp_z⟩ := RankCert.sigmaSplitSpec_props (sh := sh) hi8
        have hper_z : ∀ z : ↥P → Fin N,
            rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z (V_exit ea eb) =
              (∑ β ∈ Finset.range 16,
                (∑ jb ∈ Finset.range 12,
                  if jb + RankStep.wideCount (Uniform2754.ChainActive.runs p) = β then
                    (Short2755.Primary.RootGame.Alias29.bin N
                      (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℚ)
                  else 0) * Y17 (β + 1)) / ((N : ℚ) * 2048) := by
          intro z
          let F := Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z
          have hw_le : RankStep.wideCount (Uniform2754.ChainActive.runs p) ≤ 4 :=
            (RankCert.wideCount_le_entrants p hn hm_card).trans hm4
          have hswap :
              (∑ β ∈ Finset.range 16,
                (∑ jb ∈ Finset.range 12,
                  if jb + RankStep.wideCount (Uniform2754.ChainActive.runs p) = β then
                    (Short2755.Primary.RootGame.Alias29.bin N F jb : ℚ)
                  else 0) * Y17 (β + 1)) =
              ∑ jb ∈ Finset.range 12,
                (Short2755.Primary.RootGame.Alias29.bin N F jb : ℚ) *
                  Y17 (jb + RankStep.wideCount (Uniform2754.ChainActive.runs p) + 1) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun jb hjb => ?_
            have hjb12 : jb < 12 := Finset.mem_range.mp hjb
            rw [Finset.sum_eq_single (jb + RankStep.wideCount (Uniform2754.ChainActive.runs p))]
            · rw [if_pos rfl]
            · intro β _ hne; rw [if_neg (Ne.symm hne), zero_mul]
            · intro hna
              exact (hna (Finset.mem_range.mpr (by omega))).elim
          rw [hswap, Finset.sum_div]
          unfold rowV2
          rw [if_neg (not_not.mpr hret)]
          by_cases hb_zero : b = 0
          · obtain ⟨hm0, hv0⟩ := hb0 hb_zero
            have hw0 : RankStep.wideCount (Uniform2754.ChainActive.runs p) = 0 :=
              Nat.eq_zero_of_le_zero ((RankCert.wideCount_le_entrants p hn hm_card).trans (by omega))
            have hsh0 : sh = 0 := hsh0_iff.mpr hb_zero
            rw [if_pos hb_zero, hlive_card, hw0]
            refine Finset.sum_congr rfl fun jb _ => ?_
            dsimp only [Y17]
            have hm0' : m = 0 := hm0
            rw [hm0', hv0]
            have hsp0 := hsp_z hsh0 hi1
              (fun sw1 => V_exit ea eb (cl r ((jb : ℤ) + sw1)))
            have harg_eq : ∀ sw1 : ℤ,
                cl r ((jb : ℤ) - ((0 : ℕ) : ℤ) + sw1 + ((0 : ℕ) : ℤ)) =
                  cl r ((jb : ℤ) + sw1) := fun sw1 => by push_cast; ring_nf
            simp_rw [harg_eq]
            rw [hsp0]
            try ring
          · have hsh_nz : sh ≠ 0 := fun hs0 => hb_zero (hsh0_iff.mp hs0)
            rw [if_neg hb_zero]
            refine Finset.sum_congr rfl fun jb _ => ?_
            dsimp only [Y17]
            have hsp1 : sp = ([(0, 1)], 1) := hsp_nz hsh_nz
            rw [hsp1]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.cast_one, div_self (by norm_num : (1 : ℚ) ≠ 0), one_mul]
            have harg :
                (((jb + RankStep.wideCount (Uniform2754.ChainActive.runs p) : ℕ) : ℤ) -
                  (m : ℤ) + (vShift : ℤ)) =
                ((jb : ℤ) + (RankStep.wideCount (Uniform2754.ChainActive.runs p) : ℤ) -
                  (m : ℤ) + (vShift : ℤ)) := by push_cast; ring
            rw [harg]
            dsimp only [F, N]
            ring
        simp_rw [hper_z, ← Finset.sum_div]
        rw [hden_eq]
        exact RankCert.retained_rearrange _ _ _ _ _ _ (by positivity) (mul_ne_zero hN_ne (by norm_num))
          (pow_ne_zero _ hN_ne)
      · -- Unretained (`flat`) pick
        simp only [hab, hret, not_false_eq_true, and_self, and_false, ite_true, ite_false,
          zero_mul, Finset.sum_const_zero, add_zero]
        have hper_z : ∀ z : ↥P → Fin N,
            rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z (V_exit ea eb) =
              ((2048 : ℚ) * (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z : ℚ) *
                Y17 0) / ((N : ℚ) * 2048) := by
          intro z
          unfold rowV2
          rw [if_pos hret]
          dsimp only [Y17]
          field_simp [hN_ne]
          first
            | done
            | rw [mul_div_assoc, div_self hN_ne, mul_one]
        simp_rw [hper_z, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hden_eq]
        field_simp
        try rfl
    · rcases not_and_or.mp hab with h | h <;> simp [h]
  -- Extract `checkEdgesWellFormed es` and the rows from `checkOneGroup`
  obtain ⟨hwf_es, rows0, hrows_chk, hrow0, hrow1, hrow2⟩ := RankCert.checkOneGroup_spec hgrp_ok
  replace hwf_es : checkEdgesWellFormed es = true := hwf_es
  obtain ⟨hnd_es, hall_shifts⟩ := Bool.and_eq_true_iff.mp hwf_es
  have hlaneMix_nn : ∀ e ∈ es,
      0 ≤ laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift (edgeVec e) := by
    intro e _
    unfold laneMix
    refine add_nonneg (mul_nonneg (edgeVec_nonneg e 0) (hV_nn e.a e.b 0 (Nat.zero_le 48)))
      (Finset.sum_nonneg fun ν _ =>
        mul_nonneg (edgeVec_nonneg e (ν + 1)) (hV_nn e.a e.b _ (cl_le r _)))
  let ac := accumCorners sh m kLo kHi
  obtain ⟨ht_deg, hs_deg, ht_ev, hs_ev⟩ := RankCert.rolePoly_matches_trueCounts
    hu hb s hA hW hL hmode hkm hm4 (fun hb_z => (hb0 hb_z).1) hrole d hklo hkhi
  dsimp only at ht_deg hs_deg ht_ev hs_ev
  have htrueBin_zero : ∀ ea eb, ¬ (0 < k' ∧ ea + eb < k' + m) →
      ∀ β < 16, RankCert.trueBin u b s P sw sh_bool d ea eb β = 0 := by
    intro ea eb hnot β _
    unfold RankCert.trueBin
    refine Finset.sum_eq_zero fun p _ => ?_
    refine if_neg ?_
    rintro ⟨ha, hb_cnt, hret⟩
    have hpat := Uniform2754.ChainActive.pattern p hn hm_card
    have hbal := (Uniform2754.ChainActive.conservation p).1
    have hk_pos : 0 < k' := hpat.2.1.mp hret.1
    have hc_pos : 0 < Uniform2754.ChainActive.counts p .center := hpat.2.2.mp hret.2.2
    rw [hm_card, ha, hb_cnt] at hbal
    exact hnot ⟨hk_pos, by omega⟩
  have hrow_exists : ∃ rows : List (ℕ × List ℕ),
      (∀ pr ∈ rows, ValidPref pr.2 ∧
        checkRowAgainstEdges sh k' m den es pr.1 pr.2 = true) ∧
      (∀ ea eb, ea + eb ≤ k' + m →
        0 < RankCert.trueTotal u b s P sw sh_bool d ea eb →
        ∃ pref, (16 * ea + eb, pref) ∈ rows ∧
          ∀ idx ≤ 16,
            RankCert.trueFlat u b s P sw sh_bool d ea eb +
              ∑ β ∈ Finset.range idx, RankCert.trueBin u b s P sw sh_bool d ea eb β ≤
            pref.getD idx 0) := by
    rcases hmode with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨rfl, _, _, _⟩
    · -- `outR = 0`
      have hpp := hrow0 rfl
      obtain ⟨_, hmem_vp, hpos_lu⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ rows0
        le_rfl ht_deg.1 hs_deg.1 hpp
      refine ⟨rows0, fun pr hpr => ⟨(hmem_vp pr hpr).2, hrows_chk pr hpr⟩,
        fun ea eb heab htot_pos => ?_⟩
      have heb16 : eb < 16 := by omega
      have hposZ := lt_of_lt_of_eq (show (0 : ℤ) < (RankCert.trueTotal u b s P sw sh_bool d ea eb : ℤ) by exact_mod_cast htot_pos)
        (ht_ev ea eb heb16).symm
      obtain ⟨pref, hmem, hdec⟩ := hpos_lu (16 * ea + eb) hposZ
      obtain ⟨_, hexact⟩ := RankCert.decodeOneAB_exact_counts heb16
        (RankCert.trueFlat u b s P sw sh_bool d ea eb)
        (RankCert.trueBin u b s P sw sh_bool d ea eb)
        (ht_ev ea eb heb16) (hs_ev ea eb) (htrueBin_zero ea eb) hdec
      exact ⟨pref, hmem, fun idx hidx => (hexact idx hidx).symm.le⟩
    · -- `outR = 1`
      have hpp := hrow1 rfl
      obtain ⟨_, hmem_vp, hpos_lu⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ rows0
        le_rfl ht_deg.1 hs_deg.1 hpp
      refine ⟨rows0, fun pr hpr => ⟨(hmem_vp pr hpr).2, hrows_chk pr hpr⟩,
        fun ea eb heab htot_pos => ?_⟩
      have heb16 : eb < 16 := by omega
      have hposZ := lt_of_lt_of_eq (show (0 : ℤ) < (RankCert.trueTotal u b s P sw sh_bool d ea eb : ℤ) by exact_mod_cast htot_pos)
        (ht_ev ea eb heb16).symm
      obtain ⟨pref, hmem, hdec⟩ := hpos_lu (16 * ea + eb) hposZ
      obtain ⟨_, hexact⟩ := RankCert.decodeOneAB_exact_counts heb16
        (RankCert.trueFlat u b s P sw sh_bool d ea eb)
        (RankCert.trueBin u b s P sw sh_bool d ea eb)
        (ht_ev ea eb heb16) (hs_ev ea eb) (htrueBin_zero ea eb) hdec
      exact ⟨pref, hmem, fun idx hidx => (hexact idx hidx).symm.le⟩
    · -- `outR = 2` (4 fresh peak profiles `2, 3, 4, 5` merged by `mergeMaxPref`)
      obtain ⟨r2, r3, r4, r5, hp2, hp3, hp4, hp5, hrows0⟩ := hrow2 (by decide) (by decide)
      let tR (rr : ℕ) := combineRolePoly rr
        (getBasisPoly ac.1 0 (k' - kLo)) (getBasisPoly ac.1 1 (k' - kLo))
        (getBasisPoly ac.1 2 (k' - kLo)) (getBasisPoly ac.1 3 (k' - kLo))
        (getBasisPoly ac.1 4 (k' - kLo))
      let sR (rr : ℕ) := combineRolePoly rr
        (getBasisPoly ac.2 0 (k' - kLo)) (getBasisPoly ac.2 1 (k' - kLo))
        (getBasisPoly ac.2 2 (k' - kLo)) (getBasisPoly ac.2 3 (k' - kLo))
        (getBasisPoly ac.2 4 (k' - kLo))
      obtain ⟨hdeg_ac, _, _⟩ := RankCert.accumCorners_spec sh m kLo kHi hklo hkhi hkm
      have htR_pw : ∀ rr, (tR rr).Pairwise (·.1 < ·.1) := fun rr =>
        (RankCert.polyDeg_combineRolePoly rr
          (hdeg_ac 0).1 (hdeg_ac 1).1 (hdeg_ac 2).1 (hdeg_ac 3).1 (hdeg_ac 4).1).1
      have hsR_pw : ∀ rr, (sR rr).Pairwise (·.1 < ·.1) := fun rr =>
        (RankCert.polyDeg_combineRolePoly rr
          (hdeg_ac 0).2 (hdeg_ac 1).2 (hdeg_ac 2).2 (hdeg_ac 3).2 (hdeg_ac 4).2).1
      obtain ⟨pw2, vp2, lu2⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ r2
        le_rfl (htR_pw 2) (hsR_pw 2) hp2
      obtain ⟨pw3, vp3, lu3⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ r3
        le_rfl (htR_pw 3) (hsR_pw 3) hp3
      obtain ⟨pw4, vp4, lu4⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ r4
        le_rfl (htR_pw 4) (hsR_pw 4) hp4
      obtain ⟨pw5, vp5, lu5⟩ := RankCert.pairPrefsFuel_spec _ k' m _ _ r5
        le_rfl (htR_pw 5) (hsR_pw 5) hp5
      obtain ⟨pw23, vp23, dom2_23, dom3_23⟩ := RankCert.mergeMaxPref_spec pw2 pw3
        (fun pr h => (vp2 pr h).2) (fun pr h => (vp3 pr h).2)
      obtain ⟨pw45, vp45, dom4_45, dom5_45⟩ := RankCert.mergeMaxPref_spec pw4 pw5
        (fun pr h => (vp4 pr h).2) (fun pr h => (vp5 pr h).2)
      obtain ⟨_, vp_all, dom23_all, dom45_all⟩ := RankCert.mergeMaxPref_spec
        pw23 pw45 vp23 vp45
      subst hrows0
      let rows := mergeMaxPref (mergeMaxPref r2 r3) (mergeMaxPref r4 r5)
      refine ⟨rows, fun pr hpr => ⟨vp_all pr hpr, hrows_chk pr hpr⟩,
        fun ea eb heab htot_pos => ?_⟩
      have heb16 : eb < 16 := by omega
      have hposZ : 0 < RankCert.evalPolyAB (tR (2 + d.val)) (16 * ea + eb) :=
        lt_of_lt_of_eq (show (0 : ℤ) < (RankCert.trueTotal u b s P sw sh_bool d ea eb : ℤ) by exact_mod_cast htot_pos)
          (ht_ev ea eb heb16).symm
      -- Dispatch `d : Fin 4` (`2 + d.val ∈ {2, 3, 4, 5}`)
      have hfind_d : ∃ pref_d,
          decodeOneAB k' m (16 * ea + eb)
            (RankCert.evalPolyAB (tR (2 + d.val)) (16 * ea + eb))
            (RankCert.evalPolyAB (sR (2 + d.val)) (16 * ea + eb)) = some pref_d ∧
          ∃ pref_m, (16 * ea + eb, pref_m) ∈ rows ∧
            ∀ idx ≤ 16, pref_d.getD idx 0 ≤ pref_m.getD idx 0 := by
        fin_cases d
        · obtain ⟨pf, hpf, hdec⟩ := lu2 _ hposZ
          obtain ⟨pf1, hpf1, hle1⟩ := dom2_23 _ pf hpf
          obtain ⟨pf2, hpf2, hle2⟩ := dom23_all _ pf1 hpf1
          exact ⟨pf, hdec, pf2, hpf2, fun idx hi => (hle1 idx hi).trans (hle2 idx hi)⟩
        · obtain ⟨pf, hpf, hdec⟩ := lu3 _ hposZ
          obtain ⟨pf1, hpf1, hle1⟩ := dom3_23 _ pf hpf
          obtain ⟨pf2, hpf2, hle2⟩ := dom23_all _ pf1 hpf1
          exact ⟨pf, hdec, pf2, hpf2, fun idx hi => (hle1 idx hi).trans (hle2 idx hi)⟩
        · obtain ⟨pf, hpf, hdec⟩ := lu4 _ hposZ
          obtain ⟨pf1, hpf1, hle1⟩ := dom4_45 _ pf hpf
          obtain ⟨pf2, hpf2, hle2⟩ := dom45_all _ pf1 hpf1
          exact ⟨pf, hdec, pf2, hpf2, fun idx hi => (hle1 idx hi).trans (hle2 idx hi)⟩
        · obtain ⟨pf, hpf, hdec⟩ := lu5 _ hposZ
          obtain ⟨pf1, hpf1, hle1⟩ := dom5_45 _ pf hpf
          obtain ⟨pf2, hpf2, hle2⟩ := dom45_all _ pf1 hpf1
          exact ⟨pf, hdec, pf2, hpf2, fun idx hi => (hle1 idx hi).trans (hle2 idx hi)⟩
      obtain ⟨pref_d, hdec_d, pref_m, hmem_m, hle_dm⟩ := hfind_d
      obtain ⟨_, hexact⟩ := RankCert.decodeOneAB_exact_counts heb16
        (RankCert.trueFlat u b s P sw sh_bool d ea eb)
        (RankCert.trueBin u b s P sw sh_bool d ea eb)
        (ht_ev ea eb heb16) (hs_ev ea eb) (htrueBin_zero ea eb) hdec_d
      exact ⟨pref_m, hmem_m, fun idx hidx =>
        (hexact idx hidx).symm.le.trans (hle_dm idx hidx)⟩
  obtain ⟨rows, hrows_ok, hrows_lu⟩ := hrow_exists
  -- Conclude by `noDupEdges_subsum` across `(ea, eb) ∈ exitPairs`
  rw [hlhs_part]
  have hsum_div :
      (((es.map fun e =>
        laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
          (edgeVec e)).sum) / (2 : ℚ) ^ 60) =
      (es.map fun e =>
        laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
          (edgeVec e) / (2 : ℚ) ^ 60).sum := by
    have key : ∀ (l : List CompactEdge) (g : CompactEdge → ℚ) (c : ℚ),
        (l.map g).sum / c = (l.map fun e => g e / c).sum := by
      intro l g c
      induction l with
      | nil => simp
      | cons e rest ihr => simp [List.map_cons, List.sum_cons, add_div, ihr]
    exact key es _ _
  rw [hsum_div]
  refine RankCert.noDupEdges_subsum (fun ab => pickVal ab.1 ab.2) es hnd_es
    (fun e => laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
      (edgeVec e) / (2 : ℚ) ^ 60)
    (fun e he => div_nonneg (hlaneMix_nn e he) (by positivity))
    (fun ab hab => ?_)
  have heab : ab.1 + ab.2 ≤ k' + m := (mem_filter_iff.mp hab).2
  rcases Nat.eq_zero_or_pos (RankCert.trueTotal u b s P sw sh_bool d ab.1 ab.2) with htot0 | htot_pos
  · left
    rw [hpickVal_eq ab.1 ab.2 heab]
    unfold RankCert.trueTotal at htot0
    have hflat0 : RankCert.trueFlat u b s P sw sh_bool d ab.1 ab.2 = 0 := by omega
    have hbins0 : ∑ β ∈ Finset.range 16, RankCert.trueBin u b s P sw sh_bool d ab.1 ab.2 β = 0 :=
      by omega
    have hbin_each : ∀ β ∈ Finset.range 16,
        RankCert.trueBin u b s P sw sh_bool d ab.1 ab.2 β = 0 :=
      fun β hβ => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f := RankCert.trueBin u b s P sw sh_bool d ab.1 ab.2)
          (fun _ _ => Nat.zero_le _) hβ).trans hbins0.le)
    rw [hflat0, Nat.cast_zero, zero_mul, zero_add,
      Finset.sum_eq_zero (fun β hβ => by rw [hbin_each β hβ]; simp), zero_div]
  · right
    obtain ⟨pref, hmem_pr, hdom_pr⟩ := hrows_lu ab.1 ab.2 heab htot_pos
    obtain ⟨hvp_pr, hchk_pr⟩ := hrows_ok (16 * ab.1 + ab.2, pref) hmem_pr
    obtain ⟨e, he_mem, hea, heb, hdom_e⟩ := RankCert.checkRowAgainstEdges_dom
      (Paths.limits b).1 hkm hwf_es (by omega) hvp_pr hchk_pr
      (RankCert.trueFlat u b s P sw sh_bool d ab.1 ab.2)
      (RankCert.trueBin u b s P sw sh_bool d ab.1 ab.2)
      hdom_pr hr vShift (V_exit ab.1 ab.2)
      (hV_nn ab.1 ab.2) (hV_anti ab.1 ab.2)
    refine ⟨e, he_mem, hea, heb, ?_⟩
    rw [hpickVal_eq ab.1 ab.2 heab]
    simpa only [hea, heb] using hdom_e

theorem rankStepHoldsNarrow_of_slices (hS : RankCert.FullSlicesHold) :
    RankStepHoldsNarrow sharedEBank := by
  intro H _ _ u b hu hb s A W L hA hW hL outR sw sh_bool hmode hkm hm4 vShift hb0 hrole d r hr
    V_exit hV_nn hV_anti
  exact rankGroup_step_le hS hu hb s hA hW hL hmode hkm hm4 hb0 hrole d hr V_exit hV_nn hV_anti

end Uniform2754.ChainDetailed.Product
