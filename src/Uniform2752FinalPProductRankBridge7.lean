import Uniform2752FinalPProductRankBridge6

/-!
Statement and proofs; built by the lead before landing.

Port of part 7 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 3808-4331):
`masks_inclusion_exclusion` and `rolePoly_matches_trueCounts` (carbon §4e, second half). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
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

theorem masks_inclusion_exclusion {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} {s : H → Reentry.Paired.ChainHistory.Kind} {P : Finset H}
    (p : Reentry.ChainBins.Group.Pick u b s P)
    {k' m : ℕ} (hn : Uniform2754.ChainActive.centers s P = k') (hm : P.card = k' + m)
    (sh : ℕ) (h0 : sh = 0 → m = 0)
    (hk0 : 0 < k')
    (hsurv : Uniform2754.ChainActive.counts p .two +
      Uniform2754.ChainActive.counts p .one < k' + m) :
    let masks : List ℕ := if sh == 0 || m == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
    (masks.map fun mask =>
      maskSign mask *
        (∏ e ∈ maskSet mask,
          if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1)).sum =
    if Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) then 1 else 0 := by
  intro masks
  have hbal := (Uniform2754.ChainActive.conservation p).1
  have hpat := Uniform2754.ChainActive.pattern p hn hm
  have hocc0 : Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 0 :=
    hpat.2.1.mpr hk0
  have hlive3 : ∃ x : ↥P, ((Uniform2754.ChainActive.runs p x).atSlot 3).live = true :=
    hpat.2.2.mpr (by omega)
  have hret_iff : Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) ↔
      (Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 1 ∧
       Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 2 ∧
       Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 3) := by
    unfold Reentry.ChainBins.retained
    refine ⟨fun ⟨_, hall, _⟩ =>
      ⟨hall 1 (by simp), hall 2 (by simp), hall 3 (by simp)⟩,
      fun ⟨o1, o2, o3⟩ => ⟨hocc0, fun i hi => ?_, hlive3⟩⟩
    have hi_le := Finset.mem_Icc.mp hi
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact o1
    · exact o2
    · exact o3
  by_cases hsm0 : (sh == 0 || m == 0) = true
  · have hm0 : m = 0 := by
      rcases Bool.or_eq_true_iff.mp hsm0 with hs0 | hm0'
      · exact h0 (beq_iff_eq.mp hs0)
      · exact beq_iff_eq.mp hm0'
    have hret_true : Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) := by
      obtain ⟨x₀, hx₀⟩ := hlive3
      have hall_cen : ∀ x : ↥P, s x.val = .center := by
        have hnot : (Finset.univ.filter fun x : ↥P => ¬ s x.val = .center).card = 0 := by
          have z := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun x : ↥P => s x.val = .center)
          unfold Uniform2754.ChainActive.centers at hn
          rw [hn, Finset.card_univ, Fintype.card_coe, hm, hm0] at z
          omega
        rw [Finset.card_eq_zero, filter_eq_empty_iff'] at hnot
        exact fun x => Classical.not_not.mp (hnot x (Finset.mem_univ x))
      have hmem : Reentry.ChainBins.Group.emit p x₀ ∈ Reentry.ChainBins.choices u b .center := by
        rw [← hall_cen x₀]; exact List.get_mem ..
      unfold Reentry.ChainBins.choices at hmem
      rw [if_pos rfl] at hmem
      obtain ⟨rn, hrn, heq⟩ := List.mem_map.mp hmem
      have hrun_eq : Uniform2754.ChainActive.runs p x₀ = rn := by
        unfold Uniform2754.ChainActive.runs; rw [← heq]; rfl
      rw [hrun_eq] at hx₀
      rw [rootRuns_list_eq] at hrn
      have hrn4 : rn = .initial 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrn
        rcases hrn with rfl | rfl | rfl | rfl | rfl <;>
          simp [Reentry.Run.atSlot, Reentry.Event.live] at hx₀
        try rfl
      rw [hret_iff]
      refine ⟨⟨x₀, by rw [hrun_eq, hrn4]; rfl⟩,
              ⟨x₀, by rw [hrun_eq, hrn4]; rfl⟩,
              ⟨x₀, by rw [hrun_eq, hrn4]; rfl⟩⟩
    change ((if (sh == 0 || m == 0) = true then [0] else [0, 2, 4, 6, 8, 10, 12, 14]).map _).sum = _
    rw [if_pos hsm0, if_pos hret_true]
    have hm0_set : maskSet 0 = ∅ := by decide
    simp [hm0_set, maskSign]
  · change ((if (sh == 0 || m == 0) = true then [0] else [0, 2, 4, 6, 8, 10, 12, 14]).map _).sum = _
    rw [if_neg hsm0]
    have ms0 : maskSet 0 = ∅ := by decide
    have ms2 : maskSet 2 = {1} := by decide
    have ms4 : maskSet 4 = {2} := by decide
    have ms6 : maskSet 6 = {1, 2} := by decide
    have ms8 : maskSet 8 = {3} := by decide
    have ms10 : maskSet 10 = {1, 3} := by decide
    have ms12 : maskSet 12 = {2, 3} := by decide
    have ms14 : maskSet 14 = {1, 2, 3} := by decide
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ms0, ms2, ms4, ms6, ms8, ms10, ms12, ms14, maskSign,
      Finset.prod_empty, Finset.prod_singleton]
    rw [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 3),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3),
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    let v (e : ℕ) : ℤ :=
      if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then 0 else 1
    change 1 * 1 + (-1 * v 1 + (-1 * v 2 + (1 * (v 1 * v 2) +
      (-1 * v 3 + (1 * (v 1 * v 3) + (1 * (v 2 * v 3) + -1 * (v 1 * (v 2 * v 3)))))))) =
      if Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) then 1 else 0
    have hfac :
        1 * 1 + (-1 * v 1 + (-1 * v 2 + (1 * (v 1 * v 2) +
          (-1 * v 3 + (1 * (v 1 * v 3) + (1 * (v 2 * v 3) + -1 * (v 1 * (v 2 * v 3)))))))) =
        (1 - v 1) * (1 - v 2) * (1 - v 3) := by ring
    rw [hfac, if_congr hret_iff rfl rfl]
    dsimp only [v]
    by_cases o1 : Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 1 <;>
      by_cases o2 : Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 2 <;>
      by_cases o3 : Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) 3 <;>
      simp [o1, o2, o3]

theorem rolePoly_matches_trueCounts {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} (hu : u = 16 ∨ u = 32) (hb : b < 11)
    (s : H → Reentry.Paired.ChainHistory.Kind)
    {A W L : Finset H}
    (hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
    {outR : ℕ} {sw sh_bool : Bool} (hmode : RoleModeMatch A W L outR sw sh_bool)
    (hkm : Reentry.Paired.ChainHistory.population s .center + (A.card + W.card + L.card) ≤ 8)
    (hm4 : A.card + W.card + L.card ≤ 4)
    (hb0 : b = 0 → A.card + W.card + L.card = 0)
    (hrole : if shapeOf u b < 4 ∨ A.card + W.card + L.card = 0 then outR = 0 else outR < 3)
    (d : Fin 4) {kLo kHi : ℕ}
    (hklo : kLo ≤ Reentry.Paired.ChainHistory.population s .center)
    (hkhi : Reentry.Paired.ChainHistory.population s .center ≤ kHi) :
    let sh := shapeOf u b
    let k' := Reentry.Paired.ChainHistory.population s .center
    let m := A.card + W.card + L.card
    let kIdx := k' - kLo
    let (totBases, shfBases) := accumCorners sh m kLo kHi
    let rRaw := if outR = 0 then 0 else if outR = 1 then 1 else 2 + d.val
    let tPoly := combineRolePoly rRaw
      (getBasisPoly totBases 0 kIdx) (getBasisPoly totBases 1 kIdx)
      (getBasisPoly totBases 2 kIdx) (getBasisPoly totBases 3 kIdx)
      (getBasisPoly totBases 4 kIdx)
    let sPoly := combineRolePoly rRaw
      (getBasisPoly shfBases 0 kIdx) (getBasisPoly shfBases 1 kIdx)
      (getBasisPoly shfBases 2 kIdx) (getBasisPoly shfBases 3 kIdx)
      (getBasisPoly shfBases 4 kIdx)
    let P := Reentry.ChainBins.Group.roster s A W L
    PolyDeg (k' + m) tPoly ∧ PolyDeg (k' + m) sPoly ∧
      (∀ ea eb, eb < 16 →
        evalPolyAB tPoly (16 * ea + eb) = (trueTotal u b s P sw sh_bool d ea eb : ℤ)) ∧
      (∀ ea eb, 0 < k' → ea + eb < k' + m →
        evalPolyAB sPoly (16 * ea + eb) =
          ((∑ β ∈ Finset.range 16, trueBin u b s P sw sh_bool d ea eb β * uBaseNat ^ β : ℕ) : ℤ)) := by
  let sh := shapeOf u b
  let k' := Reentry.Paired.ChainHistory.population s .center
  let m := A.card + W.card + L.card
  let kIdx := k' - kLo
  let ac := accumCorners sh m kLo kHi
  let totBases := ac.1
  let shfBases := ac.2
  let rRaw := if outR = 0 then 0 else if outR = 1 then 1 else 2 + d.val
  let P := Reentry.ChainBins.Group.roster s A W L
  obtain ⟨_, hsh0_iff, hN, hcap, hword, hst⟩ := shapeOf_cases hu hb
  have hn : Uniform2754.ChainActive.centers s P = k' :=
    Uniform2754.ChainActive.allCenters s P (fun _ e =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ e)))
  have hm_card : P.card = k' + m := by
    rw [Reentry.ChainBins.Group.rosterCard hA hW hL]
    dsimp only [k', m]
    omega
  obtain ⟨hdeg_all, hev_tot, hev_shf⟩ := accumCorners_spec sh m kLo kHi hklo hkhi hkm
  have ht_deg : PolyDeg (k' + m)
      (combineRolePoly rRaw
        (getBasisPoly totBases 0 kIdx) (getBasisPoly totBases 1 kIdx)
        (getBasisPoly totBases 2 kIdx) (getBasisPoly totBases 3 kIdx)
        (getBasisPoly totBases 4 kIdx)) :=
    polyDeg_combineRolePoly rRaw
      (hdeg_all 0).1 (hdeg_all 1).1 (hdeg_all 2).1 (hdeg_all 3).1 (hdeg_all 4).1
  have hs_deg : PolyDeg (k' + m)
      (combineRolePoly rRaw
        (getBasisPoly shfBases 0 kIdx) (getBasisPoly shfBases 1 kIdx)
        (getBasisPoly shfBases 2 kIdx) (getBasisPoly shfBases 3 kIdx)
        (getBasisPoly shfBases 4 kIdx)) :=
    polyDeg_combineRolePoly rRaw
      (hdeg_all 0).2 (hdeg_all 1).2 (hdeg_all 2).2 (hdeg_all 3).2 (hdeg_all 4).2
  -- Helper moving `combineRolePoly` inside nested 4D corner sums
  have hcomb_sum4 : ∀ (L0 : ℕ) (wt : ℕ → ℕ → ℕ → ℕ → ℤ)
      (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ),
      (if rRaw = 0 then
        ∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
          ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0, wt x0 x1 x2 x3 * F 0 x0 x1 x2 x3
       else
        let (w0, w1, w2, w3) := roleRates rRaw
        (w0 : ℤ) * (∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
            ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0, wt x0 x1 x2 x3 * F 1 x0 x1 x2 x3) +
        (w1 : ℤ) * (∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
            ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0, wt x0 x1 x2 x3 * F 2 x0 x1 x2 x3) +
        (w2 : ℤ) * (∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
            ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0, wt x0 x1 x2 x3 * F 3 x0 x1 x2 x3) +
        (w3 : ℤ) * (∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
            ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0, wt x0 x1 x2 x3 * F 4 x0 x1 x2 x3)) =
      ∑ x0 ∈ Finset.range L0, ∑ x1 ∈ Finset.range L0,
        ∑ x2 ∈ Finset.range L0, ∑ x3 ∈ Finset.range L0,
          wt x0 x1 x2 x3 *
            (if rRaw = 0 then F 0 x0 x1 x2 x3
             else
               let (w0, w1, w2, w3) := roleRates rRaw
               (w0 : ℤ) * F 1 x0 x1 x2 x3 + (w1 : ℤ) * F 2 x0 x1 x2 x3 +
                 (w2 : ℤ) * F 3 x0 x1 x2 x3 + (w3 : ℤ) * F 4 x0 x1 x2 x3) := by
    intro L0 wt F
    by_cases hr0 : rRaw = 0
    · rw [if_pos hr0]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [if_pos hr0]
    · rw [if_neg hr0]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [if_neg hr0]; ring
  refine ⟨ht_deg, hs_deg, fun ea eb heb16 => ?_, fun ea eb hk0 hab_lt => ?_⟩
  · -- Total polynomial `tPoly`
    rw [evalPolyAB_combineRolePoly, hev_tot 0, hev_tot 1, hev_tot 2, hev_tot 3, hev_tot 4]
    try dsimp only
    let Ft : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ := fun bI x0 x1 x2 x3 =>
      evalPolyAB (powTri k' (slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) 0 1).1.1 (slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) 0 1).1.2.1 (slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) 0 1).1.2.2
        ((buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m (slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) 0 1).2.1 (slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) 0 1).2.2).getD bI []))
        (16 * ea + eb)
    simp only [show ∀ x0 x1 x2 x3 : ℕ, (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)).cs = (d4Cell sh x0 x1 x2 x3).1
      from fun _ _ _ _ => rfl]
    rw [hcomb_sum4 (shapeCap sh + 2) (fun x0 x1 x2 x3 => (d4Cell sh x0 x1 x2 x3).1) Ft]
    have hgrid_eq :
        (∑ x0 ∈ Finset.range (shapeCap sh + 2), ∑ x1 ∈ Finset.range (shapeCap sh + 2),
          ∑ x2 ∈ Finset.range (shapeCap sh + 2), ∑ x3 ∈ Finset.range (shapeCap sh + 2),
            (d4Cell sh x0 x1 x2 x3).1 *
              (if rRaw = 0 then Ft 0 x0 x1 x2 x3
               else
                 let (w0, w1, w2, w3) := roleRates rRaw
                 (w0 : ℤ) * Ft 1 x0 x1 x2 x3 + (w1 : ℤ) * Ft 2 x0 x1 x2 x3 +
                   (w2 : ℤ) * Ft 3 x0 x1 x2 x3 + (w3 : ℤ) * Ft 4 x0 x1 x2 x3)) =
        ∑ jb ∈ Finset.range 12,
          ∑ t ∈ _root_.Alias29.Transform.box (Uniform2754.ChainMask.top (Paths.cap b)),
            Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
              (fun f => Short2755.Primary.RootGame.Alias29.bin (Paths.radix b) f jb) t *
            (∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
              if Reentry.Paired.ChainHistory.population y .two = ea ∧
                 Reentry.Paired.ChainHistory.population y .one = eb then
                ∏ x : ↥P,
                  ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                    (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                      (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run) t : ℤ) *
                    entryChargeZ (maskSet 0) 1 (s x.val)
                      (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                      (y x) (Uniform2754.ChainActive.move opt)
              else 0) := by
      simp_rw [Uniform2754.Small.Packed.Dense.grid (Paths.cap b)]
      rw [hcap]
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x0 hx0 => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x1 hx1 => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x3 hx3 => ?_
      have c0 : x0 ≤ Paths.cap b + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hx0)
      have c1 : x1 ≤ Paths.cap b + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hx1)
      have c2 : x2 ≤ Paths.cap b + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hx2)
      have c3 : x3 ≤ Paths.cap b + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hx3)
      rw [← Finset.sum_mul, ← (d4Cell_eq_weights hu hb x0 x1 x2 x3).1]
      congr 1
      have hcr := combineRolePoly_corner_eq_picks hu hb s hA hW hL hmode hkm hrole d
        c0 c1 c2 c3 (d4Cell sh x0 x1 x2 x3) (Or.inl rfl) 1 (ea := ea) heb16
      dsimp only at hcr
      rw [evalPolyAB_combineRolePoly] at hcr
      dsimp only [Ft, sh, rRaw, k', m]
      simpa only [hN, hcap, hword, hst] using hcr
    rw [hgrid_eq]
    simp_rw [box_sum_eq_picks_Z]
    have hm0_set : maskSet 0 = ∅ := by decide
    simp only [hm0_set, Finset.prod_empty, one_mul, one_pow, mul_one]
    rw [trueTotal_eq_all_picks sw sh_bool d hn hm_card hm4 ea eb, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hab : Uniform2754.ChainActive.counts p .two = ea ∧
        Uniform2754.ChainActive.counts p .one = eb
    · simp only [if_pos hab, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp [hab]
  · -- Shifted polynomial `sPoly`
    have heb16 : eb < 16 := by omega
    obtain ⟨n1, n2⟩ := nibble_of_pair (a := ea) heb16
    have hab_nib : ((16 * ea + eb) >>> 4) + ((16 * ea + eb) &&& 15) < k' + m := by
      rw [n1, n2]; exact hab_lt
    rw [evalPolyAB_combineRolePoly,
      hev_shf 0 _ hk0 hab_nib, hev_shf 1 _ hk0 hab_nib,
      hev_shf 2 _ hk0 hab_nib, hev_shf 3 _ hk0 hab_nib, hev_shf 4 _ hk0 hab_nib]
    try dsimp only
    let masks : List ℕ := if sh == 0 || m == 0 then [0] else [0, 2, 4, 6, 8, 10, 12, 14]
    have hmasks_mem : ∀ mask ∈ masks,
        mask = 0 ∨ mask = 2 ∨ mask = 4 ∨ mask = 6 ∨
        mask = 8 ∨ mask = 10 ∨ mask = 12 ∨ mask = 14 := by
      intro mask hmm
      dsimp only [masks] at hmm
      split_ifs at hmm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmm
      · exact Or.inl hmm
      · exact hmm
    let Fs : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ := fun bI x0 x1 x2 x3 =>
      (masks.map fun mask =>
        let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh)
          (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)) mask uBase
        let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD bI []
        maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum
    simp only [show ∀ x0 x1 x2 x3 : ℕ, (mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)).cf = (d4Cell sh x0 x1 x2 x3).2
      from fun _ _ _ _ => rfl]
    rw [hcomb_sum4 (shapeCap sh + 2) (fun x0 x1 x2 x3 => (d4Cell sh x0 x1 x2 x3).2) Fs]
    have hcomb_masks : ∀ (x0 x1 x2 x3 : ℕ),
        x0 ≤ Paths.cap b + 1 → x1 ≤ Paths.cap b + 1 →
        x2 ≤ Paths.cap b + 1 → x3 ≤ Paths.cap b + 1 →
        let pt := mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
          (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)
        (if rRaw = 0 then
          (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
            let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD 0 []
            maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum
         else
          let (w0, w1, w2, w3) := roleRates rRaw
          (w0 : ℤ) * (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
            let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD 1 []
            maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum +
          (w1 : ℤ) * (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
            let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD 2 []
            maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum +
          (w2 : ℤ) * (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
            let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD 3 []
            maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum +
          (w3 : ℤ) * (masks.map fun mask =>
            let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
            let p0 := (buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU).getD 4 []
            maskSign mask * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 p0) (16 * ea + eb)).sum) =
        (masks.map fun mask =>
          maskSign mask *
            ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
              if Reentry.Paired.ChainHistory.population y .two = ea ∧
                 Reentry.Paired.ChainHistory.population y .one = eb then
                ∏ x : ↥P,
                  ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                    (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                      (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
                      (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
                    entryChargeZ (maskSet mask) uBase (s x.val)
                      (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                      (y x) (Uniform2754.ChainActive.move opt)
              else 0).sum := by
      intro x0 x1 x2 x3 c0 c1 c2 c3
      have hper_mask : ∀ mask ∈ masks,
          let pt := mkCornerAt (buildCum4 (shapeCap sh) (peelWords (shapeWord sh) (shapeRadix sh)))
            (shapeCap sh + 1) x0 x1 x2 x3 (d4Cell sh x0 x1 x2 x3)
          let (cU, fU, slU) := slotPolysCorner (shapeRadix sh) (shapeStart sh) pt mask uBase
          let bsU := buildBases (decide (4 ≤ sh) && decide (1 ≤ m)) m fU slU
          (if rRaw = 0 then
            evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 (bsU.getD 0 [])) (16 * ea + eb)
           else
            let (w0, w1, w2, w3) := roleRates rRaw
            (w0 : ℤ) * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 (bsU.getD 1 [])) (16 * ea + eb) +
            (w1 : ℤ) * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 (bsU.getD 2 [])) (16 * ea + eb) +
            (w2 : ℤ) * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 (bsU.getD 3 [])) (16 * ea + eb) +
            (w3 : ℤ) * evalPolyAB (powTri k' cU.1 cU.2.1 cU.2.2 (bsU.getD 4 [])) (16 * ea + eb)) =
          ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
            if Reentry.Paired.ChainHistory.population y .two = ea ∧
               Reentry.Paired.ChainHistory.population y .one = eb then
              ∏ x : ↥P,
                ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                  (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                    (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
                    (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
                  entryChargeZ (maskSet mask) uBase (s x.val)
                    (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                    (y x) (Uniform2754.ChainActive.move opt)
            else 0 := by
        intro mask hmm
        have hcr := combineRolePoly_corner_eq_picks hu hb s hA hW hL hmode hkm hrole d
          c0 c1 c2 c3 (d4Cell sh x0 x1 x2 x3) (hmasks_mem mask hmm) uBase (ea := ea) heb16
        dsimp only at hcr
        rw [evalPolyAB_combineRolePoly] at hcr
        dsimp only [sh, rRaw, k', m]
        simpa only [hN, hcap, hword, hst] using hcr
      intro pt
      by_cases hr0 : rRaw = 0
      · rw [if_pos hr0]
        exact congrArg List.sum (List.map_congr_left fun mask hmm => by
          have hm_eq := hper_mask mask hmm
          dsimp only at hm_eq ⊢
          rw [if_pos hr0] at hm_eq
          rw [← hm_eq])
      · rw [if_neg hr0]
        have hlin_list : ∀ (w0 w1 w2 w3 : ℕ) (f1 f2 f3 f4 : ℕ → ℤ) (ms : List ℕ),
            (w0 : ℤ) * (ms.map f1).sum + (w1 : ℤ) * (ms.map f2).sum +
              (w2 : ℤ) * (ms.map f3).sum + (w3 : ℤ) * (ms.map f4).sum =
            (ms.map fun mask =>
              (w0 : ℤ) * f1 mask + (w1 : ℤ) * f2 mask +
                (w2 : ℤ) * f3 mask + (w3 : ℤ) * f4 mask).sum := by
          intro w0 w1 w2 w3 f1 f2 f3 f4 ms
          induction ms with
          | nil => simp
          | cons mk mks ih =>
              simp only [List.map_cons, List.sum_cons] at ih ⊢
              linarith
        dsimp only
        rw [hlin_list]
        exact congrArg List.sum (List.map_congr_left fun mask hmm => by
          have hm_eq := hper_mask mask hmm
          dsimp only at hm_eq ⊢
          rw [if_neg hr0] at hm_eq
          rw [← hm_eq]
          try ring)
    -- Swap the 4D corner sum with `masks` and `jb ∈ range 12`
    have h4D_to_box :
        (∑ x0 ∈ Finset.range (shapeCap sh + 2), ∑ x1 ∈ Finset.range (shapeCap sh + 2),
          ∑ x2 ∈ Finset.range (shapeCap sh + 2), ∑ x3 ∈ Finset.range (shapeCap sh + 2),
            (d4Cell sh x0 x1 x2 x3).2 *
              (masks.map fun mask =>
                maskSign mask *
                  ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
                    if Reentry.Paired.ChainHistory.population y .two = ea ∧
                       Reentry.Paired.ChainHistory.population y .one = eb then
                      ∏ x : ↥P,
                        ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                          (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                            (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
                            (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
                          entryChargeZ (maskSet mask) uBase (s x.val)
                            (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                            (y x) (Uniform2754.ChainActive.move opt)
                    else 0).sum) =
        ∑ jb ∈ Finset.range 12,
          (uBase ^ jb) *
            (masks.map fun mask =>
              maskSign mask *
                ∑ p : Reentry.ChainBins.Group.Pick u b s P,
                  if Uniform2754.ChainActive.counts p .two = ea ∧
                     Uniform2754.ChainActive.counts p .one = eb then
                    (∏ e ∈ maskSet mask,
                      if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1) *
                      (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
                      (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
                      (∑ z : ↥P → Fin (Paths.radix b),
                        (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                          (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
                  else 0).sum := by
      have hlist_box : ∀ (jb : ℕ) (ms : List ℕ),
          (∑ t ∈ _root_.Alias29.Transform.box (Uniform2754.ChainMask.top (Paths.cap b)),
            Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b)
              (fun f => Short2755.Primary.RootGame.Alias29.bin (Paths.radix b) f jb) t *
            (ms.map fun mask =>
              maskSign mask *
                ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
                  if Reentry.Paired.ChainHistory.population y .two = ea ∧
                     Reentry.Paired.ChainHistory.population y .one = eb then
                    ∏ x : ↥P,
                      ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                        (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                          (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run) t : ℤ) *
                        entryChargeZ (maskSet mask) uBase (s x.val)
                          (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                          (y x) (Uniform2754.ChainActive.move opt)
                  else 0).sum) =
          (ms.map fun mask =>
            maskSign mask *
              ∑ p : Reentry.ChainBins.Group.Pick u b s P,
                if Uniform2754.ChainActive.counts p .two = ea ∧
                   Uniform2754.ChainActive.counts p .one = eb then
                  (∏ e ∈ maskSet mask,
                    if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1) *
                    (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
                    (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
                    (∑ z : ↥P → Fin (Paths.radix b),
                      (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                        (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
                else 0).sum := by
        intro jb ms
        induction ms with
        | nil => simp
        | cons mk mks ih =>
            simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
            congr 1
            rw [← box_sum_eq_picks_Z u b s P sw sh_bool d (maskSet mk) uBase ea eb jb,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [← hlist_box, Uniform2754.Small.Packed.Dense.grid (Paths.cap b)]
      rw [hcap]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      rw [Finset.sum_comm (s := Finset.range 12)]
      refine Finset.sum_congr rfl fun x3 _ => ?_
      rw [(d4Cell_eq_weights hu hb x0 x1 x2 x3).2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun jb _ => by ring
    have hlhs_rw :
        (∑ x0 ∈ Finset.range (shapeCap sh + 2), ∑ x1 ∈ Finset.range (shapeCap sh + 2),
          ∑ x2 ∈ Finset.range (shapeCap sh + 2), ∑ x3 ∈ Finset.range (shapeCap sh + 2),
            (d4Cell sh x0 x1 x2 x3).2 *
              (if rRaw = 0 then Fs 0 x0 x1 x2 x3
               else
                 let (w0, w1, w2, w3) := roleRates rRaw
                 (w0 : ℤ) * Fs 1 x0 x1 x2 x3 + (w1 : ℤ) * Fs 2 x0 x1 x2 x3 +
                   (w2 : ℤ) * Fs 3 x0 x1 x2 x3 + (w3 : ℤ) * Fs 4 x0 x1 x2 x3)) =
        ∑ x0 ∈ Finset.range (shapeCap sh + 2), ∑ x1 ∈ Finset.range (shapeCap sh + 2),
          ∑ x2 ∈ Finset.range (shapeCap sh + 2), ∑ x3 ∈ Finset.range (shapeCap sh + 2),
            (d4Cell sh x0 x1 x2 x3).2 *
              (masks.map fun mask =>
                maskSign mask *
                  ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
                    if Reentry.Paired.ChainHistory.population y .two = ea ∧
                       Reentry.Paired.ChainHistory.population y .one = eb then
                      ∏ x : ↥P,
                        ∑ opt : Uniform2754.ChainActive.Options u b (s x.val),
                          (Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b)
                            (Uniform2754.ChainActive.channel (Uniform2754.ChainActive.move opt).run)
                            (Paths.tuple4 x0 x1 x2 x3) : ℤ) *
                          entryChargeZ (maskSet mask) uBase (s x.val)
                            (fun j => Uniform2754.ChainActive.extra sw sh_bool d (s x.val) j)
                            (y x) (Uniform2754.ChainActive.move opt)
                    else 0).sum := by
      refine Finset.sum_congr rfl fun x0 hx0 => Finset.sum_congr rfl fun x1 hx1 =>
        Finset.sum_congr rfl fun x2 hx2 => Finset.sum_congr rfl fun x3 hx3 => ?_
      rw [hcomb_masks x0 x1 x2 x3
        (hcap ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hx0))
        (hcap ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hx1))
        (hcap ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hx2))
        (hcap ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hx3))]
    rw [hlhs_rw, h4D_to_box]
    -- Collapse `masks` inside each `jb` via `masks_inclusion_exclusion`
    have hmask_pick : ∀ jb : ℕ,
        (masks.map fun mask =>
          maskSign mask *
            ∑ p : Reentry.ChainBins.Group.Pick u b s P,
              if Uniform2754.ChainActive.counts p .two = ea ∧
                 Uniform2754.ChainActive.counts p .one = eb then
                (∏ e ∈ maskSet mask,
                  if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1) *
                  (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
                  (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
                  (∑ z : ↥P → Fin (Paths.radix b),
                    (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                      (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
              else 0).sum =
        ∑ p : Reentry.ChainBins.Group.Pick u b s P,
          if Uniform2754.ChainActive.counts p .two = ea ∧
             Uniform2754.ChainActive.counts p .one = eb ∧
             Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) then
            (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
              (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
              (∑ z : ↥P → Fin (Paths.radix b),
                (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                  (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
          else 0 := by
      intro jb
      have hcomm_list : ∀ (ms : List ℕ)
          (g : ℕ → Reentry.ChainBins.Group.Pick u b s P → ℤ),
          (ms.map fun mask => ∑ p, g mask p).sum = ∑ p, (ms.map fun mask => g mask p).sum := by
        intro ms g
        induction ms with
        | nil => simp
        | cons mk mks ih => simp [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      simp_rw [Finset.mul_sum]
      rw [hcomm_list]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hab : Uniform2754.ChainActive.counts p .two = ea ∧
          Uniform2754.ChainActive.counts p .one = eb
      · simp only [if_pos hab]
        have hfactor :
            (masks.map fun mask =>
              maskSign mask *
                ((∏ e ∈ maskSet mask,
                  if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1) *
                  (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
                  (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
                  (∑ z : ↥P → Fin (Paths.radix b),
                    (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                      (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ)))).sum =
            ((masks.map fun mask =>
              maskSign mask *
                (∏ e ∈ maskSet mask,
                  if Reentry.ChainBins.occupied (Uniform2754.ChainActive.runs p) e then (0 : ℤ) else 1)).sum) *
              ((Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
                (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
                (∑ z : ↥P → Fin (Paths.radix b),
                  (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                    (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))) := by
          let C_p : ℤ :=
            (Uniform2754.ChainActive.mass p sw sh_bool d : ℤ) *
              (uBase ^ wideCount (Uniform2754.ChainActive.runs p)) *
              (∑ z : ↥P → Fin (Paths.radix b),
                (Short2755.Primary.RootGame.Alias29.bin (Paths.radix b)
                  (Reentry.Frame.outcome b (Uniform2754.ChainActive.runs p) z) jb : ℤ))
          induction masks with
          | nil => simp
          | cons mk mks ih =>
              simp only [List.map_cons, List.sum_cons] at ih ⊢
              linarith
        simp only [← Finset.mul_sum]
        rw [hfactor]
        have hie := masks_inclusion_exclusion p hn hm_card sh (fun hs0 => hb0 (hsh0_iff.mp hs0))
          hk0 (by rw [hab.1, hab.2]; exact hab_lt)
        change ((masks.map _).sum) * _ = _
        rw [hie]
        by_cases hret : Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p) <;>
          simp [hab, hret]
      · have h3 : ¬ (Uniform2754.ChainActive.counts p .two = ea ∧
            Uniform2754.ChainActive.counts p .one = eb ∧
            Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p)) :=
          fun h => hab ⟨h.1, h.2.1⟩
        simp only [if_neg hab, if_neg h3, mul_zero, List.map_const', List.sum_replicate, smul_zero]
    simp_rw [hmask_pick, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold trueBin uBase
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range 16)]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hcond : Uniform2754.ChainActive.counts p .two = ea ∧
        Uniform2754.ChainActive.counts p .one = eb ∧
        Reentry.ChainBins.retained (Uniform2754.ChainActive.runs p)
    · simp only [if_pos hcond]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.range 12), Finset.sum_comm (s := Finset.range 16)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm (s := Finset.range 16)]
      refine Finset.sum_congr rfl fun jb hjb => ?_
      have hjb_lt : jb < 12 := Finset.mem_range.mp hjb
      have hw_le : wideCount (Uniform2754.ChainActive.runs p) ≤ 4 :=
        (wideCount_le_entrants p hn hm_card).trans hm4
      have hβ : jb + wideCount (Uniform2754.ChainActive.runs p) ∈ Finset.range 16 :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (jb + wideCount (Uniform2754.ChainActive.runs p))]
      · rw [if_pos rfl, pow_add]
        ring
      · intro β _ hne
        rw [if_neg (Ne.symm hne)]
        ring
      · intro hna
        exact (hna hβ).elim
    · simp only [if_neg hcond, mul_zero, zero_mul, Finset.sum_const_zero]

end Uniform2754.ChainDetailed.Product.RankCert
