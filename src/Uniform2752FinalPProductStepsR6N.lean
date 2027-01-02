import Uniform2752FinalPProductStepsR5
import Uniform2752FinalPProductRankStepNarrow
/-!
Statement and proofs; built by the lead before landing.

Narrow copy of `Uniform2752FinalPProductStepsR6`: every declaration of it that takes the named input is restated and
reproved here verbatim, with the input `[Fact (RankStepHolds sharedEBank)]` replaced by
`[Fact (RankStepHoldsNarrow sharedEBank)]` (`Uniform2752FinalPProductRankStepNarrow`; role 1: `A = ∅`,
`|W| = 1`, `L = ∅`). Namespace `Uniform2754.ChainDetailed.Product.StepsR.Narrow`.
The only change in a proof: the rank step is applied to `hmode : RoleModeMatchN …` directly (its body
is that of `RankCert.RoleModeMatch`), where the original applied it to `roleModeMatch_of_narrow hmode`.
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
namespace Narrow

variable [Fact (RankStepHoldsNarrow sharedEBank)]

/-- Retained-sector step bound at block `j < 11`: applies the `(j + 1)` induction hypothesis
    on every exact key in `(A, W, L)`, pushes sums inside `prefixApply`, and bounds the continuation
    at every lane `r_j ≤ 48` by `chordList` × `mixList` × `sharedEBank` `laneMix`. -/
theorem retained_sector_step_le {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    (z : Reentry.Core k) (K : Finset (Fin q))
    {j : ℕ} (hj : j < 11) (Rp : Fin j → Fin q → Reentry.Run)
    (hvp : ValidPrefix (Event.width k) K Rp)
    (hne_j : ∀ h : Fin q, (recSet k z K (extRun Rp) j h).Nonempty)
    (t_prof : Fin q → Fin 4)
    (ht_prof : ∀ h slot,
      Reentry.Paired.ChainHistory.rateAt (Event.width k) j slot (recStatus K (extRun Rp) j h) ≤
        Reentry.Paired.ChainHistory.envelope (Event.width k) j (t_prof h) slot
          (Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)))
    {A W L : Finset (Fin q)}
    (hA : A ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .free)
    (hW : W ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .older)
    (hL : L ⊆ Reentry.ChainBins.Group.pool
      (fun h => Reentry.Paired.ChainHistory.kind j (recStatus K (extRun Rp) j h)) .fresh)
    (hkm : (statusToMix j (recStatus K (extRun Rp) j)).k + (A.card + W.card + L.card) ≤ 8)
    (hm4 : A.card + W.card + L.card ≤ 4)
    {r : ℕ} (hr : r ≤ 48)
    (hIH : ∀ rn_j : Fin q → Reentry.Run,
      ValidPrefix (Event.width k) K (snocRun Rp rn_j) →
      (∑ a ∈ Fintype.piFinset (recSet k z K (extRun (snocRun Rp rn_j)) (j + 1)),
        (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
      prefixFactor k K (snocRun Rp rn_j) *
        prefixApply (Event.width k) K (snocRun Rp rn_j)
          (scaledCst k q (exactOffersOf q (Event.width k) rad quota sharedEBank) (j + 1)
            (statusToMix (j + 1) (recStatus K (extRun (snocRun Rp rn_j)) (j + 1)))) r) :
    let u := Event.width k
    let Oe := exactOffersOf q u rad quota sharedEBank
    let R₀ := extRun Rp
    let S_j := recSet k z K R₀ j
    let g_j := recStatus K R₀ j
    let s_kind := fun h : Fin q => Reentry.Paired.ChainHistory.kind j (g_j h)
    let st := statusToMix j g_j
    let n := q - st.k - st.x - st.y - st.h
    let t := A.card + W.card
    let l := L.card
    let m := t + l
    let rem := st.h - l
    let outR : ℕ :=
      if Reentry.ChainBins.Group.spikeW A.card W.card L.card then 1
      else if l = 1 then 2 else 0
    let maxW := min q 9 - st.k - st.x - st.y - m
    let chord : List (ℕ × ℕ × ℕ) :=
      if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
        [(0, maxW - rem, maxW), (maxW, rem, maxW)]
      else [(rem, 1, 1)]
    let mix : List (ℕ × ℕ × ℕ) :=
      if j = 3 then quota (min q (q - n + st.w + t)) else [(0, 1, 1)]
    let p_j1 := 40 + 12 * (11 - (j + 1))
    (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
      ∑ a ∈ Fintype.piFinset (fun h =>
        (S_j h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x)
            (Contacts.fromRoute (Reentry.coreWord k z)) (4 * j)
            (Reentry.ChainBins.Group.route idx h).run),
      (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
    prefixFactor k K Rp *
      prefixApply u K Rp
        (fun r_j =>
          Reentry.ChainBins.Group.scalar u j A.card W.card L.card * rho ^ m *
            ((chord.map fun ch =>
              ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
                ((mix.map fun mx =>
                  ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                    ((((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
                      laneMix (CstPhysV2 k q Oe) (j + 1)
                        (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
                        (edgeVec e)).sum) /
                      ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))).sum)).sum)) r := by
  intro u
  intro Oe
  let v := Reentry.coreWord k z
  let w := Contacts.fromRoute v
  intro R₀
  intro S_j
  intro g_j
  intro s_kind
  intro st
  intro n
  intro t
  intro l
  intro m
  intro rem
  let P := Reentry.ChainBins.Group.roster s_kind A W L
  let sw := Reentry.ChainBins.Group.spikeW A.card W.card L.card
  let sh_b := Reentry.ChainBins.Group.spikeH L.card
  intro outR
  intro maxW
  intro chord
  intro mix
  intro p_j1
  have hu_16_32 := width_16_or_32 hk
  have hu1 := width_gt_one hk
  have hOe_nn := exactOffersOf_nonneg q u rad quota sharedEBank
  have hCst_nn := cstPhysV2_nonneg_all k q Oe hOe_nn
  have hCst_anti := cstPhysV2_anti_all k q Oe hOe_nn
  have hold_j : ∀ h : Fin q, Reentry.Paired.History (Reentry.routeOf k) Prod.fst w
      (S_j h) j (Reentry.rootMass u K h * recSlotPrice k K R₀ h j) (g_j h) :=
    fun h => recSet_history k z K R₀ h j hj.le (hne_j h)
  have hog_j : ∀ h : Fin q, Reentry.Paired.ChainHistory.ordinary (g_j h) :=
    fun h => recStatus_ordinary K R₀ j h
  have hroute_plain : ∀ (idx : Reentry.ChainBins.Group.Keys u j s_kind) (h : Fin q),
      Reentry.ChainBins.Group.route idx h =
        Reentry.Paired.Choice.plain (Reentry.ChainBins.Group.route idx h).run := by
    intro idx h
    have key : ∀ X ∈ Reentry.ChainBins.choices u j (s_kind h),
        X = Reentry.Paired.Choice.plain X.run := by
      intro X hX
      unfold Reentry.ChainBins.choices at hX
      obtain ⟨rn, _, rfl⟩ := List.mem_map.mp hX
      rfl
    exact key _ (List.get_mem _ _)
  -- Step 1: Restrict `sector` sum to `exactKeys u j s_kind P`
  have hsec_to_exact :
      (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
        ∑ a ∈ Fintype.piFinset (fun h =>
          (S_j h).filter fun x =>
            Reentry.Models (Reentry.routeOf k x) w (4 * j)
              (Reentry.ChainBins.Group.route idx h).run),
        (suffixScoreAtV2 k a v 0 r : ℚ)) =
      ∑ idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P,
        ∑ a ∈ Fintype.piFinset (fun h =>
          (S_j h).filter fun x =>
            Reentry.Models (Reentry.routeOf k x) w (4 * j)
              (Reentry.ChainBins.Group.route idx h).run),
        (suffixScoreAtV2 k a v 0 r : ℚ) := by
    symm
    refine Finset.sum_subset (Reentry.ChainBins.Group.rosterSub hA hW hL) fun idx hsec hnot => ?_
    have hemp : Fintype.piFinset (fun h =>
        (S_j h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x) w (4 * j)
            (Reentry.ChainBins.Group.route idx h).run) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      refine hnot (mem_filter_iff.mpr ⟨Finset.mem_univ idx, fun h => ?_⟩)
      obtain ⟨haS, haM⟩ := mem_filter_iff.mp (Fintype.mem_piFinset.mp ha h)
      have hmatch : Reentry.Paired.Choice.Matches (Reentry.routeOf k (a h)) w (4 * j)
          (Reentry.ChainBins.Group.route idx h) := by
        rw [hroute_plain idx h]; exact ⟨haM, trivial⟩
      have hrest := Reentry.Paired.ChainHistory.restricted (hold_j h) (hog_j h) haS hmatch
      obtain ⟨hactA, hactW, hactL⟩ := (mem_filter_iff.mp hsec).2
      have hsubA : ∀ y ∈ A, s_kind y = .free := fun y hy => (mem_filter_iff.mp (hA hy)).2
      have hsubW : ∀ y ∈ W, s_kind y = .older := fun y hy => (mem_filter_iff.mp (hW hy)).2
      have hsubL : ∀ y ∈ L, s_kind y = .fresh := fun y hy => (mem_filter_iff.mp (hL hy)).2
      dsimp only [P]
      unfold Reentry.ChainBins.Group.roster
      simp only [Finset.mem_union, Reentry.ChainBins.Group.pool, mem_filter_iff,
        Finset.mem_univ, true_and]
      cases hs : s_kind h
      · exact ⟨fun _ => Or.inl (Or.inl (Or.inl rfl)), fun _ => hrest.2 hs⟩
      · exact ⟨fun hnd => (hnd (hrest.1 (Or.inr hs))).elim, fun hor => by
          rcases hor with ((hc | ha') | hw') | hl'
          · cases hc
          · have := hsubA h ha'; rw [hs] at this; cases this
          · have := hsubW h hw'; rw [hs] at this; cases this
          · have := hsubL h hl'; rw [hs] at this; cases this⟩
      · exact ⟨fun hnd => (hnd (hrest.1 (Or.inl hs))).elim, fun hor => by
          rcases hor with ((hc | ha') | hw') | hl'
          · cases hc
          · have := hsubA h ha'; rw [hs] at this; cases this
          · have := hsubW h hw'; rw [hs] at this; cases this
          · have := hsubL h hl'; rw [hs] at this; cases this⟩
      · have hiffL : (Reentry.ChainBins.Group.route idx h).shape ≠ .dark ↔ h ∈ L := by
          rw [← hactL]; simp [Reentry.ChainBins.Group.active, Reentry.ChainBins.Group.pool, hs]
        exact ⟨fun hnd => Or.inr (hiffL.mp hnd), fun hor => by
          rcases hor with ((hc | ha') | hw') | hl'
          · cases hc
          · have := hsubA h ha'; rw [hs] at this; cases this
          · have := hsubW h hw'; rw [hs] at this; cases this
          · exact hiffL.mpr hl'⟩
      · have hiffW : (Reentry.ChainBins.Group.route idx h).shape ≠ .dark ↔ h ∈ W := by
          rw [← hactW]; simp [Reentry.ChainBins.Group.active, Reentry.ChainBins.Group.pool, hs]
        exact ⟨fun hnd => Or.inl (Or.inr (hiffW.mp hnd)), fun hor => by
          rcases hor with ((hc | ha') | hw') | hl'
          · cases hc
          · have := hsubA h ha'; rw [hs] at this; cases this
          · exact hiffW.mpr hw'
          · have := hsubL h hl'; rw [hs] at this; cases this⟩
      · have hiffA : (Reentry.ChainBins.Group.route idx h).shape ≠ .dark ↔ h ∈ A := by
          rw [← hactA]; simp [Reentry.ChainBins.Group.active, Reentry.ChainBins.Group.pool, hs]
        exact ⟨fun hnd => Or.inl (Or.inl (Or.inr (hiffA.mp hnd))), fun hor => by
          rcases hor with ((hc | ha') | hw') | hl'
          · cases hc
          · exact hiffA.mpr ha'
          · have := hsubW h hw'; rw [hs] at this; cases this
          · have := hsubL h hl'; rw [hs] at this; cases this⟩
    rw [hemp, Finset.sum_empty]
  rw [hsec_to_exact]
  -- Disjointness of `A, W, L`
  have hdisj_pool : ∀ {B C : Finset (Fin q)} {k1 k2 : Reentry.Paired.ChainHistory.Kind},
      B ⊆ Reentry.ChainBins.Group.pool s_kind k1 →
      C ⊆ Reentry.ChainBins.Group.pool s_kind k2 → k1 ≠ k2 → Disjoint B C :=
    fun hb1 hc1 hne => Finset.disjoint_left.mpr fun _ gx gy =>
      hne (((mem_filter_iff.mp (hb1 gx)).2).symm.trans (mem_filter_iff.mp (hc1 gy)).2)
  -- Step 2: Apply `hIH` to each `idx ∈ exactKeys u j s_kind P`
  have hexact_Props : ∀ idx (hidx : idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P),
      let rn_idx := fun h => (Reentry.ChainBins.Group.route idx h).run
      let pk := Reentry.ChainBins.Group.shrink idx hidx
      ValidPrefix u K (snocRun Rp rn_idx) ∧
      (Finset.univ.filter fun h : Fin q => s_kind h ≠ .center ∧ rn_idx h ≠ .dark).card = m ∧
      (Finset.univ.filter fun h : Fin q =>
        (s_kind h = .free ∨ s_kind h = .older) ∧ rn_idx h ≠ .dark).card = t ∧
      statusToMix (j + 1) (recStatus K (extRun (snocRun Rp rn_idx)) (j + 1)) =
        ⟨st.k + m - Uniform2754.ChainActive.counts pk .two -
            Uniform2754.ChainActive.counts pk .one,
         st.y + Uniform2754.ChainActive.counts pk .one,
         Uniform2754.ChainActive.counts pk .two,
         st.x, rem⟩ := by
    intro idx hidx
    let rn_idx := fun h => (Reentry.ChainBins.Group.route idx h).run
    let pk := Reentry.ChainBins.Group.shrink idx hidx
    have hyes : ∀ h : Fin q, rn_idx h ≠ .dark ↔ h ∈ P := by
      intro h
      have h1 := (mem_filter_iff.mp hidx).2 h
      have hsh : (Reentry.ChainBins.Group.route idx h).shape = rn_idx h := by
        rw [hroute_plain idx h]; rfl
      rwa [hsh] at h1
    have hsubA : ∀ y ∈ A, s_kind y = .free := fun y hy => (mem_filter_iff.mp (hA hy)).2
    have hsubW : ∀ y ∈ W, s_kind y = .older := fun y hy => (mem_filter_iff.mp (hW hy)).2
    have hsubL : ∀ y ∈ L, s_kind y = .fresh := fun y hy => (mem_filter_iff.mp (hL hy)).2
    have hm_set : (Finset.univ.filter fun h : Fin q => s_kind h ≠ .center ∧ rn_idx h ≠ .dark) =
        A ∪ W ∪ L := by
      ext h
      simp only [mem_filter_iff, Finset.mem_univ, true_and, hyes, P,
        Reentry.ChainBins.Group.roster, Finset.mem_union, Reentry.ChainBins.Group.pool]
      constructor
      · rintro ⟨hnc, ((hc | ha') | hw') | hl'⟩
        · exact (hnc hc).elim
        · exact Or.inl (Or.inl ha')
        · exact Or.inl (Or.inr hw')
        · exact Or.inr hl'
      · rintro ((ha' | hw') | hl')
        · exact ⟨by rw [hsubA h ha']; decide, Or.inl (Or.inl (Or.inr ha'))⟩
        · exact ⟨by rw [hsubW h hw']; decide, Or.inl (Or.inr hw')⟩
        · exact ⟨by rw [hsubL h hl']; decide, Or.inr hl'⟩
    have hm_eq : (Finset.univ.filter fun h : Fin q => s_kind h ≠ .center ∧ rn_idx h ≠ .dark).card =
        m := by
      rw [hm_set,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hdisj_pool hA hL (by decide), hdisj_pool hW hL (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj_pool hA hW (by decide))]
    have ht_set : (Finset.univ.filter fun h : Fin q =>
        (s_kind h = .free ∨ s_kind h = .older) ∧ rn_idx h ≠ .dark) = A ∪ W := by
      ext h
      simp only [mem_filter_iff, Finset.mem_univ, true_and, hyes, P,
        Reentry.ChainBins.Group.roster, Finset.mem_union, Reentry.ChainBins.Group.pool]
      constructor
      · rintro ⟨hfo, ((hc | ha') | hw') | hl'⟩
        · rcases hfo with hf | hf <;> rw [hc] at hf <;> cases hf
        · exact Or.inl ha'
        · exact Or.inr hw'
        · have hfr := hsubL h hl'
          rcases hfo with hf | hf <;> rw [hfr] at hf <;> cases hf
      · rintro (ha' | hw')
        · exact ⟨Or.inl (hsubA h ha'), Or.inl (Or.inl (Or.inr ha'))⟩
        · exact ⟨Or.inr (hsubW h hw'), Or.inl (Or.inr hw')⟩
    have ht_eq : (Finset.univ.filter fun h : Fin q =>
        (s_kind h = .free ∨ s_kind h = .older) ∧ rn_idx h ≠ .dark).card = t := by
      rw [ht_set, Finset.card_union_of_disjoint (hdisj_pool hA hW (by decide))]
    have hch_all : ∀ h : Fin q, Reentry.Paired.Choice.plain (rn_idx h) ∈
        Reentry.ChainBins.choices u j (s_kind h) := by
      intro h
      rw [← hroute_plain idx h]
      exact List.get_mem _ _
    have hheq : ∀ b' : Fin 11, b'.val < j → extRun (snocRun Rp rn_idx) b' = R₀ b' := by
      intro b' hb'; funext h; exact extRun_snoc_lt Rp rn_idx hb' h
    have hvp_next : ValidPrefix u K (snocRun Rp rn_idx) := by
      refine ⟨hj, hvp.2.1, fun b => ?_⟩
      by_cases hbj : b.val < j
      · have hprev := hvp.2.2 ⟨b.val, hbj⟩
        have hgb : recStatus K (extRun (snocRun Rp rn_idx)) b.val = recStatus K R₀ b.val :=
          recStatus_congr_prefix K _ _ (hbj.le.trans hj.le)
            (fun b' hb' => hheq b' (lt_trans hb' hbj))
        have hrb : snocRun Rp rn_idx b = Rp ⟨b.val, hbj⟩ := by
          funext h; unfold snocRun; exact dif_pos hbj
        try dsimp only at hprev ⊢
        rwa [hgb, hrb]
      · have hbeq : b.val = j := by have := b.isLt; omega
        have hgb : recStatus K (extRun (snocRun Rp rn_idx)) j = g_j :=
          recStatus_congr_prefix K _ _ hj.le hheq
        have hrb : snocRun Rp rn_idx b = rn_idx := by
          funext h; unfold snocRun; rw [dif_neg (by omega)]
        try dsimp only
        rw [hbeq, hgb, hrb]
        refine ⟨hch_all, ?_⟩
        dsimp only [s_kind, st] at hm_eq hkm
        rwa [hm_eq]
    have hnext_st : statusToMix (j + 1) (recStatus K (extRun (snocRun Rp rn_idx)) (j + 1)) =
        ⟨st.k + m - Uniform2754.ChainActive.counts pk .two -
            Uniform2754.ChainActive.counts pk .one,
         st.y + Uniform2754.ChainActive.counts pk .one,
         Uniform2754.ChainActive.counts pk .two,
         st.x, rem⟩ := by
      have hkind_eq : (fun h =>
          Reentry.Paired.ChainHistory.kind (j + 1)
            (recStatus K (extRun (snocRun Rp rn_idx)) (j + 1) h)) =
          Reentry.ChainBins.Group.dest s_kind P (Reentry.ChainBins.Group.emit pk) := by
        funext h
        have hv_h : (extRun (snocRun Rp rn_idx) ⟨j, hj⟩ h).valid := by
          rw [extRun_snoc_eq Rp rn_idx hj h]
          exact run_valid_of_mem_choices (hch_all h)
        rw [recStatus_succ K _ hj h hv_h,
          recStatus_congr_prefix K _ _ hj.le hheq,
          extRun_snoc_eq Rp rn_idx hj h]
        have ho_eq : g_j h = (recOrdStatus K R₀ j h).toStatus := rfl
        rw [show recStatus K R₀ j h = (recOrdStatus K R₀ j h).toStatus from rfl,
          kind_after_ordStatus (recOrdStatus K R₀ j h)
          (run_valid_of_mem_choices (hch_all h))
          (fun hcen => center_not_dark_of_mem_choices (by rw [← ho_eq] at hcen; rw [← hcen]; exact hch_all h))]
        rw [← ho_eq]
        change Reentry.Paired.ChainHistory.stepKind (s_kind h) (.plain (rn_idx h)) = _
        rw [← hroute_plain idx h]
        unfold Reentry.ChainBins.Group.dest
        by_cases hhP : h ∈ P
        · have hnd : (Reentry.ChainBins.Group.route idx h).shape ≠ .dark :=
            ((mem_filter_iff.mp hidx).2 h).mpr hhP
          rw [Reentry.Paired.ChainHistory.stepKind, if_neg hnd, dif_pos hhP]; rfl
        · have hd : (Reentry.ChainBins.Group.route idx h).shape = .dark :=
            Classical.not_not.mp (mt ((mem_filter_iff.mp hidx).2 h).mp hhP)
          rw [Reentry.Paired.ChainHistory.stepKind, if_pos hd, dif_neg hhP]
      unfold statusToMix
      rw [hkind_eq]
      exact state_dest_eq_nextState hA hW hL pk
    exact ⟨hvp_next, hm_eq, ht_eq, hnext_st⟩
  -- Bound each `idx ∈ exactKeys` via `hIH`
  let s_exit (ea eb : ℕ) : Mix.State := ⟨st.k + m - ea - eb, st.y + eb, ea, st.x, rem⟩
  have hper_exact : ∀ idx (hidx : idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P),
      (∑ a ∈ Fintype.piFinset (fun h =>
        (S_j h).filter fun x =>
          Reentry.Models (Reentry.routeOf k x) w (4 * j)
            (Reentry.ChainBins.Group.route idx h).run),
        (suffixScoreAtV2 k a v 0 r : ℚ)) ≤
      prefixFactor k K Rp *
        prefixApply u K Rp
          (fun r_j =>
            (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
              (Reentry.ChainBins.Group.route idx h)) * rho ^ m *
            stepRowAvg u j st m t (fun h => (Reentry.ChainBins.Group.route idx h).run)
              (scaledCst k q Oe (j + 1)
                (s_exit (Uniform2754.ChainActive.counts
                    (Reentry.ChainBins.Group.shrink idx hidx) .two)
                  (Uniform2754.ChainActive.counts
                    (Reentry.ChainBins.Group.shrink idx hidx) .one))) r_j) r := by
    intro idx hidx
    let rn_idx := fun h => (Reentry.ChainBins.Group.route idx h).run
    let pk := Reentry.ChainBins.Group.shrink idx hidx
    obtain ⟨hvp_next, hm_eq, ht_eq, hnext_st⟩ := hexact_Props idx hidx
    have hrec_eq : (fun h =>
        (S_j h).filter fun x => Reentry.Models (Reentry.routeOf k x) w (4 * j) (rn_idx h)) =
        recSet k z K (extRun (snocRun Rp rn_idx)) (j + 1) := by
      funext h
      unfold recSet
      rw [dif_pos hj,
        recSet_congr_prefix k z K (extRun (snocRun Rp rn_idx)) R₀ j hj.le
          (fun b' hb' => by funext h'; exact extRun_snoc_lt Rp rn_idx hb' h') h,
        extRun_snoc_eq Rp rn_idx hj h]
    rw [hrec_eq]
    refine (hIH rn_idx hvp_next).trans (le_of_eq ?_)
    rw [prefixFactor_snoc k hj K Rp rn_idx, prefixApply_snoc u K Rp rn_idx, hnext_st]
    dsimp only [g_j, s_kind, st] at hm_eq ht_eq ⊢
    rw [hm_eq, ht_eq]
    have hpl : (∏ h : Fin q,
        Reentry.Paired.ChainHistory.price (g_j h) u j (.plain (rn_idx h))) =
        ∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
          (Reentry.ChainBins.Group.route idx h) :=
      Finset.prod_congr rfl fun h _ => by rw [← hroute_plain idx h]
    rw [hpl, congrFun (prefixApply_mul u K Rp
      ((∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
        (Reentry.ChainBins.Group.route idx h)) * rho ^ m) _) r]
    try ring
  rw [← Finset.sum_attach (Reentry.ChainBins.Group.exactKeys u j s_kind P)]
  refine (Finset.sum_le_sum fun x _ => hper_exact x.1 x.2).trans ?_
  -- Pull `prefixFactor k K Rp` and `prefixApply u K Rp` outside the `exactKeys` sum
  rw [← Finset.mul_sum, prefixApply_sum _ u K Rp _ r]
  refine mul_le_mul_of_nonneg_left ?_ (prefixFactor_nonneg k K Rp)
  -- Pointwise bound inside `prefixApply u K Rp (...) r` for every lane `r_j ≤ 48`
  refine prefixApply_mono u hu_16_32 hq2 hq28 K Rp hvp _ _ (fun r_j hr_j => ?_) hr
  -- Early exit when `j = 0 ∧ 1 ≤ m`: `Group.scalar u 0 A.card W.card L.card = 0` AND `exactKeys = ∅`
  by_cases hjm0 : j = 0 ∧ 1 ≤ m
  · obtain ⟨hj0, hm1⟩ := hjm0
    obtain ⟨h0_pools, _, _⟩ := ordStatus_early_pools (recOrdStatus K R₀ j)
    obtain ⟨_, _, hfr0, hol0⟩ := h0_pools hj0
    have hW_emp : W = ∅ := Finset.subset_empty.mp (by rwa [← hol0] : W ⊆ ∅)
    have hL_emp : L = ∅ := Finset.subset_empty.mp (by rwa [← hfr0] : L ⊆ ∅)
    have hA_ne : A.Nonempty := by
      have hAc : 1 ≤ A.card := by
        dsimp only [m, t, l] at hm1
        rw [hW_emp, hL_emp] at hm1
        simpa using hm1
      exact Finset.card_pos.mp hAc
    obtain ⟨h_a, hh_a⟩ := id hA_ne
    have hemp_ex : (Reentry.ChainBins.Group.exactKeys u j s_kind P).attach = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro idxM _
      let idx := idxM.1
      have hidx := idxM.2
      have hnd : (Reentry.ChainBins.Group.route idx h_a).shape ≠ .dark :=
        ((mem_filter_iff.mp hidx).2 h_a).mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh_a)))
      have hfr_a : s_kind h_a ≠ .center := by
        have := (mem_filter_iff.mp (hA hh_a)).2
        exact fun hc => by have h2 := this.symm.trans hc; cases h2
      have hch_a : Reentry.Paired.Choice.plain (Reentry.ChainBins.Group.route idx h_a).run ∈
          Reentry.ChainBins.choices u j (s_kind h_a) := by
        rw [← hroute_plain idx h_a]; exact List.get_mem _ _
      have hd_a := blockZero_noncentral_dark hj0 hfr_a hch_a
      apply hnd
      rw [hroute_plain idx h_a, hd_a]; rfl
    rw [hemp_ex, Finset.sum_empty]
    have hrFee0 : Reentry.ChainBins.Group.rFee u j = 0 := by
      subst hj0
      simpa [alphaOf] using (rFee_eq_alphaOf (Reentry.widthOK k) (by norm_num : 0 < 11)).2.1
    have hsc0 : Reentry.ChainBins.Group.scalar u j A.card W.card L.card = 0 := by
      unfold Reentry.ChainBins.Group.scalar
      rw [hrFee0, zero_pow (Finset.card_pos.mpr hA_ne).ne', zero_mul, zero_mul]
    rw [hsc0, zero_mul, zero_mul]
  · -- Main case: `j = 0 → m = 0`
    have hjb0_m0 : j = 0 → m = 0 := fun hj0 => by
      by_contra hne0
      exact hjm0 ⟨hj0, Nat.pos_of_ne_zero hne0⟩
    -- Helper: `stepRowAvg` is `≥ 0`
    have hstep_nn : ∀ (idx : {x // x ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P}),
        0 ≤ stepRowAvg u j st m t (fun h => (Reentry.ChainBins.Group.route idx.1 h).run)
          (scaledCst k q Oe (j + 1)
            (s_exit (Uniform2754.ChainActive.counts
                (Reentry.ChainBins.Group.shrink idx.1 idx.2) .two)
              (Uniform2754.ChainActive.counts
                (Reentry.ChainBins.Group.shrink idx.1 idx.2) .one))) r_j := by
      intro idx
      obtain ⟨hvp_next, _, _, _⟩ := hexact_Props idx.1 idx.2
      have hb0_cap := (validPrefix_k_le_eight hvp_next).2 ⟨j, Nat.lt_succ_self j⟩
      have h0_eq : stepRowAvg u j st m t (fun h => (Reentry.ChainBins.Group.route idx.1 h).run)
          (fun _ => (0 : ℚ)) r_j = 0 := by
        simpa using stepRowAvg_mul u j st m t
          (fun h => (Reentry.ChainBins.Group.route idx.1 h).run) 0 (fun _ => 0) r_j
      rw [← h0_eq]
      refine stepRowAvg_mono u hq2 hq28 hu_16_32 j st m t _ (fun _ => 0) _
        (fun h0 => by
          have hr_eq : snocRun Rp (fun h => (Reentry.ChainBins.Group.route idx.1 h).run)
              ⟨j, Nat.lt_succ_self j⟩ =
              (fun h => (Reentry.ChainBins.Group.route idx.1 h).run) := by
            funext h; unfold snocRun; exact dif_neg (Nat.lt_irrefl j)
          simpa only [hr_eq] using hb0_cap h0)
        (fun r' _ => div_nonneg (hCst_nn (j + 1) _ r') (by positivity)) r_j
    -- Define `W_choice` on all `r_c : Fin q → Reentry.Paired.Choice` via `quietAverageV2`-compatible `stepRowAvg`
    -- Replace `price` by `tariff`, embed `exactKeys` into `sector`, apply `scaleBill_gen` & `oneProfile_gen`,
    -- then restrict back to `exactKeys` via `forcedZero` and convert to `Pick` via `shrinkSum`!
    let V_w (w_next ea eb r' : ℕ) : ℚ :=
      scaledCst k q Oe (j + 1) ⟨st.k + m - ea - eb, st.y + eb, ea, st.x, w_next⟩ r'
    have hVw_nn : ∀ w_next ea eb r', r' ≤ 48 → 0 ≤ V_w w_next ea eb r' :=
      fun _ _ _ r' _ => div_nonneg (hCst_nn (j + 1) _ r') (by positivity)
    have hVw_anti : ∀ w_next ea eb r', r' < 48 → V_w w_next ea eb (r' + 1) ≤ V_w w_next ea eb r' :=
      fun _ _ _ r' hr' =>
        div_le_div_of_nonneg_right (hCst_anti (j + 1) _ r' hr') (by positivity)
    -- Rewrite `attach` sum using a key-indexed weight `W_key : Keys u j s_kind → ℚ`
    let W_key (idx : Reentry.ChainBins.Group.Keys u j s_kind) : ℚ :=
      if hidx : idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P then
        let pk := Reentry.ChainBins.Group.shrink idx hidx
        stepRowAvg u j st m t (fun h => (Reentry.ChainBins.Group.route idx h).run)
          (V_w rem (Uniform2754.ChainActive.counts pk .two)
            (Uniform2754.ChainActive.counts pk .one)) r_j
      else 0
    have hW_key_nn : ∀ idx, 0 ≤ W_key idx := by
      intro idx
      dsimp only [W_key]
      split_ifs with hidx
      · exact hstep_nn ⟨idx, hidx⟩
      · exact le_rfl
    have hattach_eq :
        (∑ idx ∈ (Reentry.ChainBins.Group.exactKeys u j s_kind P).attach,
          (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
            (Reentry.ChainBins.Group.route idx.1 h)) * rho ^ m *
          stepRowAvg u j st m t (fun h => (Reentry.ChainBins.Group.route idx.1 h).run)
            (scaledCst k q Oe (j + 1)
              (s_exit (Uniform2754.ChainActive.counts
                  (Reentry.ChainBins.Group.shrink idx.1 idx.2) .two)
                (Uniform2754.ChainActive.counts
                  (Reentry.ChainBins.Group.shrink idx.1 idx.2) .one))) r_j) =
        rho ^ m *
          ∑ idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P,
            (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
              (Reentry.ChainBins.Group.route idx h)) * W_key idx := by
      rw [← Finset.sum_attach (Reentry.ChainBins.Group.exactKeys u j s_kind P)
        (fun idx => (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
          (Reentry.ChainBins.Group.route idx h)) * W_key idx),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      dsimp only [W_key]
      rw [dif_pos idx.2]
      try ring
    rw [hattach_eq]
    have hprice_le_sec :
        (∑ idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P,
          (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
            (Reentry.ChainBins.Group.route idx h)) * W_key idx) ≤
        ∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
          (∏ h : Fin q, Reentry.ChainBins.tariff u j (t_prof h) (s_kind h)
            (Reentry.ChainBins.Group.route idx h)) * W_key idx := by
      refine (Finset.sum_le_sum fun idx _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Reentry.ChainBins.Group.rosterSub hA hW hL)
          (fun idx _ _ => mul_nonneg
            (Finset.prod_nonneg fun h _ => Reentry.ChainBins.Group.tariffPos ..)
            (hW_key_nn idx)))
      refine mul_le_mul_of_nonneg_right ?_ (hW_key_nn idx)
      refine Finset.prod_le_prod (fun h _ => Reentry.Paired.ChainHistory.pricePos ..) fun h _ => ?_
      unfold Reentry.Paired.ChainHistory.price Reentry.ChainBins.tariff
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ht_prof h _) (Nat.cast_nonneg _)) (by norm_num)
    -- Apply `scaleBill` and `oneProfile` directly on `Keys`
    have hscale_key :
        (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
          (∏ h : Fin q, Reentry.ChainBins.tariff u j (t_prof h) (s_kind h)
            (Reentry.ChainBins.Group.route idx h)) * W_key idx) ≤
        Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
          ∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
            (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b
              (t_prof h) (s_kind h) (Reentry.ChainBins.Group.route idx h)) * W_key idx := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun idx hsec => ?_
      obtain ⟨ea, ew, el⟩ := (mem_filter_iff.mp hsec).2
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hW_key_nn idx)
      have hp := Finset.prod_le_prod (s := Finset.univ)
        (fun h _ => Reentry.ChainBins.Group.tariffPos u j (t_prof h) (s_kind h)
          (Reentry.ChainBins.Group.route idx h))
        (fun h _ => Reentry.ChainBins.Group.localBound u j sw sh_b (t_prof h) (s_kind h)
          (Reentry.ChainBins.Group.route idx h))
      rw [Finset.prod_mul_distrib, Reentry.ChainBins.Group.productCharge, ea, ew, el] at hp
      exact hp
    have hone_key : ∃ d : Fin 4,
        (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
          (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b
            (t_prof h) (s_kind h) (Reentry.ChainBins.Group.route idx h)) * W_key idx) =
        ∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
          (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b
            d (s_kind h) (Reentry.ChainBins.Group.route idx h)) * W_key idx := by
      have hchoose : ∃ d : Fin 4, L.card = 1 → ∀ h ∈ L, t_prof h = d := by
        by_cases h1 : L.card = 1
        · obtain ⟨h₀, rfl⟩ := Finset.card_eq_one.mp h1
          exact ⟨t_prof h₀, by simp⟩
        · exact ⟨0, fun z => (h1 z).elim⟩
      obtain ⟨d, hd⟩ := hchoose
      refine ⟨d, Finset.sum_congr rfl fun idx hsec => ?_⟩
      apply congrArg (· * W_key idx)
      refine Finset.prod_congr rfl fun h _ => ?_
      by_cases hf : s_kind h = .fresh
      · by_cases hn : (Reentry.ChainBins.Group.route idx h).shape = .dark
        · simp [Reentry.ChainBins.Group.localCost, hn]
        · by_cases h1 : L.card = 1
          · have hm : h ∈ L := by
              rw [← (mem_filter_iff.mp hsec).2.2.2]
              simp [Reentry.ChainBins.Group.active, Reentry.ChainBins.Group.pool, hf, hn]
            rw [hd h1 h hm]
          · simp [hf, sh_b, Reentry.ChainBins.Group.localCost,
              Reentry.ChainBins.Group.normalizedRate, Reentry.ChainBins.Group.spikeH, h1]
      · cases es : s_kind h <;>
          simp [Reentry.ChainBins.Group.localCost, Reentry.ChainBins.Group.normalizedRate]
        exact (hf es).elim
    obtain ⟨d, hd_eq⟩ := hone_key
    -- Collapse `sector` back to `exactKeys` (since `W_key idx = 0` outside `exactKeys`)
    -- and biject `exactKeys` onto `Pick u j s_kind P` via `shrinkSum` + `quietAverageV2`!
    have hsec_shrink :
        (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
          (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b
            d (s_kind h) (Reentry.ChainBins.Group.route idx h)) * W_key idx) =
        ∑ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
          (∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
            (Reentry.ChainBins.Group.emit pk x)) *
          ((mix.map fun mx =>
            ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
              ((∑ z_j : ↥P → Fin (Paths.radix j),
                rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                  (V_w rem (Uniform2754.ChainActive.counts pk .two)
                    (Uniform2754.ChainActive.counts pk .one))) /
                (Paths.radix j : ℚ) ^ P.card)).sum) := by
      rw [← Finset.sum_subset (Reentry.ChainBins.Group.rosterSub hA hW hL)
        (fun idx _ hnot => by dsimp only [W_key]; rw [dif_neg hnot, mul_zero])]
      refine Reentry.ChainBins.Group.shrinkSum u j s_kind P
        (fun _ hh => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hh)))
        _ _ fun idx hidx => ?_
      let pk := Reentry.ChainBins.Group.shrink idx hidx
      have hoff : ∀ h : Fin q, h ∉ P → (Reentry.ChainBins.Group.route idx h).run = .dark := by
        intro h hnP
        have h1 : (Reentry.ChainBins.Group.route idx h).shape = .dark :=
          Classical.not_not.mp (mt ((mem_filter_iff.mp hidx).2 h).mp hnP)
        rw [hroute_plain idx h] at h1
        exact h1
      have hprod_loc :
          (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind h)
            (Reentry.ChainBins.Group.route idx h)) =
          ∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
            (Reentry.ChainBins.Group.emit pk x) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun h : Fin q => h ∈ P)]
        have h1 : (∏ x : {h : Fin q // h ∉ P},
            Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
              (Reentry.ChainBins.Group.route idx x.val)) = 1 :=
          Finset.prod_eq_one fun x _ => by
            have hd_x : (Reentry.ChainBins.Group.route idx x.val).shape = .dark := by
              rw [hroute_plain idx x.val]; exact hoff x.val x.property
            rw [Reentry.ChainBins.Group.localCost, if_pos hd_x]
        rw [h1, mul_one]
        exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
      rw [hprod_loc]
      congr 1
      dsimp only [W_key]
      rw [dif_pos hidx]
      unfold stepRowAvg
      by_cases hj3 : j = 3
      · subst hj3
        dsimp only [mix]
        rw [if_pos rfl, if_pos rfl]
        have hbal := Uniform2754.Small.sizes s_kind
        rw [Fintype.card_fin] at hbal
        have hqn_eq : min q (st.k + st.x + st.y + st.h + st.w + t) =
            min q (q - n + st.w + t) := by
          have hk_s : st.k = Uniform2754.Small.size s_kind .center := rfl
          have hx_s : st.x = Uniform2754.Small.size s_kind .one := rfl
          have hy_s : st.y = Uniform2754.Small.size s_kind .two := rfl
          have hh_s : st.h = Uniform2754.Small.size s_kind .fresh := rfl
          dsimp only [n]
          omega
        rw [hqn_eq]
        have hq_avg : ∀ vsh : ℕ,
            (∑ z_3 : Fin q → Fin (Paths.radix 3),
              rowV2 3 m r_j vsh (fun h => (Reentry.ChainBins.Group.route idx h).run) z_3
                (V_w rem (Uniform2754.ChainActive.counts pk .two)
                  (Uniform2754.ChainActive.counts pk .one))) /
              (Paths.radix 3 : ℚ) ^ q =
            (∑ z_3 : ↥P → Fin (Paths.radix 3),
              rowV2 3 m r_j vsh (Uniform2754.ChainActive.runs pk) z_3
                (V_w rem (Uniform2754.ChainActive.counts pk .two)
                  (Uniform2754.ChainActive.counts pk .one))) /
              (Paths.radix 3 : ℚ) ^ P.card := by
          intro vsh
          have hs :=
            quietAverageV2 3 m r_j vsh P (fun h => (Reentry.ChainBins.Group.route idx h).run)
              (V_w rem (Uniform2754.ChainActive.counts pk .two)
                (Uniform2754.ChainActive.counts pk .one)) hoff
          rw [Fintype.card_fin] at hs
          exact hs
        try simp only [show Reentry.ChainBins.Group.shrink idx hidx = pk from rfl]
        simp_rw [hq_avg]
        exact quotaList_sum_eq_analyticQuota hquota (min_le_left q _)
          (fun vsh => (∑ z_3 : ↥P → Fin (Paths.radix 3),
            rowV2 3 m r_j vsh (Uniform2754.ChainActive.runs pk) z_3
              (V_w rem (Uniform2754.ChainActive.counts pk .two)
                (Uniform2754.ChainActive.counts pk .one))) /
            (Paths.radix 3 : ℚ) ^ P.card)
      · dsimp only [mix]
        rw [if_neg hj3, if_neg hj3]
        try simp only [List.map_singleton, List.sum_singleton, Nat.cast_one, div_one, one_mul]
        have hs :=
          quietAverageV2 j m r_j 0 P (fun h => (Reentry.ChainBins.Group.route idx h).run)
            (V_w rem (Uniform2754.ChainActive.counts pk .two)
              (Uniform2754.ChainActive.counts pk .one)) hoff
        rw [Fintype.card_fin] at hs
        exact hs
    -- Verify `RoleModeMatch` and `hrole` for `(A, W, L, outR, sw, sh_b)`
    have hmode : RoleModeMatchN A W L outR sw sh_b := by
      dsimp only [outR, sw, sh_b]
      by_cases hsw : Reentry.ChainBins.Group.spikeW A.card W.card L.card = true
      · obtain ⟨hA0, hW1, hL0⟩ := of_decide_eq_true hsw
        have hsh_f : Reentry.ChainBins.Group.spikeH L.card = false := by
          unfold Reentry.ChainBins.Group.spikeH; rw [hL0]; decide
        rw [if_pos hsw]
        exact Or.inr (Or.inl ⟨rfl, hsw, hsh_f,
          Finset.card_eq_zero.mp hA0, hW1, Finset.card_eq_zero.mp hL0⟩)
      · have hsw_f : Reentry.ChainBins.Group.spikeW A.card W.card L.card = false :=
          Bool.eq_false_iff.mpr hsw
        rw [if_neg hsw]
        by_cases hl1 : L.card = 1
        · have hsh_t : Reentry.ChainBins.Group.spikeH L.card = true := decide_eq_true hl1
          have hll1 : l = 1 := hl1
          rw [if_pos hll1]
          exact Or.inr (Or.inr ⟨rfl, hsw_f, hsh_t, hl1⟩)
        · have hsh_f : Reentry.ChainBins.Group.spikeH L.card = false :=
            decide_eq_false hl1
          have hll1 : l ≠ 1 := hl1
          rw [if_neg hll1]
          exact Or.inl ⟨rfl, hsw_f, hsh_f⟩
    have hrole : if shapeOf u j < 4 ∨ m = 0 then outR = 0 else outR < 3 := by
      obtain ⟨_, h1_fr, h2_ol⟩ := ordStatus_early_pools (recOrdStatus K R₀ j)
      split_ifs with hcond
      · rcases hcond with hsh_lt4 | hm0
        · have hj_le1 : j ≤ 1 := by
            unfold shapeOf at hsh_lt4
            split_ifs at hsh_lt4 <;> omega
          have hW_emp : W = ∅ := Finset.subset_empty.mp (by rwa [← h2_ol (by omega)] : W ⊆ ∅)
          have hL_emp : L = ∅ := Finset.subset_empty.mp (by rwa [← h1_fr hj_le1] : L ⊆ ∅)
          dsimp only [outR, sw, l]
          simp [hW_emp, hL_emp, Reentry.ChainBins.Group.spikeW]
        · have hW0 : W.card = 0 := by dsimp only [m, t, l] at hm0; omega
          have hL0 : L.card = 0 := by dsimp only [m, t, l] at hm0; omega
          dsimp only [outR, sw, l]
          simp [hW0, hL0, Reentry.ChainBins.Group.spikeW]
      · dsimp only [outR]
        split_ifs <;> omega
    have hmx_nn : ∀ mx ∈ mix, 0 ≤ (mx.2.1 : ℚ) / (mx.2.2 : ℚ) :=
      fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmx_j0 : ∀ mx ∈ mix, j = 0 → mx.1 = 0 := by
      intro mx hmx hj0
      dsimp only [mix] at hmx
      rw [if_neg (by omega : j ≠ 3)] at hmx
      simp only [List.mem_singleton] at hmx
      rw [hmx]
    -- Apply `cstPhysV2_older_chord` across `chord`
    have hchord_dom : ∀ (ea eb : ℕ), ea + eb ≤ st.k + m → ∀ r' ≤ 48,
        V_w rem ea eb r' ≤
          ((chord.map fun ch => ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) * V_w ch.1 ea eb r').sum) := by
      intro ea eb heab r' hr'
      dsimp only [chord]
      by_cases hch_cond : 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW
      · rw [if_pos hch_cond]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hj1_4 : 4 ≤ j + 1 := by omega
        have hj1_10 : j + 1 ≤ 10 := by omega
        have hrem_le : rem ≤ maxW := hch_cond.2.2.2.le
        have hmaxW_pos : (0 : ℚ) < (maxW : ℚ) :=
          Nat.cast_pos.mpr (lt_trans hch_cond.2.2.1 hch_cond.2.2.2)
        have hmaxW_fit : maxW ≤ q - (st.k + m - ea - eb) - (st.y + eb) - ea - st.x := by
          have hmin : min q 9 ≤ q := min_le_left q 9
          dsimp only [maxW]
          omega
        have hch_ineq := cstPhysV2_older_chord k hu1 rad quota sharedEBank
          hj1_4 hj1_10 (st.k + m - ea - eb) (st.y + eb) ea st.x hrem_le hmaxW_fit hr'
        dsimp only [V_w, scaledCst]
        rw [le_iff_exists_nonneg_add] at hch_ineq ⊢
        -- Direct division by `(maxW : ℚ) * 2^p_j1 > 0`
        obtain ⟨d_gap, hd_nn, hd_eq⟩ := hch_ineq
        have hp_pos : (0 : ℚ) < (2 : ℚ) ^ p_j1 := by positivity
        refine ⟨d_gap / ((maxW : ℚ) * (2 : ℚ) ^ p_j1),
          div_nonneg hd_nn (mul_pos hmaxW_pos hp_pos).le, ?_⟩
        have hmaxW_ne : (maxW : ℚ) ≠ 0 := hmaxW_pos.ne'
        have hp_ne : (2 : ℚ) ^ p_j1 ≠ 0 := hp_pos.ne'
        have e1 : (2:ℚ) ^ (40 + 12 * (11 - (j + 1))) = 2 ^ p_j1 := rfl
        have e2 : exactOffersOf q (Event.width k) rad quota sharedEBank = Oe := rfl
        rw [e2] at hd_eq
        field_simp [hmaxW_ne, hp_ne]
        try simp only [e1]
        first
          | linear_combination (2:ℚ) ^ p_j1 * hd_eq
          | linear_combination (-(2:ℚ) ^ p_j1) * hd_eq
          | linarith
      · rw [if_neg hch_cond]
        simp
    -- Bound the `Pick` sum via `hchord_dom` + `rankGroup_step_le` for each `(ch, mx)`
    have hlist_sum_rowV2 : ∀ {α : Type} (ls : List α) (wt : α → ℚ) (fn : α → ℕ → ℚ)
        (pk : Reentry.ChainBins.Group.Pick u j s_kind P) (vsh : ℕ)
        (z_j : ↥P → Fin (Paths.radix j)),
        rowV2 j m r_j vsh (Uniform2754.ChainActive.runs pk) z_j
          (fun r' => (ls.map fun a => wt a * fn a r').sum) =
        (ls.map fun a =>
          wt a * rowV2 j m r_j vsh (Uniform2754.ChainActive.runs pk) z_j (fn a)).sum := by
      intro α ls wt fn pk vsh z_j
      induction ls with
      | nil =>
          simpa using rowV2_mul j m r_j vsh (Uniform2754.ChainActive.runs pk) z_j 0 (fun _ => 0)
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [rowV2_add, rowV2_mul, ih]
    have hlist_sum_comm_fin : ∀ {α β : Type} [Fintype β] (ls : List α) (f : α → β → ℚ),
        (∑ b : β, (ls.map fun a => f a b).sum) =
          (ls.map fun a => ∑ b : β, f a b).sum := by
      intro α β _ ls f
      induction ls with
      | nil => simp
      | cons hd tl ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    have hpick_le :
        (∑ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
          (∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
            (Reentry.ChainBins.Group.emit pk x)) *
          ((mix.map fun mx =>
            ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
              ((∑ z_j : ↥P → Fin (Paths.radix j),
                rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                  (V_w rem (Uniform2754.ChainActive.counts pk .two)
                    (Uniform2754.ChainActive.counts pk .one))) /
                (Paths.radix j : ℚ) ^ P.card)).sum)) ≤
        ((chord.map fun ch =>
          ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
            ((mix.map fun mx =>
              ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                ((((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
                  laneMix (CstPhysV2 k q Oe) (j + 1)
                    (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
                    (edgeVec e)).sum) /
                  ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))).sum)).sum) := by
      have hp0_cap : ∀ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
          j = 0 →
            (Finset.univ.filter fun x : ↥P =>
              ((Uniform2754.ChainActive.runs pk x).atSlot 3).live = true).card ≤ 8 := by
        intro pk hj0
        have hP_card : Fintype.card ↥P = st.k + m := by
          rw [Fintype.card_coe, Reentry.ChainBins.Group.rosterCard hA hW hL]
          dsimp only [st, statusToMix, ChainDetailed.state, ChainCompact.End.asState, m, t, l, g_j, R₀]
          omega
        exact (Finset.card_le_univ _).trans (hP_card.le.trans hkm)
      have h1 : ∀ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
          ((mix.map fun mx =>
            ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
              ((∑ z_j : ↥P → Fin (Paths.radix j),
                rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                  (V_w rem (Uniform2754.ChainActive.counts pk .two)
                    (Uniform2754.ChainActive.counts pk .one))) /
                (Paths.radix j : ℚ) ^ P.card)).sum) ≤
          (chord.map fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              ((mix.map fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((∑ z_j : ↥P → Fin (Paths.radix j),
                    rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                      (V_w ch.1 (Uniform2754.ChainActive.counts pk .two)
                        (Uniform2754.ChainActive.counts pk .one))) /
                    (Paths.radix j : ℚ) ^ P.card)).sum)).sum := by
        intro pk
        have heab : Uniform2754.ChainActive.counts pk .two +
            Uniform2754.ChainActive.counts pk .one ≤ st.k + m := by
          have hbal := (Uniform2754.ChainActive.conservation pk).1
          have hP_card : Fintype.card ↥P = st.k + m := by
            rw [Fintype.card_coe, Reentry.ChainBins.Group.rosterCard hA hW hL]
            dsimp only [st, statusToMix, ChainDetailed.state, ChainCompact.End.asState, m, t, l, g_j, R₀]
            omega
          have hc := Fintype.card_coe P
          omega
        have hstep_mx : ∀ mx ∈ mix,
            ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
              ((∑ z_j : ↥P → Fin (Paths.radix j),
                rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                  (V_w rem (Uniform2754.ChainActive.counts pk .two)
                    (Uniform2754.ChainActive.counts pk .one))) /
                (Paths.radix j : ℚ) ^ P.card) ≤
            (chord.map fun ch =>
              ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
                (((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((∑ z_j : ↥P → Fin (Paths.radix j),
                    rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                      (V_w ch.1 (Uniform2754.ChainActive.counts pk .two)
                        (Uniform2754.ChainActive.counts pk .one))) /
                    (Paths.radix j : ℚ) ^ P.card))).sum := by
          intro mx hmx
          have hrow_le : ∀ z_j : ↥P → Fin (Paths.radix j),
              rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                (V_w rem (Uniform2754.ChainActive.counts pk .two)
                  (Uniform2754.ChainActive.counts pk .one)) ≤
              (chord.map fun ch =>
                ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
                  rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                    (V_w ch.1 (Uniform2754.ChainActive.counts pk .two)
                      (Uniform2754.ChainActive.counts pk .one))).sum := by
            intro z_j
            rw [← hlist_sum_rowV2]
            exact rowV2_mono j m r_j mx.1 _ z_j _ _ (hp0_cap pk)
              (hchord_dom _ _ heab)
          refine (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Finset.sum_le_sum fun z_j _ => hrow_le z_j)
              (by positivity))
            (hmx_nn mx hmx)).trans (le_of_eq ?_)
          rw [hlist_sum_comm_fin]
          clear hrow_le
          induction chord with
          | nil => simp
          | cons ch chs ihc =>
              simp only [List.map_cons, List.sum_cons, ← Finset.mul_sum, ← ihc]
              ring
        refine (List.sum_le_sum hstep_mx).trans (le_of_eq ?_)
        clear hstep_mx
        have hswap : ∀ {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → ℚ),
            (l1.map fun a => (l2.map fun b => f a b).sum).sum =
              (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
          intro α β l1 l2 f
          induction l1 with
          | nil => simp
          | cons a as ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              rw [← List.sum_map_add]
        rw [hswap]
        simp only [List.sum_map_mul_left]
      have hmul_pk : ∀ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
          (∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
            (Reentry.ChainBins.Group.emit pk x)) *
          ((mix.map fun mx =>
            ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
              ((∑ z_j : ↥P → Fin (Paths.radix j),
                rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                  (V_w rem (Uniform2754.ChainActive.counts pk .two)
                    (Uniform2754.ChainActive.counts pk .one))) /
                (Paths.radix j : ℚ) ^ P.card)).sum) ≤
          (chord.map fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              ((mix.map fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
                    (Reentry.ChainBins.Group.emit pk x)) *
                  ((∑ z_j : ↥P → Fin (Paths.radix j),
                    rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                      (V_w ch.1 (Uniform2754.ChainActive.counts pk .two)
                        (Uniform2754.ChainActive.counts pk .one))) /
                    (Paths.radix j : ℚ) ^ P.card))).sum)).sum := by
        intro pk
        have hloc_nn : 0 ≤ ∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
            (Reentry.ChainBins.Group.emit pk x) :=
          Finset.prod_nonneg fun _ _ => Reentry.ChainBins.localPos ..
        refine (mul_le_mul_of_nonneg_left (h1 pk) hloc_nn).trans (le_of_eq ?_)
        clear h1
        induction chord with
        | nil => simp
        | cons ch chs ihc =>
            simp only [List.map_cons, List.sum_cons, mul_add, ihc]
            congr 1
            induction mix with
            | nil => simp
            | cons mx mxs ihm =>
                simp only [List.map_cons, List.sum_cons, mul_add, ← ihm]
                ring
      refine (Finset.sum_le_sum fun pk _ => hmul_pk pk).trans ?_
      rw [hlist_sum_comm_fin]
      refine List.sum_le_sum fun ch _ => ?_
      rw [← Finset.mul_sum, hlist_sum_comm_fin]
      refine mul_le_mul_of_nonneg_left (List.sum_le_sum fun mx hmx => ?_)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hmx_nn mx hmx)
      -- Apply `rankGroup_step_le` to `(ch, mx)`!
      have hRS := @Fact.out (RankStepHoldsNarrow sharedEBank) _
      have hrg := hRS hu_16_32 hj s_kind hA hW hL hmode hkm hm4
        (fun hj0 => ⟨hjb0_m0 hj0, hmx_j0 mx hmx hj0⟩) hrole d hr_j
        (V_w ch.1) (hVw_nn ch.1) (hVw_anti ch.1)
      refine hrg.trans (le_of_eq ?_)
      have hlm_div : ∀ e : CompactEdge,
          laneMix (fun _ _ r' => V_w ch.1 e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r_j mx.1 (edgeVec e) =
            laneMix (CstPhysV2 k q Oe) (j + 1) (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
              (edgeVec e) / (2 : ℚ) ^ p_j1 := by
        intro e
        unfold laneMix V_w scaledCst nextStateKXY
        simp only [Finset.sum_div, mul_div_assoc, add_div,
          show 40 + 12 * (11 - (j + 1)) = p_j1 from rfl]
      have hmap_div :
          (((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
            laneMix (fun _ _ r' => V_w ch.1 e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r_j mx.1
              (edgeVec e)).sum) =
          (((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
            laneMix (CstPhysV2 k q Oe) (j + 1) (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
              (edgeVec e)).sum) / (2 : ℚ) ^ p_j1 := by
        simp_rw [hlm_div]
        induction sharedEBank.get (groupIdx (shapeOf u j) outR st.k m) with
        | nil => simp
        | cons _ _ ihe => simp [List.map_cons, List.sum_cons, add_div, ihe]
      change (((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
          laneMix (fun _ _ r' => V_w ch.1 e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r_j mx.1
            (edgeVec e)).sum) / (2 : ℚ) ^ 60 = _
      rw [hmap_div, div_div, mul_comm ((2 : ℚ) ^ p_j1) ((2 : ℚ) ^ 60)]
    -- Chain `hprice_le_sec`, `hscale_key`, `hd_eq`, and `hpick_le`
    have hrho_nn : 0 ≤ rho ^ m := pow_nonneg (by unfold rho; norm_num) m
    have hsc_nn : 0 ≤ Reentry.ChainBins.Group.scalar u j A.card W.card L.card :=
      Reentry.ChainBins.Group.scalarPos ..
    calc rho ^ m *
            (∑ idx ∈ Reentry.ChainBins.Group.exactKeys u j s_kind P,
              (∏ h : Fin q, Reentry.Paired.ChainHistory.price (g_j h) u j
                (Reentry.ChainBins.Group.route idx h)) * W_key idx)
        ≤ rho ^ m *
            (Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
              ∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
                (∏ h : Fin q, Reentry.ChainBins.Group.localCost sw sh_b
                  d (s_kind h) (Reentry.ChainBins.Group.route idx h)) * W_key idx) :=
          mul_le_mul_of_nonneg_left
            (hprice_le_sec.trans (hscale_key.trans_eq (congrArg _ hd_eq))) hrho_nn
      _ = Reentry.ChainBins.Group.scalar u j A.card W.card L.card * rho ^ m *
            (∑ pk : Reentry.ChainBins.Group.Pick u j s_kind P,
              (∏ x : ↥P, Reentry.ChainBins.Group.localCost sw sh_b d (s_kind x.val)
                (Reentry.ChainBins.Group.emit pk x)) *
              ((mix.map fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((∑ z_j : ↥P → Fin (Paths.radix j),
                    rowV2 j m r_j mx.1 (Uniform2754.ChainActive.runs pk) z_j
                      (V_w rem (Uniform2754.ChainActive.counts pk .two)
                        (Uniform2754.ChainActive.counts pk .one))) /
                    (Paths.radix j : ℚ) ^ P.card)).sum)) := by
          rw [hsec_shrink]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpick_le (mul_nonneg hsc_nn hrho_nn)

/-! ### `rawOffersExact` Step Evaluation Across All Blocks `0 ≤ j < 11` (Including `j = 0` and `j = 3`) -/

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
