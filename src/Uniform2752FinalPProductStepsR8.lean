import Uniform2752FinalPProductStepsR7
/-! Prove the prefix induction with the narrow rank hypothesis, then specialize it to wide inputs. -/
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

/-! ### Backward Stopped-Tree Induction from `j = 11` down to `j = 0` -/

/-- Master backward tree induction over `0 ≤ j ≤ 11`: for every valid `j`-block plain-run prefix `Rp`,
    the sum of `suffixScoreAtV2` over `piFinset (recSet k z K (extRun Rp) j)` is bounded by
    `prefixFactor k K Rp * prefixApply u K Rp (scaledCst k q Oe j (statusToMix j ...)) r`. -/
theorem prefix_tree_bound {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    (z : Reentry.Core k) {K : Finset (Fin q)} (hK1 : 1 ≤ K.card)
    {r : ℕ} (hr : r ≤ 48)
    (j : ℕ) (hj11 : j ≤ 11) :
    ∀ (Rp : Fin j → Fin q → Reentry.Run),
      ValidPrefix (Event.width k) K Rp →
      (∑ a ∈ Fintype.piFinset (recSet k z K (extRun Rp) j),
        (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
      prefixFactor k K Rp *
        prefixApply (Event.width k) K Rp
          (scaledCst k q (exactOffersOf q (Event.width k) rad quota sharedEBank) j
            (statusToMix j (recStatus K (extRun Rp) j))) r := by
  let u := Event.width k
  let Oe := exactOffersOf q u rad quota sharedEBank
  have hu : Reentry.Width u := Reentry.widthOK k
  have hu_16_32 := width_16_or_32 hk
  have hOe_nn := exactOffersOf_nonneg q u rad quota sharedEBank
  have hCst_nn := cstPhysV2_nonneg_all k q Oe hOe_nn
  induction hj11 using Nat.decreasingInduction with
  | self =>
      intro Rp hvp
      exact complete_record_leaf_le hk hq2 hq28 Oe hOe_nn z hK1 Rp hvp hr
  | of_succ j hj ih =>
      intro Rp hvp
      let v := Reentry.coreWord k z
      let w := Contacts.fromRoute v
      let R₀ := extRun Rp
      let S_j := recSet k z K R₀ j
      let g_j := recStatus K R₀ j
      let s_kind (h : Fin q) := Reentry.Paired.ChainHistory.kind j (g_j h)
      let st := statusToMix j g_j
      let n := q - st.k - st.x - st.y - st.h
      let n_free := (Reentry.ChainBins.Group.pool s_kind .free).card
      let p_j1 := 40 + 12 * (11 - (j + 1))
      by_cases hne_j : ∀ h : Fin q, (S_j h).Nonempty
      · have auth := Reentry.canonical k
        have hw : (w.site 0).val < u := by
          have h1 : (w.site 0).val = z.1.val := auth.1 z
          rw [h1]; exact z.1.isLt
        have hp : ∀ x : Reentry.Core k, ((Reentry.routeOf k x).site 0).val < u :=
          fun x => by rw [auth.1 x]; exact x.1.isLt
        have hold_j : ∀ h : Fin q, Reentry.Paired.History (Reentry.routeOf k) Prod.fst w
            (S_j h) j (Reentry.rootMass u K h * recSlotPrice k K R₀ h j) (g_j h) :=
          fun h => recSet_history k z K R₀ h j hj.le (hne_j h)
        choose t_prof ht_prof using fun h => Reentry.Paired.ChainHistory.envelopeBound hu (hold_j h)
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
        -- Step 1: Cover `piFinset S_j` across `idx : Group.Keys u j s_kind`
        let fam (idx : Reentry.ChainBins.Group.Keys u j s_kind) :
            Finset (Fin q → Reentry.Core k) :=
          Fintype.piFinset (fun h =>
            (S_j h).filter fun x =>
              Reentry.Models (Reentry.routeOf k x) w (4 * j)
                (Reentry.ChainBins.Group.route idx h).run)
        have hcover : ∀ a ∈ Fintype.piFinset S_j,
            ∃ idx : Reentry.ChainBins.Group.Keys u j s_kind, a ∈ fam idx := by
          intro a ha
          have hper_h : ∀ h : Fin q,
              ∃ k_h : Fin (Reentry.ChainBins.choices u j (s_kind h)).length,
                a h ∈ (S_j h).filter fun x =>
                  Reentry.Models (Reentry.routeOf k x) w (4 * j)
                    ((Reentry.ChainBins.choices u j (s_kind h)).get k_h).run := by
            intro h
            have ha_h : a h ∈ S_j h := Fintype.mem_piFinset.mp ha h
            obtain ⟨i_h, hi_h⟩ := Reentry.Paired.cover hu hw (fun x _ => hp x) hj (hold_j h)
              (a h) ha_h (l := none) trivial
            have hmem_ch : (Reentry.Paired.offers (g_j h) u j (Reentry.Paired.flipWord w (4 * j)) none).get i_h ∈
                Reentry.ChainBins.choices u j (s_kind h) := by
              rw [← Reentry.ChainBins.choiceEq u j (g_j h) w]
              exact List.get_mem _ _
            obtain ⟨k_h, hk_h⟩ := List.mem_iff_get.mp hmem_ch
            refine ⟨k_h, mem_filter_iff.mpr ⟨ha_h, ?_⟩⟩
            have hm_ch : Reentry.Paired.Choice.Matches (Reentry.routeOf k (a h)) w (4 * j)
                ((Reentry.ChainBins.choices u j (s_kind h)).get k_h) := by
              rw [hk_h]
              exact (mem_filter_iff.mp hi_h).2
            obtain ⟨rn_h, _, heq_h⟩ := List.mem_map.mp
              (List.get_mem (Reentry.ChainBins.choices u j (s_kind h)) k_h)
            change Reentry.Paired.Choice.Matches (Reentry.routeOf k (a h)) w (4 * j)
              ((Reentry.ChainBins.choices u j (s_kind h)).get k_h) at hm_ch
            rw [← heq_h] at hm_ch ⊢
            exact hm_ch.1
          choose idx hidx using hper_h
          exact ⟨idx, Fintype.mem_piFinset.mpr hidx⟩
        have hsplit := Reentry.splitSum (Fintype.piFinset S_j) fam hcover
          (fun a => (suffixScoreAtV2 k a v 0 r : ℚ))
          (fun a => (suffixScoreAtV2 k a v 0 r).2)
        -- Step 2: Partition `Keys u j s_kind` into sectors `(A, W, L)`
        have hpart_keys :
            (∑ idx : Reentry.ChainBins.Group.Keys u j s_kind,
              ∑ a ∈ fam idx, (suffixScoreAtV2 k a v 0 r : ℚ)) =
            ∑ A ∈ (Reentry.ChainBins.Group.pool s_kind .free).powerset,
              ∑ W ∈ (Reentry.ChainBins.Group.pool s_kind .older).powerset,
                ∑ L ∈ (Reentry.ChainBins.Group.pool s_kind .fresh).powerset,
                  ∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
                    ∑ a ∈ fam idx, (suffixScoreAtV2 k a v 0 r : ℚ) := by
          unfold Reentry.ChainBins.Group.sector
          simp_rw [sum_filter_eq_sum_ite]
          simp_rw [Finset.sum_comm (s := (Reentry.ChainBins.Group.pool s_kind .fresh).powerset)
            (t := Finset.univ),
            Finset.sum_comm (s := (Reentry.ChainBins.Group.pool s_kind .older).powerset)
            (t := Finset.univ)]
          rw [Finset.sum_comm (s := (Reentry.ChainBins.Group.pool s_kind .free).powerset)
            (t := Finset.univ)]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hyes : ∀ c, Reentry.ChainBins.Group.active s_kind c
              (Reentry.ChainBins.Group.route idx) ∈
              (Reentry.ChainBins.Group.pool s_kind c).powerset :=
            fun c => Finset.mem_powerset.mpr (filter_subset_iff _)
          simp only [ite_and, ← Finset.sum_ite_irrel]
          simp [Finset.sum_ite_eq, hyes]
        -- Step 3: Bound every sector `(A, W, L)` by `secFn A.card W.card L.card`
        let secFn (a_c w_c l : ℕ) (r_j : ℕ) : ℚ :=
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
        have hper_sec :
            ∀ A ∈ (Reentry.ChainBins.Group.pool s_kind .free).powerset,
            ∀ W ∈ (Reentry.ChainBins.Group.pool s_kind .older).powerset,
            ∀ L ∈ (Reentry.ChainBins.Group.pool s_kind .fresh).powerset,
              (∑ idx ∈ Reentry.ChainBins.Group.sector u j s_kind A W L,
                ∑ a ∈ fam idx, (suffixScoreAtV2 k a v 0 r : ℚ)) ≤
              prefixFactor k K Rp *
                prefixApply u K Rp (secFn A.card W.card L.card) r := by
          intro A hAm W hWm L hLm
          have hA := Finset.mem_powerset.mp hAm
          have hW := Finset.mem_powerset.mp hWm
          have hL := Finset.mem_powerset.mp hLm
          by_cases hdrop :
              st.k + (A.card + W.card + L.card) > 8 ∨
                (A.card + W.card + L.card) > 4 ∨ q - n + (A.card + W.card) > 9
          · have hfn_eq : secFn A.card W.card L.card =
                (fun _ =>
                  Reentry.ChainBins.Group.scalar u j A.card W.card L.card *
                    Reentry.ChainBins.Spill.uplift A.card W.card L.card *
                    ((rad j st.k (A.card + W.card + L.card) : ℚ) / (2 : ℚ) ^ 244) *
                    Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind L.card *
                    rho ^ n) := by
              funext r_j; dsimp only [secFn]; exact if_pos hdrop
            rw [hfn_eq]
            exact drop_sector_leaf_le hq2 hq28 hlow hcell z K hj Rp hvp hne_j
              t_prof ht_prof hA hW hL r
          · have hkm : st.k + (A.card + W.card + L.card) ≤ 8 := by omega
            have hm4 : A.card + W.card + L.card ≤ 4 := by omega
            have hfn_eq : secFn A.card W.card L.card =
                (fun r_j =>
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
                  Reentry.ChainBins.Group.scalar u j A.card W.card L.card * rho ^ m *
                    ((chord.map fun ch =>
                      ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
                        ((mix.map fun mx =>
                          ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                            ((((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
                              laneMix (CstPhysV2 k q Oe) (j + 1)
                                (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
                                (edgeVec e)).sum) /
                              ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))).sum)).sum)) := by
              funext r_j; dsimp only [secFn]; exact if_neg hdrop
            rw [hfn_eq]
            exact retained_sector_step_le hk hq2 hq28 hquota z K hj Rp hvp hne_j
              t_prof ht_prof hA hW hL hkm hm4 hr
              (fun rn_j hvp_next => ih (snocRun Rp rn_j) hvp_next)
        -- Step 4: Sum over `(A, W, L)`, pull `prefixApply` out, compress powersets to `grouped`,
        -- and apply `grouped_sectors_le_scaledCst`!
        refine hsplit.trans ?_
        rw [hpart_keys]
        refine (Finset.sum_le_sum fun A hAm =>
          Finset.sum_le_sum fun W hWm =>
            Finset.sum_le_sum fun L hLm => hper_sec A hAm W hWm L hLm).trans ?_
        simp_rw [← Finset.mul_sum, prefixApply_sum]
        refine mul_le_mul_of_nonneg_left ?_ (prefixFactor_nonneg k K Rp)
        refine prefixApply_mono u hu_16_32 hq2 hq28 K Rp hvp _ _ (fun r_j hr_j => ?_) hr
        have hcomp_eq :
            (∑ A ∈ (Reentry.ChainBins.Group.pool s_kind .free).powerset,
              ∑ W ∈ (Reentry.ChainBins.Group.pool s_kind .older).powerset,
                ∑ L ∈ (Reentry.ChainBins.Group.pool s_kind .fresh).powerset,
                  secFn A.card W.card L.card r_j) =
            Reentry.ChainBins.Group.grouped n_free st.w st.h
              (fun a_c w_c l => secFn a_c w_c l r_j) := by
          have hw_card : (Reentry.ChainBins.Group.pool s_kind .older).card = st.w := rfl
          have hh_card : (Reentry.ChainBins.Group.pool s_kind .fresh).card = st.h := rfl
          have hf_card : (Reentry.ChainBins.Group.pool s_kind .free).card = n_free := rfl
          unfold Reentry.ChainBins.Group.grouped
          rw [← hf_card, ← hw_card, ← hh_card]
          simp_rw [← Reentry.ChainBins.Group.compress]
        rw [hcomp_eq]
        have hj0_w0 : j = 0 → (ChainDetailed.state s_kind).w = 0 := by
          intro hj0
          have hol0 := (ordStatus_early_pools (recOrdStatus K R₀ j)).2.2 (by omega)
          change (Reentry.ChainBins.Group.pool s_kind .older).card = 0
          rw [show Reentry.ChainBins.Group.pool s_kind .older = ∅ from hol0]; rfl
        exact _root_.Uniform2754.ChainDetailed.Product.StepsR.grouped_sectors_le_scaledCst hk hquota hj s_kind hj0_w0 hr_j
      · -- Some `S_j h₀` is empty: `piFinset S_j = ∅`
        obtain ⟨h₀, hh₀⟩ := Classical.not_forall.mp hne_j
        rw [Finset.not_nonempty_iff_eq_empty] at hh₀
        have hemp : Fintype.piFinset S_j = ∅ := by
          ext a
          simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
          intro hall
          have := hall h₀
          rw [hh₀] at this
          exact Finset.notMem_empty _ this
        rw [hemp, Finset.sum_empty]
        exact mul_nonneg (prefixFactor_nonneg k K Rp)
          (prefixApply_nonneg u hu_16_32 hq2 hq28 K Rp hvp _
            (fun r' _ => div_nonneg (hCst_nn j _ r') (by positivity)) hr)


/-! ### Section 5: Congruence of `CstPhysV2` on Supported States, `rootCost`, and `CellTableCV2` Closure -/

/-- Congruence of `CstPhysV2` across any two `ExactOffers` that agree on `j < 11, Supported q j s`,
    given `OffersOK q Oe₁` (which guarantees supportedness of all successor states). -/
theorem CstPhysV2_congr_supported (k : Fin 3) {q : ℕ} {Oe₁ Oe₂ : ExactOffers}
    (hOe₁ : OffersOK q Oe₁)
    (hpay : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactPayment j s = Oe₂.exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactItems j s = Oe₂.exactItems j s) :
    ∀ j ≤ 11, ∀ s, Supported q j s → ∀ r,
      CstPhysV2 k q Oe₁ j s r = CstPhysV2 k q Oe₂ j s r := by
  have haux : ∀ rem ≤ 11, ∀ s, Supported q (11 - rem) s → ∀ r,
      cstPhysV2Aux k q Oe₁ rem s r = cstPhysV2Aux k q Oe₂ rem s r := by
    intro rem
    induction rem with
    | zero =>
        intro _ _ _ _
        rfl
    | succ rem ih =>
        intro hrem1 s hs r
        let j := 11 - (rem + 1)
        have hj : j < 11 := by omega
        have hj_eq : 11 - (rem + 1) = j := rfl
        have hrem_eq : 11 - rem = j + 1 := by omega
        rw [hj_eq] at hs
        unfold cstPhysV2Aux
        by_cases hr : r ≤ 48
        · rw [if_pos hr, if_pos hr]
          congr 1
          unfold stepSum
          rw [hpay j hj s hs, ← hitems j hj s hs]
          rw [show Oe₁.exactItems (11 - (rem + 1)) s = Oe₁.exactItems j s from rfl]
          refine congrArg₂ (· + ·) rfl ?_
          refine congrArg (List.sum (α := ℚ)) (List.map_congr_left (l := Oe₁.exactItems j s)
            fun it hit => ?_)
          have hit_sup := ((hOe₁ j hj s hs).2 it hit).2
          unfold Item.value
          congr 1
          refine congrArg (List.sum (α := ℚ)) (List.map_congr_left fun p hp => ?_)
          have hp_sup : Supported q (11 - rem) p.1 := by
            rw [hrem_eq]; exact (hit_sup p hp).1
          unfold laneMix
          try dsimp only
          rw [if_pos rfl, if_pos rfl, ih (by omega) p.1 hp_sup 0]
          congr 1
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [if_pos rfl, if_pos rfl, ih (by omega) p.1 hp_sup _]
        · rw [if_neg hr, if_neg hr]
  intro j hj11 s hs r
  unfold CstPhysV2
  rw [if_pos hj11, if_pos hj11]
  have hsub : 11 - (11 - j) = j := by omega
  exact haux (11 - j) (by omega) s (by rwa [hsub]) r

end Narrow

variable [Fact (RankStepHolds sharedEBank)]

theorem prefix_tree_bound {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    (z : Reentry.Core k) {K : Finset (Fin q)} (hK1 : 1 ≤ K.card)
    {r : ℕ} (hr : r ≤ 48)
    (j : ℕ) (hj11 : j ≤ 11) :
    ∀ (Rp : Fin j → Fin q → Reentry.Run),
      ValidPrefix (Event.width k) K Rp →
      (∑ a ∈ Fintype.piFinset (recSet k z K (extRun Rp) j),
        (suffixScoreAtV2 k a (Reentry.coreWord k z) 0 r : ℚ)) ≤
      prefixFactor k K Rp *
        prefixApply (Event.width k) K Rp
          (scaledCst k q (exactOffersOf q (Event.width k) rad quota sharedEBank) j
            (statusToMix j (recStatus K (extRun Rp) j))) r := by
  letI : Fact (RankStepHoldsNarrow sharedEBank) :=
    ⟨narrow_of_rankStep (@Fact.out (RankStepHolds sharedEBank) _)⟩
  exact Narrow.prefix_tree_bound hk hq2 hq28 hlow hcell hquota z hK1 hr j hj11

theorem CstPhysV2_congr_supported (k : Fin 3) {q : ℕ} {Oe₁ Oe₂ : ExactOffers}
    (hOe₁ : OffersOK q Oe₁)
    (hpay : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactPayment j s = Oe₂.exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactItems j s = Oe₂.exactItems j s) :
    ∀ j ≤ 11, ∀ s, Supported q j s → ∀ r,
      CstPhysV2 k q Oe₁ j s r = CstPhysV2 k q Oe₂ j s r := by
  letI : Fact (RankStepHoldsNarrow sharedEBank) :=
    ⟨narrow_of_rankStep (@Fact.out (RankStepHolds sharedEBank) _)⟩
  exact Narrow.CstPhysV2_congr_supported (Oe₂ := Oe₂) k hOe₁ hpay hitems

omit [Fact (RankStepHolds sharedEBank)] in
theorem rootSet_piFinset_eq_coreSetFiber (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) :
    Fintype.piFinset
      (Reentry.rootSet (Reentry.routeOf k)
        (Contacts.fromRoute (Reentry.coreWord k z)) K) =
      coreSetFiber k q z.1 K := by
  have hA := Reentry.canonical k
  have hz0 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  ext a
  simp only [Fintype.mem_piFinset, Reentry.rootSet, coreSetFiber, mem_filter_iff,
    Finset.mem_univ, true_and]
  constructor
  · intro hall
    ext h
    simp only [mem_filter_iff, Finset.mem_univ, true_and]
    rw [← hall h, Fin.ext_iff (a := (Reentry.routeOf k (a h)).site 0), hA.1 (a h), hz0,
      Fin.ext_iff]
  · intro hK h
    rw [← hK]
    simp only [mem_filter_iff, Finset.mem_univ, true_and]
    rw [Fin.ext_iff, hA.1 (a h), hz0, Fin.ext_iff]

omit [Fact (RankStepHolds sharedEBank)] in
theorem statusToMix_zero_eq_rsRoot {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (j₀ : Fin q) (hK : K.card = j₀.val + 1) :
    statusToMix 0 (recStatus K R 0) = CellCommon.rsRoot j₀ := by
  let s_kind (h : Fin q) := Reentry.Paired.ChainHistory.kind 0 (recStatus K R 0 h)
  have hkind : ∀ h : Fin q, s_kind h = if h ∈ K then .center else .free := by
    intro h
    dsimp only [s_kind]
    rw [recStatus_zero]
    unfold Reentry.Paired.rootGroup
    by_cases hh : h ∈ K
    · rw [if_pos hh, if_pos hh]; rfl
    · rw [if_neg hh, if_neg hh]; rfl
  have hcen : Reentry.Paired.ChainHistory.population s_kind .center = j₀.val + 1 := by
    unfold Reentry.Paired.ChainHistory.population
    have heq : (Finset.univ.filter fun h : Fin q => s_kind h = .center) = K := by
      ext h
      simp only [mem_filter_iff, Finset.mem_univ, true_and, hkind h]
      by_cases hh : h ∈ K <;> simp [hh]
    rw [heq, hK]
  have hzero : ∀ c : Reentry.Paired.ChainHistory.Kind,
      c ≠ .center → c ≠ .free → Reentry.Paired.ChainHistory.population s_kind c = 0 := by
    intro c hnc hnf
    unfold Reentry.Paired.ChainHistory.population
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro h hh
    have heq := (mem_filter_iff.mp hh).2
    rw [hkind h] at heq
    by_cases hk : h ∈ K
    · rw [if_pos hk] at heq; exact hnc heq.symm
    · rw [if_neg hk] at heq; exact hnf heq.symm
  unfold statusToMix ChainDetailed.state ChainCompact.End.asState CellCommon.rsRoot
  change Mix.State.mk (Reentry.Paired.ChainHistory.population s_kind .center)
    (Reentry.Paired.ChainHistory.population s_kind .one)
    (Reentry.Paired.ChainHistory.population s_kind .two)
    (Reentry.Paired.ChainHistory.population s_kind .fresh)
    (Reentry.Paired.ChainHistory.population s_kind .older) = _
  rw [hcen,
    hzero .one (by decide) (by decide),
    hzero .two (by decide) (by decide),
    hzero .fresh (by decide) (by decide),
    hzero .older (by decide) (by decide)]

/-- Direct `rootCost` bound for `exactOffersOf q (Event.width k) rad quota sharedEBank` across all
    Product cells (`k ∈ {0, 1}`, `2 ≤ q ≤ 28`) and active roots `j₀.val < 8`, lanes `r ≤ 48`. -/
theorem rootCost_of_exactOffersOf {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    (j₀ : Fin q) (hj₀ : j₀.val < 8) {r : ℕ} (hr : r ≤ 48) :
    let Oe := exactOffersOf q (Event.width k) rad quota sharedEBank
    Reentry.fee1 (nuLawProd k q (j₀.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) q j₀ *
      CstPhysV2 k q Oe 0 (CellCommon.rsRoot j₀) r) := by
  intro Oe
  have hOe_nn := exactOffersOf_nonneg q (Event.width k) rad quota sharedEBank
  have hCst0 : 0 ≤ CstPhysV2 k q Oe 0 (CellCommon.rsRoot j₀) r :=
    cstPhysV2_nonneg_all k q Oe hOe_nn 0 (CellCommon.rsRoot j₀) r
  refine rootCost_of_stepBound hk Oe j₀ r hCst0 fun z K hK => ?_
  have hK1 : 1 ≤ K.card := by omega
  have hK8 : K.card ≤ 8 := by omega
  let Rp₀ : Fin 0 → Fin q → Reentry.Run := fun b => Fin.elim0 b
  have hvp₀ : StepsR.ValidPrefix (Event.width k) K Rp₀ :=
    StepsR.validPrefix_zero (Event.width k) hK8 Rp₀
  have htree := StepsR.prefix_tree_bound hk hq2 hq28 hlow hcell hquota z hK1 hr 0
    (Nat.zero_le 11) Rp₀ hvp₀
  have hrec0 : recSet k z K (StepsR.extRun Rp₀) 0 =
      Reentry.rootSet (Reentry.routeOf k)
        (Contacts.fromRoute (Reentry.coreWord k z)) K := rfl
  rw [hrec0, rootSet_piFinset_eq_coreSetFiber k z K,
    statusToMix_zero_eq_rsRoot K (StepsR.extRun Rp₀) j₀ hK] at htree
  refine htree.trans (le_of_eq ?_)
  unfold StepsR.prefixFactor StepsR.prefixApply StepsR.scaledCst
  simp only [recSlotPrice_zero, mul_one, Finset.prod_empty]
  rw [Reentry.exactRoot K, Fintype.card_fin, coreSetFiber_card_eq, hK]
  have h39_rho : ((39 : ℚ) / 40) ^ (q - (j₀.val + 1)) = 1 / rho ^ (q - (j₀.val + 1)) := by
    rw [one_div, ← inv_pow]
    congr 1
    unfold rho; norm_num
  have hrho_ne : rho ^ (q - (j₀.val + 1)) ≠ 0 := by
    apply pow_ne_zero; unfold rho; norm_num
  have h172 : 40 + 12 * (11 - 0) = 172 := rfl
  rw [h39_rho, h172, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_mul]
  push_cast
  field_simp [hrho_ne]
  try ring

/-- Master polymorphic `rootCost` bound for any `Oe : ExactOffers` (`OffersOK q Oe`) agreeing with
    `exactOffersOf q (Event.width k) rad quota sharedEBank` on `j < 11, Supported q j s`
    (covering both the 39 `exactOffersOf` cells and standalone `(6, 16)` `Oe6_16`). -/
theorem rootCost_of_exactCell {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow q (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    {Oe : ExactOffers} (hOe : OffersOK q Oe)
    (hpay : ∀ j < 11, ∀ s, Supported q j s →
      Oe.exactPayment j s =
        (exactOffersOf q (Event.width k) rad quota sharedEBank).exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported q j s →
      Oe.exactItems j s =
        (exactOffersOf q (Event.width k) rad quota sharedEBank).exactItems j s)
    (j₀ : Fin q) (hj₀ : j₀.val < 8) {r : ℕ} (hr : r ≤ 48) :
    Reentry.fee1 (nuLawProd k q (j₀.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) q j₀ *
      CstPhysV2 k q Oe 0 (CellCommon.rsRoot j₀) r) := by
  have hcongr := CstPhysV2_congr_supported k hOe hpay hitems
    0 (Nat.zero_le 11) (CellCommon.rsRoot j₀) (CellCommon.hroot_of_lt8 j₀ hj₀) r
  rw [hcongr]
  exact rootCost_of_exactOffersOf hk hq2 hq28 hlow hcell hquota j₀ hj₀ hr

/-- Status-(a) `Reentry.CellTableCV2 k i` for any Product cell (`k ∈ {0, 1}`, `2 ≤ i.val + 1 ≤ 28`)
    with `checkCellScalar = true` (discharging `ScalarRootBound` uniformly across all `q`). -/
def cellTableV2_of_exactCell (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (hq28 : i.val + 1 ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow (i.val + 1) (Event.width k) valT scalar0 rad = true)
    (V : ChainDetailed.Page) (Oe : ExactOffers) (hOe : OffersOK (i.val + 1) Oe)
    (G : Mix.State → ℕ → ℚ) (R : Receipt (i.val + 1) V (roundOffers Oe) G) :
    Reentry.CellTableCV2 k i where
  ι := Fin (i.val + 1)
  C := Reentry.CProd k (i.val + 1)
  finι := inferInstance
  finC := inferInstance
  w := CellCommon.wRoot (Event.width k) (i.val + 1)
  ν := fun j => nuLawProd k (i.val + 1) (j.val + 1)
  Z := fun _ => Reentry.ZProd k (i.val + 1)
  L := CellCommon.LRootGe9 (Event.width k) (i.val + 1) V scalar0
  a := CellCommon.aOf k
  b := CellCommon.bOf k
  t16 := CellCommon.t16Of k
  hw0 := CellCommon.hw0Root (Event.width k) (i.val + 1)
  hZ := fun _ => ZProd_nonneg_root k (i.val + 1)
  ha := CellCommon.haOf k
  hb := CellCommon.hbOf k
  hab := CellCommon.habOf k
  ht := CellCommon.ht16Of k
  hwid := CellCommon.hwidOf k
  q := i.val + 1
  V := V
  Oe := Oe
  hOe := hOe
  G := G
  R := R
  st := fun j : Fin (i.val + 1) => j.val < 8
  rs := CellCommon.rsRoot
  sc := CellCommon.scRoot (Event.width k) (i.val + 1)
  hroot := fun j hj => CellCommon.hroot_of_lt8 j hj
  hsc := fun j _ => CellCommon.hscRoot (Event.width k) (i.val + 1) j
  hL := fun j hj _ => if_pos hj
  scalarLane := CellCommon.scalarLane_of_bound k
    (fun j => nuLawProd k (i.val + 1) (j.val + 1))
    (fun _ => Reentry.ZProd k (i.val + 1))
    (fun _ => ZProd_nonneg_root k (i.val + 1))
    (CellCommon.LRootGe9 (Event.width k) (i.val + 1) V scalar0)
    (CellCommon.t16Of k) (CellCommon.ht16Of k)
    (fun j hj r => by unfold CellCommon.LRootGe9; rw [if_neg hj, if_neg hj])
    (scalarRootBound_of_cellScalar hk hq28 V hlow hcell)

/-- Status-(a) `Reentry.CellDataC k i` for any Product cell (`G = bankG (i.val + 1)`), with
    `hfeeAt`, `ScalarRootBound`, `Model` (`modelRecurV2_bank`), and `rootCost` all discharged. -/
def cellDataC_of_exactCell (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (hq2 : 2 ≤ i.val + 1) (hq28 : i.val + 1 ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow (i.val + 1) (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) (i.val + 1) quota = true)
    (V : ChainDetailed.Page) (Oe : ExactOffers) (hOe : OffersOK (i.val + 1) Oe)
    (G : Mix.State → ℕ → ℚ) (R : Receipt (i.val + 1) V (roundOffers Oe) G)
    (hG : G = bankG (i.val + 1))
    (hpay : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      Oe.exactPayment j s =
        (exactOffersOf (i.val + 1) (Event.width k) rad quota sharedEBank).exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      Oe.exactItems j s =
        (exactOffersOf (i.val + 1) (Event.width k) rad quota sharedEBank).exactItems j s) :
    Reentry.CellDataC k i :=
  let T := cellTableV2_of_exactCell k i hk hq28 hlow hcell V Oe hOe G R
  T.toC.toData (hfeeAt_prod k i) (T.model_bank hG)
    (fun j hj _ hr => rootCost_of_exactCell hk hq2 hq28 hlow hcell hquota hOe hpay hitems j hj hr)

/-- Complete status-(a) per-cell bounds (`linearFee`, `trueDirectFee`, `ordDiag`) for any Product
    cell passing `Receipt`, `G = bankG`, `checkCellScalar`, and `checkQuotaTable`
    (ZERO open hypotheses). -/
theorem cellBounds_of_exactCell (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (hq2 : 2 ≤ i.val + 1) (hq28 : i.val + 1 ≤ 28)
    {fullLow : Uniform2754.Small.Packed.Low}
    (hlow : ∀ s < 6, ∀ k' m, k' + m ≤ 28 → ∀ i ≤ k' + m,
      Reentry.ChainBins.Spill.template s k' m i ≤ fullLow s k' m i)
    {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {rad : ℕ → ℕ → ℕ → ℕ}
    (hcell : checkCellScalar fullLow (i.val + 1) (Event.width k) valT scalar0 rad = true)
    {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) (i.val + 1) quota = true)
    (V : ChainDetailed.Page) (Oe : ExactOffers) (hOe : OffersOK (i.val + 1) Oe)
    (G : Mix.State → ℕ → ℚ) (R : Receipt (i.val + 1) V (roundOffers Oe) G)
    (hG : G = bankG (i.val + 1))
    (hpay : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      Oe.exactPayment j s =
        (exactOffersOf (i.val + 1) (Event.width k) rad quota sharedEBank).exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      Oe.exactItems j s =
        (exactOffersOf (i.val + 1) (Event.width k) rad quota sharedEBank).exactItems j s) :
    let D := cellDataC_of_exactCell k i hk hq2 hq28 hlow hcell hquota V Oe hOe G R hG hpay hitems
    Reentry.tableRead Load.linearFee k i ≤ Reentry.repairRate k i + Load.unitCap k * D.meanRoot ∧
    Reentry.tableRead Draw2754P.trueDirectFee k i ≤
      Reentry.repairRate k i + Load.unitCap k * D.feeRoot ∧
    Reentry.rd k i Draw2754P.ordDiag ≤ Load.unitCap k * D.diagRoot :=
  (cellTableV2_of_exactCell k i hk hq28 hlow hcell V Oe hOe G R).bounds_bank hG
    (hfeeAt_prod k i)
    (fun j hj _ hr => rootCost_of_exactCell hk hq2 hq28 hlow hcell hquota hOe hpay hitems j hj hr)

#print axioms StepsR.blockEntries_eq_arrivals_sub_wide
#print axioms StepsR.fullFrom_iff_all_retained
#print axioms StepsR.complete_record_leaf_le
#print axioms StepsR.drop_sector_leaf_le
#print axioms StepsR.retained_sector_step_le
#print axioms StepsR.grouped_sectors_le_scaledCst
#print axioms StepsR.prefix_tree_bound
#print axioms CstPhysV2_congr_supported
#print axioms rootCost_of_exactOffersOf
#print axioms rootCost_of_exactCell
#print axioms cellTableV2_of_exactCell
#print axioms cellDataC_of_exactCell
#print axioms cellBounds_of_exactCell

end StepsR
end
end Uniform2754.ChainDetailed.Product
