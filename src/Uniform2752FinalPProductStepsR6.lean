import Uniform2752FinalPProductStepsR5
import Uniform2752FinalPProductStepsR6N
/-!
Statement and proofs; built by the lead before landing.

Part 6 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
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

variable [Fact (RankStepHolds sharedEBank)]


/-- Retained-sector step bound at block `j < 11`: applies the `(j + 1)` induction hypothesis
    on every exact key in `(A, W, L)`, pushes sums inside `prefixApply`, and bounds the continuation
    at every lane `r_j ≤ 48` by `chordList` × `mixList` × `sharedEBank` `laneMix`. -/
/-- Wide `RankStepHolds` implies `RankStepHoldsNarrow`. -/
theorem rankStepHoldsNarrow_of_wide [h : Fact (RankStepHolds sharedEBank)] :
    Fact (RankStepHoldsNarrow sharedEBank) :=
  ⟨fun hu hb s hA hW hL hmode hkm hm4 hb0 hrole d hr V_exit hV_nn hV_anti =>
    h.out hu hb s hA hW hL (RankStep.roleModeMatch_of_narrow hmode) hkm hm4 hb0 hrole d hr V_exit hV_nn hV_anti⟩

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
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.retained_sector_step_le hk hq2 hq28 hquota z K hj Rp hvp hne_j t_prof ht_prof
    hA hW hL hkm hm4 hr hIH

#print axioms retained_sector_step_le

end StepsR
end
end Uniform2754.ChainDetailed.Product
