import Uniform2752FinalPProductStepsR7
import Uniform2752FinalPProductStepsR8N
/-!
Statement and proofs; built by the lead before landing.

Part 8 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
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

private theorem rankStepHoldsNarrow_of_wide8 [h : Fact (RankStepHolds sharedEBank)] :
    Fact (RankStepHoldsNarrow sharedEBank) :=
  ⟨fun hu hb s hA hW hL hmode hkm hm4 hb0 hrole d hr V_exit hV_nn hV_anti =>
    h.out hu hb s hA hW hL (RankStep.roleModeMatch_of_narrow hmode) hkm hm4 hb0 hrole d hr V_exit hV_nn hV_anti⟩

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
  haveI := rankStepHoldsNarrow_of_wide8
  exact Narrow.prefix_tree_bound hk hq2 hq28 hlow hcell hquota z hK1 hr j hj11

/-- Congruence of `CstPhysV2` across any two `ExactOffers` that agree on `j < 11, Supported q j s`,
    given `OffersOK q Oe₁` (which guarantees supportedness of all successor states). -/
theorem CstPhysV2_congr_supported (k : Fin 3) {q : ℕ} {Oe₁ Oe₂ : ExactOffers}
    (hOe₁ : OffersOK q Oe₁)
    (hpay : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactPayment j s = Oe₂.exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported q j s → Oe₁.exactItems j s = Oe₂.exactItems j s) :
    ∀ j ≤ 11, ∀ s, Supported q j s → ∀ r,
      CstPhysV2 k q Oe₁ j s r = CstPhysV2 k q Oe₂ j s r := by
  haveI := rankStepHoldsNarrow_of_wide8
  exact Narrow.CstPhysV2_congr_supported k hOe₁ hpay hitems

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
  haveI := rankStepHoldsNarrow_of_wide8
  exact Narrow.rootCost_of_exactOffersOf hk hq2 hq28 hlow hcell hquota j₀ hj₀ hr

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
  haveI := rankStepHoldsNarrow_of_wide8
  exact Narrow.rootCost_of_exactCell hk hq2 hq28 hlow hcell hquota hOe hpay hitems j₀ hj₀ hr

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
