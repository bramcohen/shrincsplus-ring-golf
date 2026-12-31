import Uniform2752FinalPProductStepsR8
/-! Narrow root and cell bounds using the shared prefix induction in StepsR8. -/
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
  have htree := Narrow.prefix_tree_bound hk hq2 hq28 hlow hcell hquota z hK1 hr 0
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

#print axioms prefix_tree_bound
#print axioms CstPhysV2_congr_supported
#print axioms rootCost_of_exactOffersOf
#print axioms rootCost_of_exactCell
#print axioms cellTableV2_of_exactCell
#print axioms cellDataC_of_exactCell
#print axioms cellBounds_of_exactCell

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
