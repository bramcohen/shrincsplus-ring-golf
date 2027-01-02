import Uniform2752FinalPProductStepsR8N
import Uniform2752ColumnsCellData
import Uniform2752QuietModelBank
import Uniform2752FinalPProductModelCongr
/-!
Statement and proofs; built by the lead before landing.

Narrow copy of `Uniform2752FinalPProductRootCostV1`: every declaration of it that takes the named input is restated and
reproved here verbatim, with the input `[Fact (RankStepHolds sharedEBank)]` replaced by
`[Fact (RankStepHoldsNarrow sharedEBank)]` (`Uniform2752FinalPProductRankStepNarrow`; role 1: `A = ∅`,
`|W| = 1`, `L = ∅`). Namespace `Uniform2754.ChainDetailed.Product.StepsR.Narrow`.
-/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical
noncomputable section
namespace StepsR
namespace Narrow

variable [Fact (RankStepHoldsNarrow sharedEBank)]

/-- `RootCostV k i` from a passing quota table, offers that agree with `exactOffersOf` on supported
    states, and a guard table that dominates `bankG` on the supported terminal states. -/
theorem rootCostV_of_quota_supported (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (quota : ℕ → List (ℕ × ℕ × ℕ))
    (hquota : checkQuotaTable (Event.width k) (i.val + 1) quota = true)
    (hpay : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      (productExactOffers k i).exactPayment j s =
        (exactOffersOf (i.val + 1) (Event.width k) (productRad k i) quota
          sharedEBank).exactPayment j s)
    (hitems : ∀ j < 11, ∀ s, Supported (i.val + 1) j s →
      (productExactOffers k i).exactItems j s =
        (exactOffersOf (i.val + 1) (Event.width k) (productRad k i) quota
          sharedEBank).exactItems j s)
    (hG : ∀ s, Supported (i.val + 1) 11 s → ∀ r, r ≤ 48 →
      bankG (i.val + 1) s r ≤ productGuard k i s r) :
    Columns.RootCostV k i := by
  have hb := isProductCell_bounds ((not_mem_alignedCells_iff k i).mp h)
  have hq2 : 2 ≤ i.val + 1 := by omega
  have hq28 : i.val + 1 ≤ 28 := by omega
  have hOK := productOffersOK k i h
  have M : Model (i.val + 1) (roundOffers (productExactOffers k i)) (productGuard k i)
      (CstPhysV2 k (i.val + 1) (productExactOffers k i)) :=
    (modelRecurV2_bank k (i.val + 1) (productExactOffers k i) hOK).congr_supported_le hG
  intro j hj r hr
  have h1 := rootCost_of_exactCell hb.1 hq2 hq28 fullLow_template_le
    (productCellScalar_ok k i h) hquota hOK hpay hitems j hj hr
  have h2 := Receipt.bound (productReceiptV2 k i h) M 0 (Nat.zero_le 11) (CellCommon.rsRoot j)
    (CellCommon.hroot_of_lt8 j hj) r hr
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  exact mul_le_mul_of_nonneg_left h2 (CellCommon.hscRoot (Event.width k) (i.val + 1) j)

/-- `RootCostV k i` when the stored offers are `exactOffersOf … quota` and the guard is `bankG`. -/
theorem rootCostV_of_quota (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells)
    (quota : ℕ → List (ℕ × ℕ × ℕ))
    (hquota : checkQuotaTable (Event.width k) (i.val + 1) quota = true)
    (hOe : productExactOffers k i =
      exactOffersOf (i.val + 1) (Event.width k) (productRad k i) quota sharedEBank)
    (hG : productGuard k i = bankG (i.val + 1)) :
    Columns.RootCostV k i :=
  rootCostV_of_quota_supported k i h quota hquota (fun _ _ _ _ => by rw [hOe])
    (fun _ _ _ _ => by rw [hOe]) (fun _ _ _ _ => by rw [hG])

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
