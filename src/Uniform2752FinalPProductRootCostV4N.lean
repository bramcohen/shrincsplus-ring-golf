import Uniform2752FinalPProductRootCostV1N
import Uniform2752FinalPProductRootCostV4
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainCompact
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
theorem rootCostV_6_16 : Columns.RootCostV 0 ⟨5, by decide⟩ := by
 have hP : productExactOffers 0 ⟨5, by decide⟩ = Cell6_16.Oe6_16 := rfl
 have hR : productRad 0 ⟨5, by decide⟩ = Cell6_16.rad6_16 := rfl
 have hW : Event.width (0 : Fin 3) = 16 := rfl
 have hq : (⟨5, by decide⟩ : Fin 28).val + 1 = 6 := rfl
 refine rootCostV_of_quota_supported 0 ⟨5, by decide⟩
  ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
  Cell6_16.quota6_16 ?_ ?_ ?_ ?_
 · rw [hW, hq]; exact quota6_16_ok
 · intro j _ s _
   rw [hP, hR, hW, hq]
   exact Oe6_16_pay_eq j s
 · intro j _ s hs
   rw [hP, hR, hW, hq]
   exact Oe6_16_items_eq j s hs
 · intro s hs r hr
   exact (Cell6_16.G6_16_supported hs r hr).symm.le
#print axioms rootCostV_6_16
end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
