import Uniform2752FinalPProductRootCostV1N
import Uniform2752FinalPProductRootCostV3
/-!
Statement and proofs; built by the lead before landing.

Narrow copy of `Uniform2752FinalPProductRootCostV3`: every declaration of it that takes the named input is restated and
reproved here verbatim, with the input `[Fact (RankStepHolds sharedEBank)]` replaced by
`[Fact (RankStepHoldsNarrow sharedEBank)]` (`Uniform2752FinalPProductRankStepNarrow`; role 1: `A = ∅`,
`|W| = 1`, `L = ∅`). Namespace `Uniform2754.ChainDetailed.Product.StepsR.Narrow`. Declarations of `Uniform2752FinalPProductRootCostV3` that do not take the named input (`quota9_32_ok`, `G9_32_bankG`, `quota10_32_ok`, `G10_32_bankG`, `quota11_32_ok`, `G11_32_bankG`, `quota12_32_ok`, `G12_32_bankG`, `quota13_32_ok`, `G13_32_bankG`, `quota14_32_ok`, `G14_32_bankG`, `quota15_32_ok`, `G15_32_bankG`, `quota16_32_ok`, `G16_32_bankG`, `quota17_32_ok`, `G17_32_bankG`, `quota18_32_ok`, `G18_32_bankG`, `quota19_32_ok`, `G19_32_bankG`, `quota20_32_ok`, `G20_32_bankG`, `quota21_32_ok`, `G21_32_bankG`, `quota22_32_ok`, `G22_32_bankG`, `quota23_32_ok`, `G23_32_bankG`, `quota24_32_ok`, `G24_32_bankG`, `quota25_32_ok`, `G25_32_bankG`, `quota26_32_ok`, `G26_32_bankG`) are not copied: the copies use the originals.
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




theorem rootCostV_12_32 : Columns.RootCostV 1 ⟨11, by decide⟩ :=
  rootCostV_of_quota 1 ⟨11, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell12_32.quota12_32 quota12_32_ok rfl G12_32_bankG

theorem rootCostV_13_32 : Columns.RootCostV 1 ⟨12, by decide⟩ :=
  rootCostV_of_quota 1 ⟨12, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell13_32.quota13_32 quota13_32_ok rfl G13_32_bankG

theorem rootCostV_14_32 : Columns.RootCostV 1 ⟨13, by decide⟩ :=
  rootCostV_of_quota 1 ⟨13, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell14_32.quota14_32 quota14_32_ok rfl G14_32_bankG

theorem rootCostV_15_32 : Columns.RootCostV 1 ⟨14, by decide⟩ :=
  rootCostV_of_quota 1 ⟨14, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell15_32.quota15_32 quota15_32_ok rfl G15_32_bankG

theorem rootCostV_16_32 : Columns.RootCostV 1 ⟨15, by decide⟩ :=
  rootCostV_of_quota 1 ⟨15, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell16_32.quota16_32 quota16_32_ok rfl G16_32_bankG

theorem rootCostV_17_32 : Columns.RootCostV 1 ⟨16, by decide⟩ :=
  rootCostV_of_quota 1 ⟨16, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell17_32.quota17_32 quota17_32_ok rfl G17_32_bankG

theorem rootCostV_18_32 : Columns.RootCostV 1 ⟨17, by decide⟩ :=
  rootCostV_of_quota 1 ⟨17, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell18_32.quota18_32 quota18_32_ok rfl G18_32_bankG

theorem rootCostV_19_32 : Columns.RootCostV 1 ⟨18, by decide⟩ :=
  rootCostV_of_quota 1 ⟨18, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell19_32.quota19_32 quota19_32_ok rfl G19_32_bankG

theorem rootCostV_20_32 : Columns.RootCostV 1 ⟨19, by decide⟩ :=
  rootCostV_of_quota 1 ⟨19, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell20_32.quota20_32 quota20_32_ok rfl G20_32_bankG

theorem rootCostV_21_32 : Columns.RootCostV 1 ⟨20, by decide⟩ :=
  rootCostV_of_quota 1 ⟨20, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell21_32.quota21_32 quota21_32_ok rfl G21_32_bankG

theorem rootCostV_22_32 : Columns.RootCostV 1 ⟨21, by decide⟩ :=
  rootCostV_of_quota 1 ⟨21, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell22_32.quota22_32 quota22_32_ok rfl G22_32_bankG

theorem rootCostV_23_32 : Columns.RootCostV 1 ⟨22, by decide⟩ :=
  rootCostV_of_quota 1 ⟨22, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell23_32.quota23_32 quota23_32_ok rfl G23_32_bankG

theorem rootCostV_24_32 : Columns.RootCostV 1 ⟨23, by decide⟩ :=
  rootCostV_of_quota 1 ⟨23, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell24_32.quota24_32 quota24_32_ok rfl G24_32_bankG

theorem rootCostV_25_32 : Columns.RootCostV 1 ⟨24, by decide⟩ :=
  rootCostV_of_quota 1 ⟨24, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell25_32.quota25_32 quota25_32_ok rfl G25_32_bankG


#print axioms rootCostV_12_32
#print axioms rootCostV_13_32
#print axioms rootCostV_14_32
#print axioms rootCostV_15_32
#print axioms rootCostV_16_32
#print axioms rootCostV_17_32
#print axioms rootCostV_18_32
#print axioms rootCostV_19_32
#print axioms rootCostV_20_32
#print axioms rootCostV_21_32
#print axioms rootCostV_22_32
#print axioms rootCostV_23_32
#print axioms rootCostV_24_32
#print axioms rootCostV_25_32

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
