import Uniform2752FinalPProductRootCostV1N
import Uniform2752FinalPProductRootCostV2
/-!
Statement and proofs; built by the lead before landing.

Narrow copy of `Uniform2752FinalPProductRootCostV2`: every declaration of it that takes the named input is restated and
reproved here verbatim, with the input `[Fact (RankStepHolds sharedEBank)]` replaced by
`[Fact (RankStepHoldsNarrow sharedEBank)]` (`Uniform2752FinalPProductRankStepNarrow`; role 1: `A = ∅`,
`|W| = 1`, `L = ∅`). Namespace `Uniform2754.ChainDetailed.Product.StepsR.Narrow`. Declarations of `Uniform2752FinalPProductRootCostV2` that do not take the named input (`quota7_16_ok`, `G7_16_bankG`, `quota8_16_ok`, `G8_16_bankG`, `quota9_16_ok`, `G9_16_bankG`, `quota10_16_ok`, `G10_16_bankG`, `quota11_16_ok`, `G11_16_bankG`, `quota12_16_ok`, `G12_16_bankG`, `quota13_16_ok`, `G13_16_bankG`, `quota14_16_ok`, `G14_16_bankG`, `quota15_16_ok`, `G15_16_bankG`, `quota16_16_ok`, `G16_16_bankG`, `quota17_16_ok`, `G17_16_bankG`, `quota18_16_ok`, `G18_16_bankG`, `quota19_16_ok`, `G19_16_bankG`, `quota20_16_ok`, `G20_16_bankG`, `quota21_16_ok`, `G21_16_bankG`, `quota22_16_ok`, `G22_16_bankG`, `quota23_16_ok`, `G23_16_bankG`, `quota24_16_ok`, `G24_16_bankG`, `quota25_16_ok`, `G25_16_bankG`, `quota26_16_ok`, `G26_16_bankG`, `quota27_16_ok`, `G27_16_bankG`) are not copied: the copies use the originals.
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



theorem rootCostV_9_16 : Columns.RootCostV 0 ⟨8, by decide⟩ :=
  rootCostV_of_quota 0 ⟨8, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell9_16.quota9_16 quota9_16_ok rfl G9_16_bankG

theorem rootCostV_10_16 : Columns.RootCostV 0 ⟨9, by decide⟩ :=
  rootCostV_of_quota 0 ⟨9, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell10_16.quota10_16 quota10_16_ok rfl G10_16_bankG

theorem rootCostV_11_16 : Columns.RootCostV 0 ⟨10, by decide⟩ :=
  rootCostV_of_quota 0 ⟨10, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell11_16.quota11_16 quota11_16_ok rfl G11_16_bankG

theorem rootCostV_12_16 : Columns.RootCostV 0 ⟨11, by decide⟩ :=
  rootCostV_of_quota 0 ⟨11, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell12_16.quota12_16 quota12_16_ok rfl G12_16_bankG

theorem rootCostV_13_16 : Columns.RootCostV 0 ⟨12, by decide⟩ :=
  rootCostV_of_quota 0 ⟨12, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell13_16.quota13_16 quota13_16_ok rfl G13_16_bankG

theorem rootCostV_14_16 : Columns.RootCostV 0 ⟨13, by decide⟩ :=
  rootCostV_of_quota 0 ⟨13, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell14_16.quota14_16 quota14_16_ok rfl G14_16_bankG

theorem rootCostV_15_16 : Columns.RootCostV 0 ⟨14, by decide⟩ :=
  rootCostV_of_quota 0 ⟨14, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell15_16.quota15_16 quota15_16_ok rfl G15_16_bankG

theorem rootCostV_16_16 : Columns.RootCostV 0 ⟨15, by decide⟩ :=
  rootCostV_of_quota 0 ⟨15, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell16_16.quota16_16 quota16_16_ok rfl G16_16_bankG

theorem rootCostV_17_16 : Columns.RootCostV 0 ⟨16, by decide⟩ :=
  rootCostV_of_quota 0 ⟨16, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell17_16.quota17_16 quota17_16_ok rfl G17_16_bankG

theorem rootCostV_18_16 : Columns.RootCostV 0 ⟨17, by decide⟩ :=
  rootCostV_of_quota 0 ⟨17, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell18_16.quota18_16 quota18_16_ok rfl G18_16_bankG

theorem rootCostV_19_16 : Columns.RootCostV 0 ⟨18, by decide⟩ :=
  rootCostV_of_quota 0 ⟨18, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell19_16.quota19_16 quota19_16_ok rfl G19_16_bankG

theorem rootCostV_20_16 : Columns.RootCostV 0 ⟨19, by decide⟩ :=
  rootCostV_of_quota 0 ⟨19, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell20_16.quota20_16 quota20_16_ok rfl G20_16_bankG

theorem rootCostV_21_16 : Columns.RootCostV 0 ⟨20, by decide⟩ :=
  rootCostV_of_quota 0 ⟨20, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell21_16.quota21_16 quota21_16_ok rfl G21_16_bankG

theorem rootCostV_22_16 : Columns.RootCostV 0 ⟨21, by decide⟩ :=
  rootCostV_of_quota 0 ⟨21, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell22_16.quota22_16 quota22_16_ok rfl G22_16_bankG

theorem rootCostV_23_16 : Columns.RootCostV 0 ⟨22, by decide⟩ :=
  rootCostV_of_quota 0 ⟨22, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell23_16.quota23_16 quota23_16_ok rfl G23_16_bankG

theorem rootCostV_24_16 : Columns.RootCostV 0 ⟨23, by decide⟩ :=
  rootCostV_of_quota 0 ⟨23, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell24_16.quota24_16 quota24_16_ok rfl G24_16_bankG

theorem rootCostV_25_16 : Columns.RootCostV 0 ⟨24, by decide⟩ :=
  rootCostV_of_quota 0 ⟨24, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell25_16.quota25_16 quota25_16_ok rfl G25_16_bankG

theorem rootCostV_26_16 : Columns.RootCostV 0 ⟨25, by decide⟩ :=
  rootCostV_of_quota 0 ⟨25, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell26_16.quota26_16 quota26_16_ok rfl G26_16_bankG

theorem rootCostV_27_16 : Columns.RootCostV 0 ⟨26, by decide⟩ :=
  rootCostV_of_quota 0 ⟨26, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell27_16.quota27_16 quota27_16_ok rfl G27_16_bankG

#print axioms rootCostV_9_16
#print axioms rootCostV_10_16
#print axioms rootCostV_11_16
#print axioms rootCostV_12_16
#print axioms rootCostV_13_16
#print axioms rootCostV_14_16
#print axioms rootCostV_15_16
#print axioms rootCostV_16_16
#print axioms rootCostV_17_16
#print axioms rootCostV_18_16
#print axioms rootCostV_19_16
#print axioms rootCostV_20_16
#print axioms rootCostV_21_16
#print axioms rootCostV_22_16
#print axioms rootCostV_23_16
#print axioms rootCostV_24_16
#print axioms rootCostV_25_16
#print axioms rootCostV_26_16
#print axioms rootCostV_27_16

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
