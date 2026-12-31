import Uniform2752FinalPProductRootCostV1N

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

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota7_16_ok : checkQuotaTable 16 7 Cell7_16.quota7_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G7_16_bankG : productGuard 0 ⟨6, by decide⟩ = bankG 7 := by
  funext s r
  change Cell7_16.G7_16 s r = bankG 7 s r
  unfold Cell7_16.G7_16 guardOf bankG
  rw [Cell7_16.gBankQ7_eq]

theorem rootCostV_7_16 : Columns.RootCostV 0 ⟨6, by decide⟩ :=
  rootCostV_of_quota 0 ⟨6, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell7_16.quota7_16 quota7_16_ok rfl G7_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota8_16_ok : checkQuotaTable 16 8 Cell8_16.quota8_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G8_16_bankG : productGuard 0 ⟨7, by decide⟩ = bankG 8 := by
  funext s r
  change Cell8_16.G8_16 s r = bankG 8 s r
  unfold Cell8_16.G8_16 guardOf bankG
  rw [Cell8_16.gBankQ8_eq]

theorem rootCostV_8_16 : Columns.RootCostV 0 ⟨7, by decide⟩ :=
  rootCostV_of_quota 0 ⟨7, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell8_16.quota8_16 quota8_16_ok rfl G8_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota9_16_ok : checkQuotaTable 16 9 Cell9_16.quota9_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G9_16_bankG : productGuard 0 ⟨8, by decide⟩ = bankG 9 := by
  funext s r
  change Cell9_16.G9_16 s r = bankG 9 s r
  unfold Cell9_16.G9_16 guardOf bankG
  rw [Cell9_16.gBankQ9_eq]

theorem rootCostV_9_16 : Columns.RootCostV 0 ⟨8, by decide⟩ :=
  rootCostV_of_quota 0 ⟨8, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell9_16.quota9_16 quota9_16_ok rfl G9_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota10_16_ok : checkQuotaTable 16 10 Cell10_16.quota10_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G10_16_bankG : productGuard 0 ⟨9, by decide⟩ = bankG 10 := by
  funext s r
  change Cell10_16.G10_16 s r = bankG 10 s r
  unfold Cell10_16.G10_16 guardOf bankG
  rw [Cell10_16.gBankQ10_eq]

theorem rootCostV_10_16 : Columns.RootCostV 0 ⟨9, by decide⟩ :=
  rootCostV_of_quota 0 ⟨9, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell10_16.quota10_16 quota10_16_ok rfl G10_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota11_16_ok : checkQuotaTable 16 11 Cell11_16.quota11_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G11_16_bankG : productGuard 0 ⟨10, by decide⟩ = bankG 11 := by
  funext s r
  change Cell11_16.G11_16 s r = bankG 11 s r
  unfold Cell11_16.G11_16 guardOf bankG
  rw [Cell11_16.gBankQ11_eq]

theorem rootCostV_11_16 : Columns.RootCostV 0 ⟨10, by decide⟩ :=
  rootCostV_of_quota 0 ⟨10, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell11_16.quota11_16 quota11_16_ok rfl G11_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota12_16_ok : checkQuotaTable 16 12 Cell12_16.quota12_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G12_16_bankG : productGuard 0 ⟨11, by decide⟩ = bankG 12 := by
  funext s r
  change Cell12_16.G12_16 s r = bankG 12 s r
  unfold Cell12_16.G12_16 guardOf bankG
  rw [Cell12_16.gBankQ12_eq]

theorem rootCostV_12_16 : Columns.RootCostV 0 ⟨11, by decide⟩ :=
  rootCostV_of_quota 0 ⟨11, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell12_16.quota12_16 quota12_16_ok rfl G12_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota13_16_ok : checkQuotaTable 16 13 Cell13_16.quota13_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G13_16_bankG : productGuard 0 ⟨12, by decide⟩ = bankG 13 := by
  funext s r
  change Cell13_16.G13_16 s r = bankG 13 s r
  unfold Cell13_16.G13_16 guardOf bankG
  rw [Cell13_16.gBankQ13_eq]

theorem rootCostV_13_16 : Columns.RootCostV 0 ⟨12, by decide⟩ :=
  rootCostV_of_quota 0 ⟨12, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell13_16.quota13_16 quota13_16_ok rfl G13_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota14_16_ok : checkQuotaTable 16 14 Cell14_16.quota14_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G14_16_bankG : productGuard 0 ⟨13, by decide⟩ = bankG 14 := by
  funext s r
  change Cell14_16.G14_16 s r = bankG 14 s r
  unfold Cell14_16.G14_16 guardOf bankG
  rw [Cell14_16.gBankQ14_eq]

theorem rootCostV_14_16 : Columns.RootCostV 0 ⟨13, by decide⟩ :=
  rootCostV_of_quota 0 ⟨13, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell14_16.quota14_16 quota14_16_ok rfl G14_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota15_16_ok : checkQuotaTable 16 15 Cell15_16.quota15_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G15_16_bankG : productGuard 0 ⟨14, by decide⟩ = bankG 15 := by
  funext s r
  change Cell15_16.G15_16 s r = bankG 15 s r
  unfold Cell15_16.G15_16 guardOf bankG
  rw [Cell15_16.gBankQ15_eq]

theorem rootCostV_15_16 : Columns.RootCostV 0 ⟨14, by decide⟩ :=
  rootCostV_of_quota 0 ⟨14, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell15_16.quota15_16 quota15_16_ok rfl G15_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota16_16_ok : checkQuotaTable 16 16 Cell16_16.quota16_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G16_16_bankG : productGuard 0 ⟨15, by decide⟩ = bankG 16 := by
  funext s r
  change Cell16_16.G16_16 s r = bankG 16 s r
  unfold Cell16_16.G16_16 guardOf bankG
  rw [Cell16_16.gBankQ16_eq]

theorem rootCostV_16_16 : Columns.RootCostV 0 ⟨15, by decide⟩ :=
  rootCostV_of_quota 0 ⟨15, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell16_16.quota16_16 quota16_16_ok rfl G16_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota17_16_ok : checkQuotaTable 16 17 Cell17_16.quota17_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G17_16_bankG : productGuard 0 ⟨16, by decide⟩ = bankG 17 := by
  funext s r
  change Cell17_16.G17_16 s r = bankG 17 s r
  unfold Cell17_16.G17_16 guardOf bankG
  rw [Cell17_16.gBankQ17_eq]

theorem rootCostV_17_16 : Columns.RootCostV 0 ⟨16, by decide⟩ :=
  rootCostV_of_quota 0 ⟨16, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell17_16.quota17_16 quota17_16_ok rfl G17_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota18_16_ok : checkQuotaTable 16 18 Cell18_16.quota18_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G18_16_bankG : productGuard 0 ⟨17, by decide⟩ = bankG 18 := by
  funext s r
  change Cell18_16.G18_16 s r = bankG 18 s r
  unfold Cell18_16.G18_16 guardOf bankG
  rw [Cell18_16.gBankQ18_eq]

theorem rootCostV_18_16 : Columns.RootCostV 0 ⟨17, by decide⟩ :=
  rootCostV_of_quota 0 ⟨17, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell18_16.quota18_16 quota18_16_ok rfl G18_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota19_16_ok : checkQuotaTable 16 19 Cell19_16.quota19_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G19_16_bankG : productGuard 0 ⟨18, by decide⟩ = bankG 19 := by
  funext s r
  change Cell19_16.G19_16 s r = bankG 19 s r
  unfold Cell19_16.G19_16 guardOf bankG
  rw [Cell19_16.gBankQ19_eq]

theorem rootCostV_19_16 : Columns.RootCostV 0 ⟨18, by decide⟩ :=
  rootCostV_of_quota 0 ⟨18, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell19_16.quota19_16 quota19_16_ok rfl G19_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota20_16_ok : checkQuotaTable 16 20 Cell20_16.quota20_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G20_16_bankG : productGuard 0 ⟨19, by decide⟩ = bankG 20 := by
  funext s r
  change Cell20_16.G20_16 s r = bankG 20 s r
  unfold Cell20_16.G20_16 guardOf bankG
  rw [Cell20_16.gBankQ20_eq]

theorem rootCostV_20_16 : Columns.RootCostV 0 ⟨19, by decide⟩ :=
  rootCostV_of_quota 0 ⟨19, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell20_16.quota20_16 quota20_16_ok rfl G20_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota21_16_ok : checkQuotaTable 16 21 Cell21_16.quota21_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G21_16_bankG : productGuard 0 ⟨20, by decide⟩ = bankG 21 := by
  funext s r
  change Cell21_16.G21_16 s r = bankG 21 s r
  unfold Cell21_16.G21_16 guardOf bankG
  rw [Cell21_16.gBankQ21_eq]

theorem rootCostV_21_16 : Columns.RootCostV 0 ⟨20, by decide⟩ :=
  rootCostV_of_quota 0 ⟨20, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell21_16.quota21_16 quota21_16_ok rfl G21_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota22_16_ok : checkQuotaTable 16 22 Cell22_16.quota22_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G22_16_bankG : productGuard 0 ⟨21, by decide⟩ = bankG 22 := by
  funext s r
  change Cell22_16.G22_16 s r = bankG 22 s r
  unfold Cell22_16.G22_16 guardOf bankG
  rw [Cell22_16.gBankQ22_eq]

theorem rootCostV_22_16 : Columns.RootCostV 0 ⟨21, by decide⟩ :=
  rootCostV_of_quota 0 ⟨21, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell22_16.quota22_16 quota22_16_ok rfl G22_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota23_16_ok : checkQuotaTable 16 23 Cell23_16.quota23_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G23_16_bankG : productGuard 0 ⟨22, by decide⟩ = bankG 23 := by
  funext s r
  change Cell23_16.G23_16 s r = bankG 23 s r
  unfold Cell23_16.G23_16 guardOf bankG
  rw [Cell23_16.gBankQ23_eq]

theorem rootCostV_23_16 : Columns.RootCostV 0 ⟨22, by decide⟩ :=
  rootCostV_of_quota 0 ⟨22, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell23_16.quota23_16 quota23_16_ok rfl G23_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota24_16_ok : checkQuotaTable 16 24 Cell24_16.quota24_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G24_16_bankG : productGuard 0 ⟨23, by decide⟩ = bankG 24 := by
  funext s r
  change Cell24_16.G24_16 s r = bankG 24 s r
  unfold Cell24_16.G24_16 guardOf bankG
  rw [Cell24_16.gBankQ24_eq]

theorem rootCostV_24_16 : Columns.RootCostV 0 ⟨23, by decide⟩ :=
  rootCostV_of_quota 0 ⟨23, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell24_16.quota24_16 quota24_16_ok rfl G24_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota25_16_ok : checkQuotaTable 16 25 Cell25_16.quota25_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G25_16_bankG : productGuard 0 ⟨24, by decide⟩ = bankG 25 := by
  funext s r
  change Cell25_16.G25_16 s r = bankG 25 s r
  unfold Cell25_16.G25_16 guardOf bankG
  rw [Cell25_16.gBankQ25_eq]

theorem rootCostV_25_16 : Columns.RootCostV 0 ⟨24, by decide⟩ :=
  rootCostV_of_quota 0 ⟨24, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell25_16.quota25_16 quota25_16_ok rfl G25_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota26_16_ok : checkQuotaTable 16 26 Cell26_16.quota26_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G26_16_bankG : productGuard 0 ⟨25, by decide⟩ = bankG 26 := by
  funext s r
  change Cell26_16.G26_16 s r = bankG 26 s r
  unfold Cell26_16.G26_16 guardOf bankG
  rw [Cell26_16.gBankQ26_eq]

theorem rootCostV_26_16 : Columns.RootCostV 0 ⟨25, by decide⟩ :=
  rootCostV_of_quota 0 ⟨25, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell26_16.quota26_16 quota26_16_ok rfl G26_16_bankG

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem quota27_16_ok : checkQuotaTable 16 27 Cell27_16.quota27_16 = true := by decide +kernel

omit [Fact (RankStepHoldsNarrow sharedEBank)] in
theorem G27_16_bankG : productGuard 0 ⟨26, by decide⟩ = bankG 27 := by
  funext s r
  change Cell27_16.G27_16 s r = bankG 27 s r
  unfold Cell27_16.G27_16 guardOf bankG
  rw [Cell27_16.gBankQ27_eq]

theorem rootCostV_27_16 : Columns.RootCostV 0 ⟨26, by decide⟩ :=
  rootCostV_of_quota 0 ⟨26, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell27_16.quota27_16 quota27_16_ok rfl G27_16_bankG

#print axioms quota7_16_ok
#print axioms G7_16_bankG
#print axioms rootCostV_7_16
#print axioms quota8_16_ok
#print axioms G8_16_bankG
#print axioms rootCostV_8_16
#print axioms quota9_16_ok
#print axioms G9_16_bankG
#print axioms rootCostV_9_16
#print axioms quota10_16_ok
#print axioms G10_16_bankG
#print axioms rootCostV_10_16
#print axioms quota11_16_ok
#print axioms G11_16_bankG
#print axioms rootCostV_11_16
#print axioms quota12_16_ok
#print axioms G12_16_bankG
#print axioms rootCostV_12_16
#print axioms quota13_16_ok
#print axioms G13_16_bankG
#print axioms rootCostV_13_16
#print axioms quota14_16_ok
#print axioms G14_16_bankG
#print axioms rootCostV_14_16
#print axioms quota15_16_ok
#print axioms G15_16_bankG
#print axioms rootCostV_15_16
#print axioms quota16_16_ok
#print axioms G16_16_bankG
#print axioms rootCostV_16_16
#print axioms quota17_16_ok
#print axioms G17_16_bankG
#print axioms rootCostV_17_16
#print axioms quota18_16_ok
#print axioms G18_16_bankG
#print axioms rootCostV_18_16
#print axioms quota19_16_ok
#print axioms G19_16_bankG
#print axioms rootCostV_19_16
#print axioms quota20_16_ok
#print axioms G20_16_bankG
#print axioms rootCostV_20_16
#print axioms quota21_16_ok
#print axioms G21_16_bankG
#print axioms rootCostV_21_16
#print axioms quota22_16_ok
#print axioms G22_16_bankG
#print axioms rootCostV_22_16
#print axioms quota23_16_ok
#print axioms G23_16_bankG
#print axioms rootCostV_23_16
#print axioms quota24_16_ok
#print axioms G24_16_bankG
#print axioms rootCostV_24_16
#print axioms quota25_16_ok
#print axioms G25_16_bankG
#print axioms rootCostV_25_16
#print axioms quota26_16_ok
#print axioms G26_16_bankG
#print axioms rootCostV_26_16
#print axioms quota27_16_ok
#print axioms G27_16_bankG
#print axioms rootCostV_27_16

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product
