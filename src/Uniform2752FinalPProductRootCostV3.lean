import Uniform2752FinalPProductRootCostV1

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `Columns.RootCostV 1 i` for the width-32 Product cells q = 9..26.
Statement first. For each cell `(q, 32)` here, `quota{q}_32_ok : checkQuotaTable 32 q quota{q}_32 = true`
(kernel check), `G{q}_32_bankG : productGuard 1 ⟨q - 1, _⟩ = bankG q`, and
`rootCostV_{q}_32 : Columns.RootCostV 1 ⟨q - 1, _⟩`, under the named input
`[Fact (RankStepHolds sharedEBank)]`, from `StepsR.rootCostV_of_quota`. -/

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

variable [Fact (RankStepHolds sharedEBank)]

omit [Fact (RankStepHolds sharedEBank)] in









theorem quota12_32_ok : checkQuotaTable 32 12 Cell12_32.quota12_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G12_32_bankG : productGuard 1 ⟨11, by decide⟩ = bankG 12 := by
  funext s r
  change Cell12_32.G12_32 s r = bankG 12 s r
  unfold Cell12_32.G12_32 guardOf bankG
  rw [Cell12_32.gBankQ12_eq]

theorem rootCostV_12_32 : Columns.RootCostV 1 ⟨11, by decide⟩ :=
  rootCostV_of_quota 1 ⟨11, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell12_32.quota12_32 quota12_32_ok rfl G12_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota13_32_ok : checkQuotaTable 32 13 Cell13_32.quota13_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G13_32_bankG : productGuard 1 ⟨12, by decide⟩ = bankG 13 := by
  funext s r
  change Cell13_32.G13_32 s r = bankG 13 s r
  unfold Cell13_32.G13_32 guardOf bankG
  rw [Cell13_32.gBankQ13_eq]

theorem rootCostV_13_32 : Columns.RootCostV 1 ⟨12, by decide⟩ :=
  rootCostV_of_quota 1 ⟨12, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell13_32.quota13_32 quota13_32_ok rfl G13_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota14_32_ok : checkQuotaTable 32 14 Cell14_32.quota14_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G14_32_bankG : productGuard 1 ⟨13, by decide⟩ = bankG 14 := by
  funext s r
  change Cell14_32.G14_32 s r = bankG 14 s r
  unfold Cell14_32.G14_32 guardOf bankG
  rw [Cell14_32.gBankQ14_eq]

theorem rootCostV_14_32 : Columns.RootCostV 1 ⟨13, by decide⟩ :=
  rootCostV_of_quota 1 ⟨13, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell14_32.quota14_32 quota14_32_ok rfl G14_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota15_32_ok : checkQuotaTable 32 15 Cell15_32.quota15_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G15_32_bankG : productGuard 1 ⟨14, by decide⟩ = bankG 15 := by
  funext s r
  change Cell15_32.G15_32 s r = bankG 15 s r
  unfold Cell15_32.G15_32 guardOf bankG
  rw [Cell15_32.gBankQ15_eq]

theorem rootCostV_15_32 : Columns.RootCostV 1 ⟨14, by decide⟩ :=
  rootCostV_of_quota 1 ⟨14, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell15_32.quota15_32 quota15_32_ok rfl G15_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota16_32_ok : checkQuotaTable 32 16 Cell16_32.quota16_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G16_32_bankG : productGuard 1 ⟨15, by decide⟩ = bankG 16 := by
  funext s r
  change Cell16_32.G16_32 s r = bankG 16 s r
  unfold Cell16_32.G16_32 guardOf bankG
  rw [Cell16_32.gBankQ16_eq]

theorem rootCostV_16_32 : Columns.RootCostV 1 ⟨15, by decide⟩ :=
  rootCostV_of_quota 1 ⟨15, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell16_32.quota16_32 quota16_32_ok rfl G16_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota17_32_ok : checkQuotaTable 32 17 Cell17_32.quota17_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G17_32_bankG : productGuard 1 ⟨16, by decide⟩ = bankG 17 := by
  funext s r
  change Cell17_32.G17_32 s r = bankG 17 s r
  unfold Cell17_32.G17_32 guardOf bankG
  rw [Cell17_32.gBankQ17_eq]

theorem rootCostV_17_32 : Columns.RootCostV 1 ⟨16, by decide⟩ :=
  rootCostV_of_quota 1 ⟨16, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell17_32.quota17_32 quota17_32_ok rfl G17_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota18_32_ok : checkQuotaTable 32 18 Cell18_32.quota18_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G18_32_bankG : productGuard 1 ⟨17, by decide⟩ = bankG 18 := by
  funext s r
  change Cell18_32.G18_32 s r = bankG 18 s r
  unfold Cell18_32.G18_32 guardOf bankG
  rw [Cell18_32.gBankQ18_eq]

theorem rootCostV_18_32 : Columns.RootCostV 1 ⟨17, by decide⟩ :=
  rootCostV_of_quota 1 ⟨17, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell18_32.quota18_32 quota18_32_ok rfl G18_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota19_32_ok : checkQuotaTable 32 19 Cell19_32.quota19_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G19_32_bankG : productGuard 1 ⟨18, by decide⟩ = bankG 19 := by
  funext s r
  change Cell19_32.G19_32 s r = bankG 19 s r
  unfold Cell19_32.G19_32 guardOf bankG
  rw [Cell19_32.gBankQ19_eq]

theorem rootCostV_19_32 : Columns.RootCostV 1 ⟨18, by decide⟩ :=
  rootCostV_of_quota 1 ⟨18, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell19_32.quota19_32 quota19_32_ok rfl G19_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota20_32_ok : checkQuotaTable 32 20 Cell20_32.quota20_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G20_32_bankG : productGuard 1 ⟨19, by decide⟩ = bankG 20 := by
  funext s r
  change Cell20_32.G20_32 s r = bankG 20 s r
  unfold Cell20_32.G20_32 guardOf bankG
  rw [Cell20_32.gBankQ20_eq]

theorem rootCostV_20_32 : Columns.RootCostV 1 ⟨19, by decide⟩ :=
  rootCostV_of_quota 1 ⟨19, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell20_32.quota20_32 quota20_32_ok rfl G20_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota21_32_ok : checkQuotaTable 32 21 Cell21_32.quota21_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G21_32_bankG : productGuard 1 ⟨20, by decide⟩ = bankG 21 := by
  funext s r
  change Cell21_32.G21_32 s r = bankG 21 s r
  unfold Cell21_32.G21_32 guardOf bankG
  rw [Cell21_32.gBankQ21_eq]

theorem rootCostV_21_32 : Columns.RootCostV 1 ⟨20, by decide⟩ :=
  rootCostV_of_quota 1 ⟨20, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell21_32.quota21_32 quota21_32_ok rfl G21_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota22_32_ok : checkQuotaTable 32 22 Cell22_32.quota22_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G22_32_bankG : productGuard 1 ⟨21, by decide⟩ = bankG 22 := by
  funext s r
  change Cell22_32.G22_32 s r = bankG 22 s r
  unfold Cell22_32.G22_32 guardOf bankG
  rw [Cell22_32.gBankQ22_eq]

theorem rootCostV_22_32 : Columns.RootCostV 1 ⟨21, by decide⟩ :=
  rootCostV_of_quota 1 ⟨21, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell22_32.quota22_32 quota22_32_ok rfl G22_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota23_32_ok : checkQuotaTable 32 23 Cell23_32.quota23_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G23_32_bankG : productGuard 1 ⟨22, by decide⟩ = bankG 23 := by
  funext s r
  change Cell23_32.G23_32 s r = bankG 23 s r
  unfold Cell23_32.G23_32 guardOf bankG
  rw [Cell23_32.gBankQ23_eq]

theorem rootCostV_23_32 : Columns.RootCostV 1 ⟨22, by decide⟩ :=
  rootCostV_of_quota 1 ⟨22, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell23_32.quota23_32 quota23_32_ok rfl G23_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota24_32_ok : checkQuotaTable 32 24 Cell24_32.quota24_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G24_32_bankG : productGuard 1 ⟨23, by decide⟩ = bankG 24 := by
  funext s r
  change Cell24_32.G24_32 s r = bankG 24 s r
  unfold Cell24_32.G24_32 guardOf bankG
  rw [Cell24_32.gBankQ24_eq]

theorem rootCostV_24_32 : Columns.RootCostV 1 ⟨23, by decide⟩ :=
  rootCostV_of_quota 1 ⟨23, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell24_32.quota24_32 quota24_32_ok rfl G24_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in
theorem quota25_32_ok : checkQuotaTable 32 25 Cell25_32.quota25_32 = true := by decide +kernel

omit [Fact (RankStepHolds sharedEBank)] in
theorem G25_32_bankG : productGuard 1 ⟨24, by decide⟩ = bankG 25 := by
  funext s r
  change Cell25_32.G25_32 s r = bankG 25 s r
  unfold Cell25_32.G25_32 guardOf bankG
  rw [Cell25_32.gBankQ25_eq]

theorem rootCostV_25_32 : Columns.RootCostV 1 ⟨24, by decide⟩ :=
  rootCostV_of_quota 1 ⟨24, by decide⟩
    ((not_mem_alignedCells_iff _ _).mpr (by unfold isProductCell; decide))
    Cell25_32.quota25_32 quota25_32_ok rfl G25_32_bankG

omit [Fact (RankStepHolds sharedEBank)] in



#print axioms quota12_32_ok
#print axioms G12_32_bankG
#print axioms rootCostV_12_32
#print axioms quota13_32_ok
#print axioms G13_32_bankG
#print axioms rootCostV_13_32
#print axioms quota14_32_ok
#print axioms G14_32_bankG
#print axioms rootCostV_14_32
#print axioms quota15_32_ok
#print axioms G15_32_bankG
#print axioms rootCostV_15_32
#print axioms quota16_32_ok
#print axioms G16_32_bankG
#print axioms rootCostV_16_32
#print axioms quota17_32_ok
#print axioms G17_32_bankG
#print axioms rootCostV_17_32
#print axioms quota18_32_ok
#print axioms G18_32_bankG
#print axioms rootCostV_18_32
#print axioms quota19_32_ok
#print axioms G19_32_bankG
#print axioms rootCostV_19_32
#print axioms quota20_32_ok
#print axioms G20_32_bankG
#print axioms rootCostV_20_32
#print axioms quota21_32_ok
#print axioms G21_32_bankG
#print axioms rootCostV_21_32
#print axioms quota22_32_ok
#print axioms G22_32_bankG
#print axioms rootCostV_22_32
#print axioms quota23_32_ok
#print axioms G23_32_bankG
#print axioms rootCostV_23_32
#print axioms quota24_32_ok
#print axioms G24_32_bankG
#print axioms rootCostV_24_32
#print axioms quota25_32_ok
#print axioms G25_32_bankG
#print axioms rootCostV_25_32

end StepsR
end
end Uniform2754.ChainDetailed.Product
