import ShrinkMetaBank2752
import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12_16.MetaProbe

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ12
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-- Contract leaf function of block `7`. -/
private abbrev cLeaf_7 : ℕ → ℕ × ℕ := contractLeaf 12 16 9 15 7 stateBankCell sharedEBank panelOnes panelMask bank8_12_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 13 0 1
private abbrev cN_7 (i : ℕ) : PairBank := cBank_7.nav 6 i
private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 7 i 64


private theorem cSub_eq_7_0 : cN_7 0 = cE_7 0 := by decide +kernel
private theorem cSub_eq_7_1 : cN_7 1 = cE_7 1 := by decide +kernel
private theorem cSub_eq_7_2 : cN_7 2 = cE_7 2 := by decide +kernel
private theorem cSub_eq_7_3 : cN_7 3 = cE_7 3 := by decide +kernel
private theorem cSub_eq_7_4 : cN_7 4 = cE_7 4 := by decide +kernel
private theorem cSub_eq_7_5 : cN_7 5 = cE_7 5 := by decide +kernel
private theorem cSub_eq_7_6 : cN_7 6 = cE_7 6 := by decide +kernel
private theorem cSub_eq_7_7 : cN_7 7 = cE_7 7 := by decide +kernel
private theorem cSub_eq_7_8 : cN_7 8 = cE_7 8 := by decide +kernel
private theorem cSub_eq_7_9 : cN_7 9 = cE_7 9 := by decide +kernel
private theorem cSub_eq_7_10 : cN_7 10 = cE_7 10 := by decide +kernel
private theorem cSub_eq_7_11 : cN_7 11 = cE_7 11 := by decide +kernel
private theorem cSub_eq_7_12 : cN_7 12 = cE_7 12 := by decide +kernel
private theorem cSub_eq_7_13 : cN_7 13 = cE_7 13 := by decide +kernel
private theorem cSub_eq_7_14 : cN_7 14 = cE_7 14 := by decide +kernel
private theorem cSub_eq_7_15 : cN_7 15 = cE_7 15 := by decide +kernel
private theorem cSub_eq_7_16 : cN_7 16 = cE_7 16 := by decide +kernel
private theorem cSub_eq_7_17 : cN_7 17 = cE_7 17 := by decide +kernel
private theorem cSub_eq_7_18 : cN_7 18 = cE_7 18 := by decide +kernel
private theorem cSub_eq_7_19 : cN_7 19 = cE_7 19 := by decide +kernel
private theorem cSub_eq_7_20 : cN_7 20 = cE_7 20 := by decide +kernel
private theorem cSub_eq_7_21 : cN_7 21 = cE_7 21 := by decide +kernel
private theorem cSub_eq_7_22 : cN_7 22 = cE_7 22 := by decide +kernel
private theorem cSub_eq_7_23 : cN_7 23 = cE_7 23 := by decide +kernel
private theorem cSub_eq_7_24 : cN_7 24 = cE_7 24 := by decide +kernel
private theorem cSub_eq_7_25 : cN_7 25 = cE_7 25 := by decide +kernel
private theorem cSub_eq_7_26 : cN_7 26 = cE_7 26 := by decide +kernel
private theorem cSub_eq_7_27 : cN_7 27 = cE_7 27 := by decide +kernel
private theorem cSub_eq_7_28 : cN_7 28 = cE_7 28 := by decide +kernel
private theorem cSub_eq_7_29 : cN_7 29 = cE_7 29 := by decide +kernel
private theorem cSub_eq_7_30 : cN_7 30 = cE_7 30 := by decide +kernel
private theorem cSub_eq_7_31 : cN_7 31 = cE_7 31 := by decide +kernel
private theorem cSub_eq_7_32 : cN_7 32 = cE_7 32 := by decide +kernel
private theorem cSub_eq_7_33 : cN_7 33 = cE_7 33 := by decide +kernel
private theorem cSub_eq_7_34 : cN_7 34 = cE_7 34 := by decide +kernel
private theorem cSub_eq_7_35 : cN_7 35 = cE_7 35 := by decide +kernel
private theorem cSub_eq_7_36 : cN_7 36 = cE_7 36 := by decide +kernel
private theorem cSub_eq_7_37 : cN_7 37 = cE_7 37 := by decide +kernel
private theorem cSub_eq_7_38 : cN_7 38 = cE_7 38 := by decide +kernel
private theorem cSub_eq_7_39 : cN_7 39 = cE_7 39 := by decide +kernel
private theorem cSub_eq_7_40 : cN_7 40 = cE_7 40 := by decide +kernel
private theorem cSub_eq_7_41 : cN_7 41 = cE_7 41 := by decide +kernel
private theorem cSub_eq_7_42 : cN_7 42 = cE_7 42 := by decide +kernel
private theorem cSub_eq_7_43 : cN_7 43 = cE_7 43 := by decide +kernel
private theorem cSub_eq_7_44 : cN_7 44 = cE_7 44 := by decide +kernel
private theorem cSub_eq_7_45 : cN_7 45 = cE_7 45 := by decide +kernel
private theorem cSub_eq_7_46 : cN_7 46 = cE_7 46 := by decide +kernel
private theorem cSub_eq_7_47 : cN_7 47 = cE_7 47 := by decide +kernel
private theorem cSub_eq_7_48 : cN_7 48 = cE_7 48 := by decide +kernel
private theorem cSub_eq_7_49 : cN_7 49 = cE_7 49 := by decide +kernel
private theorem cSub_eq_7_50 : cN_7 50 = cE_7 50 := by decide +kernel
private theorem cSub_eq_7_51 : cN_7 51 = cE_7 51 := by decide +kernel
private theorem cSub_eq_7_52 : cN_7 52 = cE_7 52 := by decide +kernel
private theorem cSub_eq_7_53 : cN_7 53 = cE_7 53 := by decide +kernel
private theorem cSub_eq_7_54 : cN_7 54 = cE_7 54 := by decide +kernel
private theorem cSub_eq_7_55 : cN_7 55 = cE_7 55 := by decide +kernel
private theorem cSub_eq_7_56 : cN_7 56 = cE_7 56 := by decide +kernel
private theorem cSub_eq_7_57 : cN_7 57 = cE_7 57 := by decide +kernel
private theorem cSub_eq_7_58 : cN_7 58 = cE_7 58 := by decide +kernel
private theorem cSub_eq_7_59 : cN_7 59 = cE_7 59 := by decide +kernel
private theorem cSub_eq_7_60 : cN_7 60 = cE_7 60 := by decide +kernel
private theorem cSub_eq_7_61 : cN_7 61 = cE_7 61 := by decide +kernel
private theorem cSub_eq_7_62 : cN_7 62 = cE_7 62 := by decide +kernel
private theorem cSub_eq_7_63 : cN_7 63 = cE_7 63 := by decide +kernel


private theorem cBank_7_eq : cBank_7 =
    buildContractBank 12 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_12_16 :=
  PairBank.eq_build_of_navOK cLeaf_7 7 6 64 cBank_7 rfl
    (by decide +kernel)
    ⟨cSub_eq_7_0, cSub_eq_7_1, cSub_eq_7_2, cSub_eq_7_3, cSub_eq_7_4, cSub_eq_7_5, cSub_eq_7_6, cSub_eq_7_7, cSub_eq_7_8, cSub_eq_7_9, cSub_eq_7_10, cSub_eq_7_11, cSub_eq_7_12, cSub_eq_7_13, cSub_eq_7_14, cSub_eq_7_15, cSub_eq_7_16, cSub_eq_7_17, cSub_eq_7_18, cSub_eq_7_19, cSub_eq_7_20, cSub_eq_7_21, cSub_eq_7_22, cSub_eq_7_23, cSub_eq_7_24, cSub_eq_7_25, cSub_eq_7_26, cSub_eq_7_27, cSub_eq_7_28, cSub_eq_7_29, cSub_eq_7_30, cSub_eq_7_31, cSub_eq_7_32, cSub_eq_7_33, cSub_eq_7_34, cSub_eq_7_35, cSub_eq_7_36, cSub_eq_7_37, cSub_eq_7_38, cSub_eq_7_39, cSub_eq_7_40, cSub_eq_7_41, cSub_eq_7_42, cSub_eq_7_43, cSub_eq_7_44, cSub_eq_7_45, cSub_eq_7_46, cSub_eq_7_47, cSub_eq_7_48, cSub_eq_7_49, cSub_eq_7_50, cSub_eq_7_51, cSub_eq_7_52, cSub_eq_7_53, cSub_eq_7_54, cSub_eq_7_55, cSub_eq_7_56, cSub_eq_7_57, cSub_eq_7_58, cSub_eq_7_59, cSub_eq_7_60, cSub_eq_7_61, cSub_eq_7_62, cSub_eq_7_63, trivial⟩

private theorem cMeta_ok_7 : checkRange 0 6006 (checkContractMeta 12 16 9 7 stateBankCell sharedEBank) = true :=
  shared_metadata 12 16 7 stateBankCell 0 6006 (by decide)
private abbrev PF7 : ℕ → Bool := (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 7 cBank_7 bank7_12_16)
private abbrev SF7 (a b : ℕ) : Prop := checkRange a b PF7 = true
private theorem sF7_0 : SF7 0 64 := by decide +kernel
private theorem sF7_1 : SF7 64 128 := by decide +kernel
private theorem sF7_2 : SF7 128 192 := by decide +kernel
private theorem sF7_3 : SF7 192 256 := by decide +kernel
private theorem sF7_4 : SF7 256 320 := by decide +kernel
private theorem sF7_5 : SF7 320 384 := by decide +kernel
private theorem sF7_6 : SF7 384 448 := by decide +kernel
private theorem sF7_7 : SF7 448 512 := by decide +kernel
private theorem sF7_8 : SF7 512 576 := by decide +kernel
private theorem sF7_9 : SF7 576 640 := by decide +kernel
private theorem sF7_10 : SF7 640 704 := by decide +kernel
private theorem sF7_11 : SF7 704 768 := by decide +kernel
private theorem sF7_12 : SF7 768 832 := by decide +kernel
private theorem sF7_13 : SF7 832 896 := by decide +kernel
private theorem sF7_14 : SF7 896 960 := by decide +kernel
private theorem sF7_15 : SF7 960 1024 := by decide +kernel
private theorem sF7_16 : SF7 1024 1088 := by decide +kernel
private theorem sF7_17 : SF7 1088 1152 := by decide +kernel
private theorem sF7_18 : SF7 1152 1216 := by decide +kernel
private theorem sF7_19 : SF7 1216 1280 := by decide +kernel
private theorem sF7_20 : SF7 1280 1344 := by decide +kernel
private theorem sF7_21 : SF7 1344 1408 := by decide +kernel
private theorem sF7_22 : SF7 1408 1472 := by decide +kernel
private theorem sF7_23 : SF7 1472 1536 := by decide +kernel
private theorem sF7_24 : SF7 1536 1600 := by decide +kernel
private theorem sF7_25 : SF7 1600 1664 := by decide +kernel
private theorem sF7_26 : SF7 1664 1728 := by decide +kernel
private theorem sF7_27 : SF7 1728 1792 := by decide +kernel
private theorem sF7_28 : SF7 1792 1856 := by decide +kernel
private theorem sF7_29 : SF7 1856 1920 := by decide +kernel
private theorem sF7_30 : SF7 1920 1984 := by decide +kernel
private theorem sF7_31 : SF7 1984 2002 := by decide +kernel
private theorem step_fast_7 : checkRange 0 2002 (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 7 cBank_7 bank7_12_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
    ⟨sF7_0, sF7_1, sF7_2, sF7_3, sF7_4, sF7_5, sF7_6, sF7_7, sF7_8, sF7_9, sF7_10, sF7_11, sF7_12, sF7_13, sF7_14, sF7_15, sF7_16, sF7_17, sF7_18, sF7_19, sF7_20, sF7_21, sF7_22, sF7_23, sF7_24, sF7_25, sF7_26, sF7_27, sF7_28, sF7_29, sF7_30, sF7_31, trivial⟩

theorem step_block_7 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 7 bank7_12_16 bank8_12_16) = true :=
  checkStepFast_to_checkStep 12 16 9 15 rad12_16 quota12_16 stateBankCell sharedEBank 7 cBank_7 bank7_12_16 bank8_12_16 checkRankInv9_ok cBank_7_eq cMeta_ok_7 step_fast_7

#print axioms step_block_7
end Uniform2754.ChainDetailed.Product.Cell12_16.MetaProbe
