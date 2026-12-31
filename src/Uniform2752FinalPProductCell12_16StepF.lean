import Uniform2752FinalPProductCell12_16StepF1
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell12_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private theorem cSub_eq_10_32 : cN_10 32 = cE_10 32 := by decide +kernel
private theorem cSub_eq_10_33 : cN_10 33 = cE_10 33 := by decide +kernel
private theorem cSub_eq_10_34 : cN_10 34 = cE_10 34 := by decide +kernel
private theorem cSub_eq_10_35 : cN_10 35 = cE_10 35 := by decide +kernel
private theorem cSub_eq_10_36 : cN_10 36 = cE_10 36 := by decide +kernel
private theorem cSub_eq_10_37 : cN_10 37 = cE_10 37 := by decide +kernel
private theorem cSub_eq_10_38 : cN_10 38 = cE_10 38 := by decide +kernel
private theorem cSub_eq_10_39 : cN_10 39 = cE_10 39 := by decide +kernel
private theorem cSub_eq_10_40 : cN_10 40 = cE_10 40 := by decide +kernel
private theorem cSub_eq_10_41 : cN_10 41 = cE_10 41 := by decide +kernel
private theorem cSub_eq_10_42 : cN_10 42 = cE_10 42 := by decide +kernel
private theorem cSub_eq_10_43 : cN_10 43 = cE_10 43 := by decide +kernel
private theorem cSub_eq_10_44 : cN_10 44 = cE_10 44 := by decide +kernel
private theorem cSub_eq_10_45 : cN_10 45 = cE_10 45 := by decide +kernel
private theorem cSub_eq_10_46 : cN_10 46 = cE_10 46 := by decide +kernel
private theorem cSub_eq_10_47 : cN_10 47 = cE_10 47 := by decide +kernel
private theorem cSub_eq_10_48 : cN_10 48 = cE_10 48 := by decide +kernel
private theorem cSub_eq_10_49 : cN_10 49 = cE_10 49 := by decide +kernel
private theorem cSub_eq_10_50 : cN_10 50 = cE_10 50 := by decide +kernel
private theorem cSub_eq_10_51 : cN_10 51 = cE_10 51 := by decide +kernel
private theorem cSub_eq_10_52 : cN_10 52 = cE_10 52 := by decide +kernel
private theorem cSub_eq_10_53 : cN_10 53 = cE_10 53 := by decide +kernel
private theorem cSub_eq_10_54 : cN_10 54 = cE_10 54 := by decide +kernel
private theorem cSub_eq_10_55 : cN_10 55 = cE_10 55 := by decide +kernel
private theorem cSub_eq_10_56 : cN_10 56 = cE_10 56 := by decide +kernel
private theorem cSub_eq_10_57 : cN_10 57 = cE_10 57 := by decide +kernel
private theorem cSub_eq_10_58 : cN_10 58 = cE_10 58 := by decide +kernel
private theorem cSub_eq_10_59 : cN_10 59 = cE_10 59 := by decide +kernel
private theorem cSub_eq_10_60 : cN_10 60 = cE_10 60 := by decide +kernel
private theorem cSub_eq_10_61 : cN_10 61 = cE_10 61 := by decide +kernel
private theorem cSub_eq_10_62 : cN_10 62 = cE_10 62 := by decide +kernel
private theorem cSub_eq_10_63 : cN_10 63 = cE_10 63 := by decide +kernel
private theorem cBank_10_eq : cBank_10 =
  buildContractBank 12 16 9 15 10 stateBankCell sharedEBank
   panelOnes panelMask bank11_12_16 :=
 PairBank.eq_build_of_navOK cLeaf_10 7 6 64 cBank_10 rfl
  (by decide +kernel)
  ⟨cSub_eq_10_0, cSub_eq_10_1, cSub_eq_10_2, cSub_eq_10_3, cSub_eq_10_4, cSub_eq_10_5, cSub_eq_10_6, cSub_eq_10_7, cSub_eq_10_8, cSub_eq_10_9, cSub_eq_10_10, cSub_eq_10_11, cSub_eq_10_12, cSub_eq_10_13, cSub_eq_10_14, cSub_eq_10_15, cSub_eq_10_16, cSub_eq_10_17, cSub_eq_10_18, cSub_eq_10_19, cSub_eq_10_20, cSub_eq_10_21, cSub_eq_10_22, cSub_eq_10_23, cSub_eq_10_24, cSub_eq_10_25, cSub_eq_10_26, cSub_eq_10_27, cSub_eq_10_28, cSub_eq_10_29, cSub_eq_10_30, cSub_eq_10_31, cSub_eq_10_32, cSub_eq_10_33, cSub_eq_10_34, cSub_eq_10_35, cSub_eq_10_36, cSub_eq_10_37, cSub_eq_10_38, cSub_eq_10_39, cSub_eq_10_40, cSub_eq_10_41, cSub_eq_10_42, cSub_eq_10_43, cSub_eq_10_44, cSub_eq_10_45, cSub_eq_10_46, cSub_eq_10_47, cSub_eq_10_48, cSub_eq_10_49, cSub_eq_10_50, cSub_eq_10_51, cSub_eq_10_52, cSub_eq_10_53, cSub_eq_10_54, cSub_eq_10_55, cSub_eq_10_56, cSub_eq_10_57, cSub_eq_10_58, cSub_eq_10_59, cSub_eq_10_60, cSub_eq_10_61, cSub_eq_10_62, cSub_eq_10_63, trivial⟩
private theorem cMeta_ok_10 : checkRange 0 6006 (checkContractMeta 12 16 9 10 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF10 : ℕ → Bool := (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 10 cBank_10 bank10_12_16)
private abbrev SF10 (a b : ℕ) : Prop := checkRange a b PF10 = true
private theorem sF10_0 : SF10 0 64 := by decide +kernel
private theorem sF10_1 : SF10 64 128 := by decide +kernel
private theorem sF10_2 : SF10 128 192 := by decide +kernel
private theorem sF10_3 : SF10 192 256 := by decide +kernel
private theorem sF10_4 : SF10 256 320 := by decide +kernel
private theorem sF10_5 : SF10 320 384 := by decide +kernel
private theorem sF10_6 : SF10 384 448 := by decide +kernel
private theorem sF10_7 : SF10 448 512 := by decide +kernel
private theorem sF10_8 : SF10 512 576 := by decide +kernel
private theorem sF10_9 : SF10 576 640 := by decide +kernel
private theorem sF10_10 : SF10 640 704 := by decide +kernel
private theorem sF10_11 : SF10 704 768 := by decide +kernel
private theorem sF10_12 : SF10 768 832 := by decide +kernel
private theorem sF10_13 : SF10 832 896 := by decide +kernel
private theorem sF10_14 : SF10 896 960 := by decide +kernel
private theorem sF10_15 : SF10 960 1024 := by decide +kernel
private theorem sF10_16 : SF10 1024 1088 := by decide +kernel
private theorem sF10_17 : SF10 1088 1152 := by decide +kernel
private theorem sF10_18 : SF10 1152 1216 := by decide +kernel
private theorem sF10_19 : SF10 1216 1280 := by decide +kernel
private theorem sF10_20 : SF10 1280 1344 := by decide +kernel
private theorem sF10_21 : SF10 1344 1408 := by decide +kernel
private theorem sF10_22 : SF10 1408 1472 := by decide +kernel
private theorem sF10_23 : SF10 1472 1536 := by decide +kernel
private theorem sF10_24 : SF10 1536 1600 := by decide +kernel
private theorem sF10_25 : SF10 1600 1664 := by decide +kernel
private theorem sF10_26 : SF10 1664 1728 := by decide +kernel
private theorem sF10_27 : SF10 1728 1792 := by decide +kernel
private theorem sF10_28 : SF10 1792 1856 := by decide +kernel
private theorem sF10_29 : SF10 1856 1920 := by decide +kernel
private theorem sF10_30 : SF10 1920 1984 := by decide +kernel
private theorem sF10_31 : SF10 1984 2002 := by decide +kernel
private theorem step_fast_10 : checkRange 0 2002 (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 10 cBank_10 bank10_12_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF10_0, sF10_1, sF10_2, sF10_3, sF10_4, sF10_5, sF10_6, sF10_7, sF10_8, sF10_9, sF10_10, sF10_11, sF10_12, sF10_13, sF10_14, sF10_15, sF10_16, sF10_17, sF10_18, sF10_19, sF10_20, sF10_21, sF10_22, sF10_23, sF10_24, sF10_25, sF10_26, sF10_27, sF10_28, sF10_29, sF10_30, sF10_31, trivial⟩
theorem step_block_10 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 10 bank10_12_16 bank11_12_16) = true :=
 checkStepFast_to_checkStep 12 16 9 15 rad12_16 quota12_16 stateBankCell sharedEBank 10 cBank_10 bank10_12_16 bank11_12_16 checkRankInv9_ok cBank_10_eq cMeta_ok_10 step_fast_10
#print axioms step_block_10
end Uniform2754.ChainDetailed.Product.Cell12_16
