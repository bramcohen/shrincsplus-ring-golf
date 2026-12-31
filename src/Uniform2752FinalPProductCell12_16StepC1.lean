import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell12_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ12
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_4 : ℕ → ℕ × ℕ := contractLeaf 12 16 9 15 4 stateBankCell sharedEBank panelOnes panelMask bank5_12_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 13 0 1
private abbrev cN_4 (i : ℕ) : PairBank := cBank_4.nav 6 i
private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 7 i 64
private theorem cSub_eq_4_0 : cN_4 0 = cE_4 0 := by decide +kernel
private theorem cSub_eq_4_1 : cN_4 1 = cE_4 1 := by decide +kernel
private theorem cSub_eq_4_2 : cN_4 2 = cE_4 2 := by decide +kernel
private theorem cSub_eq_4_3 : cN_4 3 = cE_4 3 := by decide +kernel
private theorem cSub_eq_4_4 : cN_4 4 = cE_4 4 := by decide +kernel
private theorem cSub_eq_4_5 : cN_4 5 = cE_4 5 := by decide +kernel
private theorem cSub_eq_4_6 : cN_4 6 = cE_4 6 := by decide +kernel
private theorem cSub_eq_4_7 : cN_4 7 = cE_4 7 := by decide +kernel
private theorem cSub_eq_4_8 : cN_4 8 = cE_4 8 := by decide +kernel
private theorem cSub_eq_4_9 : cN_4 9 = cE_4 9 := by decide +kernel
private theorem cSub_eq_4_10 : cN_4 10 = cE_4 10 := by decide +kernel
private theorem cSub_eq_4_11 : cN_4 11 = cE_4 11 := by decide +kernel
private theorem cSub_eq_4_12 : cN_4 12 = cE_4 12 := by decide +kernel
private theorem cSub_eq_4_13 : cN_4 13 = cE_4 13 := by decide +kernel
private theorem cSub_eq_4_14 : cN_4 14 = cE_4 14 := by decide +kernel
private theorem cSub_eq_4_15 : cN_4 15 = cE_4 15 := by decide +kernel
private theorem cSub_eq_4_16 : cN_4 16 = cE_4 16 := by decide +kernel
private theorem cSub_eq_4_17 : cN_4 17 = cE_4 17 := by decide +kernel
private theorem cSub_eq_4_18 : cN_4 18 = cE_4 18 := by decide +kernel
private theorem cSub_eq_4_19 : cN_4 19 = cE_4 19 := by decide +kernel
private theorem cSub_eq_4_20 : cN_4 20 = cE_4 20 := by decide +kernel
private theorem cSub_eq_4_21 : cN_4 21 = cE_4 21 := by decide +kernel
private theorem cSub_eq_4_22 : cN_4 22 = cE_4 22 := by decide +kernel
private theorem cSub_eq_4_23 : cN_4 23 = cE_4 23 := by decide +kernel
private theorem cSub_eq_4_24 : cN_4 24 = cE_4 24 := by decide +kernel
private theorem cSub_eq_4_25 : cN_4 25 = cE_4 25 := by decide +kernel
private theorem cSub_eq_4_26 : cN_4 26 = cE_4 26 := by decide +kernel
private theorem cSub_eq_4_27 : cN_4 27 = cE_4 27 := by decide +kernel
private theorem cSub_eq_4_28 : cN_4 28 = cE_4 28 := by decide +kernel
private theorem cSub_eq_4_29 : cN_4 29 = cE_4 29 := by decide +kernel
private theorem cSub_eq_4_30 : cN_4 30 = cE_4 30 := by decide +kernel
private theorem cSub_eq_4_31 : cN_4 31 = cE_4 31 := by decide +kernel
private theorem cSub_eq_4_32 : cN_4 32 = cE_4 32 := by decide +kernel
private theorem cSub_eq_4_33 : cN_4 33 = cE_4 33 := by decide +kernel
private theorem cSub_eq_4_34 : cN_4 34 = cE_4 34 := by decide +kernel
private theorem cSub_eq_4_35 : cN_4 35 = cE_4 35 := by decide +kernel
private theorem cSub_eq_4_36 : cN_4 36 = cE_4 36 := by decide +kernel
private theorem cSub_eq_4_37 : cN_4 37 = cE_4 37 := by decide +kernel
private theorem cSub_eq_4_38 : cN_4 38 = cE_4 38 := by decide +kernel
private theorem cSub_eq_4_39 : cN_4 39 = cE_4 39 := by decide +kernel
private theorem cSub_eq_4_40 : cN_4 40 = cE_4 40 := by decide +kernel
private theorem cSub_eq_4_41 : cN_4 41 = cE_4 41 := by decide +kernel
private theorem cSub_eq_4_42 : cN_4 42 = cE_4 42 := by decide +kernel
private theorem cSub_eq_4_43 : cN_4 43 = cE_4 43 := by decide +kernel
private theorem cSub_eq_4_44 : cN_4 44 = cE_4 44 := by decide +kernel
private theorem cSub_eq_4_45 : cN_4 45 = cE_4 45 := by decide +kernel
private theorem cSub_eq_4_46 : cN_4 46 = cE_4 46 := by decide +kernel
private theorem cSub_eq_4_47 : cN_4 47 = cE_4 47 := by decide +kernel
private theorem cSub_eq_4_48 : cN_4 48 = cE_4 48 := by decide +kernel
private theorem cSub_eq_4_49 : cN_4 49 = cE_4 49 := by decide +kernel
private theorem cSub_eq_4_50 : cN_4 50 = cE_4 50 := by decide +kernel
private theorem cSub_eq_4_51 : cN_4 51 = cE_4 51 := by decide +kernel
private theorem cSub_eq_4_52 : cN_4 52 = cE_4 52 := by decide +kernel
private theorem cSub_eq_4_53 : cN_4 53 = cE_4 53 := by decide +kernel
private theorem cSub_eq_4_54 : cN_4 54 = cE_4 54 := by decide +kernel
private theorem cSub_eq_4_55 : cN_4 55 = cE_4 55 := by decide +kernel
private theorem cSub_eq_4_56 : cN_4 56 = cE_4 56 := by decide +kernel
private theorem cSub_eq_4_57 : cN_4 57 = cE_4 57 := by decide +kernel
private theorem cSub_eq_4_58 : cN_4 58 = cE_4 58 := by decide +kernel
private theorem cSub_eq_4_59 : cN_4 59 = cE_4 59 := by decide +kernel
private theorem cSub_eq_4_60 : cN_4 60 = cE_4 60 := by decide +kernel
private theorem cSub_eq_4_61 : cN_4 61 = cE_4 61 := by decide +kernel
private theorem cSub_eq_4_62 : cN_4 62 = cE_4 62 := by decide +kernel
private theorem cSub_eq_4_63 : cN_4 63 = cE_4 63 := by decide +kernel
private theorem cBank_4_eq : cBank_4 =
  buildContractBank 12 16 9 15 4 stateBankCell sharedEBank
   panelOnes panelMask bank5_12_16 :=
 PairBank.eq_build_of_navOK cLeaf_4 7 6 64 cBank_4 rfl
  (by decide +kernel)
  ⟨cSub_eq_4_0, cSub_eq_4_1, cSub_eq_4_2, cSub_eq_4_3, cSub_eq_4_4, cSub_eq_4_5, cSub_eq_4_6, cSub_eq_4_7, cSub_eq_4_8, cSub_eq_4_9, cSub_eq_4_10, cSub_eq_4_11, cSub_eq_4_12, cSub_eq_4_13, cSub_eq_4_14, cSub_eq_4_15, cSub_eq_4_16, cSub_eq_4_17, cSub_eq_4_18, cSub_eq_4_19, cSub_eq_4_20, cSub_eq_4_21, cSub_eq_4_22, cSub_eq_4_23, cSub_eq_4_24, cSub_eq_4_25, cSub_eq_4_26, cSub_eq_4_27, cSub_eq_4_28, cSub_eq_4_29, cSub_eq_4_30, cSub_eq_4_31, cSub_eq_4_32, cSub_eq_4_33, cSub_eq_4_34, cSub_eq_4_35, cSub_eq_4_36, cSub_eq_4_37, cSub_eq_4_38, cSub_eq_4_39, cSub_eq_4_40, cSub_eq_4_41, cSub_eq_4_42, cSub_eq_4_43, cSub_eq_4_44, cSub_eq_4_45, cSub_eq_4_46, cSub_eq_4_47, cSub_eq_4_48, cSub_eq_4_49, cSub_eq_4_50, cSub_eq_4_51, cSub_eq_4_52, cSub_eq_4_53, cSub_eq_4_54, cSub_eq_4_55, cSub_eq_4_56, cSub_eq_4_57, cSub_eq_4_58, cSub_eq_4_59, cSub_eq_4_60, cSub_eq_4_61, cSub_eq_4_62, cSub_eq_4_63, trivial⟩
private theorem cMeta_ok_4 : checkRange 0 6006 (checkContractMeta 12 16 9 4 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF4 : ℕ → Bool := (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 4 cBank_4 bank4_12_16)
private abbrev SF4 (a b : ℕ) : Prop := checkRange a b PF4 = true
private theorem sF4_0 : SF4 0 64 := by decide +kernel
private theorem sF4_1 : SF4 64 128 := by decide +kernel
private theorem sF4_2 : SF4 128 192 := by decide +kernel
private theorem sF4_3 : SF4 192 256 := by decide +kernel
private theorem sF4_4 : SF4 256 320 := by decide +kernel
private theorem sF4_5 : SF4 320 384 := by decide +kernel
private theorem sF4_6 : SF4 384 448 := by decide +kernel
private theorem sF4_7 : SF4 448 512 := by decide +kernel
private theorem sF4_8 : SF4 512 576 := by decide +kernel
private theorem sF4_9 : SF4 576 640 := by decide +kernel
private theorem sF4_10 : SF4 640 704 := by decide +kernel
private theorem sF4_11 : SF4 704 768 := by decide +kernel
private theorem sF4_12 : SF4 768 832 := by decide +kernel
private theorem sF4_13 : SF4 832 896 := by decide +kernel
private theorem sF4_14 : SF4 896 960 := by decide +kernel
private theorem sF4_15 : SF4 960 1024 := by decide +kernel
private theorem sF4_16 : SF4 1024 1088 := by decide +kernel
private theorem sF4_17 : SF4 1088 1152 := by decide +kernel
private theorem sF4_18 : SF4 1152 1216 := by decide +kernel
private theorem sF4_19 : SF4 1216 1280 := by decide +kernel
private theorem sF4_20 : SF4 1280 1344 := by decide +kernel
private theorem sF4_21 : SF4 1344 1408 := by decide +kernel
private theorem sF4_22 : SF4 1408 1472 := by decide +kernel
private theorem sF4_23 : SF4 1472 1536 := by decide +kernel
private theorem sF4_24 : SF4 1536 1600 := by decide +kernel
private theorem sF4_25 : SF4 1600 1664 := by decide +kernel
private theorem sF4_26 : SF4 1664 1728 := by decide +kernel
private theorem sF4_27 : SF4 1728 1792 := by decide +kernel
private theorem sF4_28 : SF4 1792 1856 := by decide +kernel
private theorem sF4_29 : SF4 1856 1920 := by decide +kernel
private theorem sF4_30 : SF4 1920 1984 := by decide +kernel
private theorem sF4_31 : SF4 1984 2002 := by decide +kernel
private theorem step_fast_4 : checkRange 0 2002 (checkStepFast 12 16 9 15 rad12_16 quota12_16 stateBankCell panelOnes 4 cBank_4 bank4_12_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF4_0, sF4_1, sF4_2, sF4_3, sF4_4, sF4_5, sF4_6, sF4_7, sF4_8, sF4_9, sF4_10, sF4_11, sF4_12, sF4_13, sF4_14, sF4_15, sF4_16, sF4_17, sF4_18, sF4_19, sF4_20, sF4_21, sF4_22, sF4_23, sF4_24, sF4_25, sF4_26, sF4_27, sF4_28, sF4_29, sF4_30, sF4_31, trivial⟩
theorem step_block_4 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 4 bank4_12_16 bank5_12_16) = true :=
 checkStepFast_to_checkStep 12 16 9 15 rad12_16 quota12_16 stateBankCell sharedEBank 4 cBank_4 bank4_12_16 bank5_12_16 checkRankInv9_ok cBank_4_eq cMeta_ok_4 step_fast_4
#print axioms step_block_4
end Uniform2754.ChainDetailed.Product.Cell12_16
