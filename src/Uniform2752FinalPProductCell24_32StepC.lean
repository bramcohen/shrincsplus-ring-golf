import Uniform2752FinalPProductCell24_32Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell24_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ24
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_5 : ℕ → ℕ × ℕ := contractLeaf 24 32 9 15 5 stateBankCell sharedEBank panelOnes panelMask bank6_24_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 13 0 1
private abbrev cN_5 (i : ℕ) : PairBank := cBank_5.nav 6 i
private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 7 i 64
private theorem cSub_eq_5_0 : cN_5 0 = cE_5 0 := by decide +kernel
private theorem cSub_eq_5_1 : cN_5 1 = cE_5 1 := by decide +kernel
private theorem cSub_eq_5_2 : cN_5 2 = cE_5 2 := by decide +kernel
private theorem cSub_eq_5_3 : cN_5 3 = cE_5 3 := by decide +kernel
private theorem cSub_eq_5_4 : cN_5 4 = cE_5 4 := by decide +kernel
private theorem cSub_eq_5_5 : cN_5 5 = cE_5 5 := by decide +kernel
private theorem cSub_eq_5_6 : cN_5 6 = cE_5 6 := by decide +kernel
private theorem cSub_eq_5_7 : cN_5 7 = cE_5 7 := by decide +kernel
private theorem cSub_eq_5_8 : cN_5 8 = cE_5 8 := by decide +kernel
private theorem cSub_eq_5_9 : cN_5 9 = cE_5 9 := by decide +kernel
private theorem cSub_eq_5_10 : cN_5 10 = cE_5 10 := by decide +kernel
private theorem cSub_eq_5_11 : cN_5 11 = cE_5 11 := by decide +kernel
private theorem cSub_eq_5_12 : cN_5 12 = cE_5 12 := by decide +kernel
private theorem cSub_eq_5_13 : cN_5 13 = cE_5 13 := by decide +kernel
private theorem cSub_eq_5_14 : cN_5 14 = cE_5 14 := by decide +kernel
private theorem cSub_eq_5_15 : cN_5 15 = cE_5 15 := by decide +kernel
private theorem cSub_eq_5_16 : cN_5 16 = cE_5 16 := by decide +kernel
private theorem cSub_eq_5_17 : cN_5 17 = cE_5 17 := by decide +kernel
private theorem cSub_eq_5_18 : cN_5 18 = cE_5 18 := by decide +kernel
private theorem cSub_eq_5_19 : cN_5 19 = cE_5 19 := by decide +kernel
private theorem cSub_eq_5_20 : cN_5 20 = cE_5 20 := by decide +kernel
private theorem cSub_eq_5_21 : cN_5 21 = cE_5 21 := by decide +kernel
private theorem cSub_eq_5_22 : cN_5 22 = cE_5 22 := by decide +kernel
private theorem cSub_eq_5_23 : cN_5 23 = cE_5 23 := by decide +kernel
private theorem cSub_eq_5_24 : cN_5 24 = cE_5 24 := by decide +kernel
private theorem cSub_eq_5_25 : cN_5 25 = cE_5 25 := by decide +kernel
private theorem cSub_eq_5_26 : cN_5 26 = cE_5 26 := by decide +kernel
private theorem cSub_eq_5_27 : cN_5 27 = cE_5 27 := by decide +kernel
private theorem cSub_eq_5_28 : cN_5 28 = cE_5 28 := by decide +kernel
private theorem cSub_eq_5_29 : cN_5 29 = cE_5 29 := by decide +kernel
private theorem cSub_eq_5_30 : cN_5 30 = cE_5 30 := by decide +kernel
private theorem cSub_eq_5_31 : cN_5 31 = cE_5 31 := by decide +kernel
private theorem cSub_eq_5_32 : cN_5 32 = cE_5 32 := by decide +kernel
private theorem cSub_eq_5_33 : cN_5 33 = cE_5 33 := by decide +kernel
private theorem cSub_eq_5_34 : cN_5 34 = cE_5 34 := by decide +kernel
private theorem cSub_eq_5_35 : cN_5 35 = cE_5 35 := by decide +kernel
private theorem cSub_eq_5_36 : cN_5 36 = cE_5 36 := by decide +kernel
private theorem cSub_eq_5_37 : cN_5 37 = cE_5 37 := by decide +kernel
private theorem cSub_eq_5_38 : cN_5 38 = cE_5 38 := by decide +kernel
private theorem cSub_eq_5_39 : cN_5 39 = cE_5 39 := by decide +kernel
private theorem cSub_eq_5_40 : cN_5 40 = cE_5 40 := by decide +kernel
private theorem cSub_eq_5_41 : cN_5 41 = cE_5 41 := by decide +kernel
private theorem cSub_eq_5_42 : cN_5 42 = cE_5 42 := by decide +kernel
private theorem cSub_eq_5_43 : cN_5 43 = cE_5 43 := by decide +kernel
private theorem cSub_eq_5_44 : cN_5 44 = cE_5 44 := by decide +kernel
private theorem cSub_eq_5_45 : cN_5 45 = cE_5 45 := by decide +kernel
private theorem cSub_eq_5_46 : cN_5 46 = cE_5 46 := by decide +kernel
private theorem cSub_eq_5_47 : cN_5 47 = cE_5 47 := by decide +kernel
private theorem cSub_eq_5_48 : cN_5 48 = cE_5 48 := by decide +kernel
private theorem cSub_eq_5_49 : cN_5 49 = cE_5 49 := by decide +kernel
private theorem cSub_eq_5_50 : cN_5 50 = cE_5 50 := by decide +kernel
private theorem cSub_eq_5_51 : cN_5 51 = cE_5 51 := by decide +kernel
private theorem cSub_eq_5_52 : cN_5 52 = cE_5 52 := by decide +kernel
private theorem cSub_eq_5_53 : cN_5 53 = cE_5 53 := by decide +kernel
private theorem cSub_eq_5_54 : cN_5 54 = cE_5 54 := by decide +kernel
private theorem cSub_eq_5_55 : cN_5 55 = cE_5 55 := by decide +kernel
private theorem cSub_eq_5_56 : cN_5 56 = cE_5 56 := by decide +kernel
private theorem cSub_eq_5_57 : cN_5 57 = cE_5 57 := by decide +kernel
private theorem cSub_eq_5_58 : cN_5 58 = cE_5 58 := by decide +kernel
private theorem cSub_eq_5_59 : cN_5 59 = cE_5 59 := by decide +kernel
private theorem cSub_eq_5_60 : cN_5 60 = cE_5 60 := by decide +kernel
private theorem cSub_eq_5_61 : cN_5 61 = cE_5 61 := by decide +kernel
private theorem cSub_eq_5_62 : cN_5 62 = cE_5 62 := by decide +kernel
private theorem cSub_eq_5_63 : cN_5 63 = cE_5 63 := by decide +kernel
private theorem cBank_5_eq : cBank_5 =
  buildContractBank 24 32 9 15 5 stateBankCell sharedEBank
   panelOnes panelMask bank6_24_32 :=
 PairBank.eq_build_of_navOK cLeaf_5 7 6 64 cBank_5 rfl
  (by decide +kernel)
  ⟨cSub_eq_5_0, cSub_eq_5_1, cSub_eq_5_2, cSub_eq_5_3, cSub_eq_5_4, cSub_eq_5_5, cSub_eq_5_6, cSub_eq_5_7, cSub_eq_5_8, cSub_eq_5_9, cSub_eq_5_10, cSub_eq_5_11, cSub_eq_5_12, cSub_eq_5_13, cSub_eq_5_14, cSub_eq_5_15, cSub_eq_5_16, cSub_eq_5_17, cSub_eq_5_18, cSub_eq_5_19, cSub_eq_5_20, cSub_eq_5_21, cSub_eq_5_22, cSub_eq_5_23, cSub_eq_5_24, cSub_eq_5_25, cSub_eq_5_26, cSub_eq_5_27, cSub_eq_5_28, cSub_eq_5_29, cSub_eq_5_30, cSub_eq_5_31, cSub_eq_5_32, cSub_eq_5_33, cSub_eq_5_34, cSub_eq_5_35, cSub_eq_5_36, cSub_eq_5_37, cSub_eq_5_38, cSub_eq_5_39, cSub_eq_5_40, cSub_eq_5_41, cSub_eq_5_42, cSub_eq_5_43, cSub_eq_5_44, cSub_eq_5_45, cSub_eq_5_46, cSub_eq_5_47, cSub_eq_5_48, cSub_eq_5_49, cSub_eq_5_50, cSub_eq_5_51, cSub_eq_5_52, cSub_eq_5_53, cSub_eq_5_54, cSub_eq_5_55, cSub_eq_5_56, cSub_eq_5_57, cSub_eq_5_58, cSub_eq_5_59, cSub_eq_5_60, cSub_eq_5_61, cSub_eq_5_62, cSub_eq_5_63, trivial⟩
private theorem cMeta_ok_5 : checkRange 0 6006 (checkContractMeta 24 32 9 5 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF5 : ℕ → Bool := (checkStepFast 24 32 9 15 rad24_32 quota24_32 stateBankCell panelOnes 5 cBank_5 bank5_24_32)
private abbrev SF5 (a b : ℕ) : Prop := checkRange a b PF5 = true
private theorem sF5_0 : SF5 0 64 := by decide +kernel
private theorem sF5_1 : SF5 64 128 := by decide +kernel
private theorem sF5_2 : SF5 128 192 := by decide +kernel
private theorem sF5_3 : SF5 192 256 := by decide +kernel
private theorem sF5_4 : SF5 256 320 := by decide +kernel
private theorem sF5_5 : SF5 320 384 := by decide +kernel
private theorem sF5_6 : SF5 384 448 := by decide +kernel
private theorem sF5_7 : SF5 448 512 := by decide +kernel
private theorem sF5_8 : SF5 512 576 := by decide +kernel
private theorem sF5_9 : SF5 576 640 := by decide +kernel
private theorem sF5_10 : SF5 640 704 := by decide +kernel
private theorem sF5_11 : SF5 704 768 := by decide +kernel
private theorem sF5_12 : SF5 768 832 := by decide +kernel
private theorem sF5_13 : SF5 832 896 := by decide +kernel
private theorem sF5_14 : SF5 896 960 := by decide +kernel
private theorem sF5_15 : SF5 960 1024 := by decide +kernel
private theorem sF5_16 : SF5 1024 1088 := by decide +kernel
private theorem sF5_17 : SF5 1088 1152 := by decide +kernel
private theorem sF5_18 : SF5 1152 1216 := by decide +kernel
private theorem sF5_19 : SF5 1216 1280 := by decide +kernel
private theorem sF5_20 : SF5 1280 1344 := by decide +kernel
private theorem sF5_21 : SF5 1344 1408 := by decide +kernel
private theorem sF5_22 : SF5 1408 1472 := by decide +kernel
private theorem sF5_23 : SF5 1472 1536 := by decide +kernel
private theorem sF5_24 : SF5 1536 1600 := by decide +kernel
private theorem sF5_25 : SF5 1600 1664 := by decide +kernel
private theorem sF5_26 : SF5 1664 1728 := by decide +kernel
private theorem sF5_27 : SF5 1728 1792 := by decide +kernel
private theorem sF5_28 : SF5 1792 1856 := by decide +kernel
private theorem sF5_29 : SF5 1856 1920 := by decide +kernel
private theorem sF5_30 : SF5 1920 1984 := by decide +kernel
private theorem sF5_31 : SF5 1984 2002 := by decide +kernel
private theorem step_fast_5 : checkRange 0 2002 (checkStepFast 24 32 9 15 rad24_32 quota24_32 stateBankCell panelOnes 5 cBank_5 bank5_24_32) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF5_0, sF5_1, sF5_2, sF5_3, sF5_4, sF5_5, sF5_6, sF5_7, sF5_8, sF5_9, sF5_10, sF5_11, sF5_12, sF5_13, sF5_14, sF5_15, sF5_16, sF5_17, sF5_18, sF5_19, sF5_20, sF5_21, sF5_22, sF5_23, sF5_24, sF5_25, sF5_26, sF5_27, sF5_28, sF5_29, sF5_30, sF5_31, trivial⟩
theorem step_block_5 : checkRange 0 2002 (checkStepAt 24 32 9 rad24_32 quota24_32 stateBankCell sharedEBank panelOnes panelMask 5 bank5_24_32 bank6_24_32) = true :=
 checkStepFast_to_checkStep 24 32 9 15 rad24_32 quota24_32 stateBankCell sharedEBank 5 cBank_5 bank5_24_32 bank6_24_32 checkRankInv9_ok cBank_5_eq cMeta_ok_5 step_fast_5
#print axioms step_block_5
end Uniform2754.ChainDetailed.Product.Cell24_32
