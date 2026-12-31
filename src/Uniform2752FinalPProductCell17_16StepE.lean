import Uniform2752FinalPProductCell17_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell17_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ17
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_9 : ℕ → ℕ × ℕ := contractLeaf 17 16 9 15 9 stateBankCell sharedEBank panelOnes panelMask bank10_17_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_9 : PairBank := eval% PairBank.build cLeaf_9 13 0 1
private abbrev cN_9 (i : ℕ) : PairBank := cBank_9.nav 6 i
private abbrev cE_9 (i : ℕ) : PairBank := PairBank.build cLeaf_9 7 i 64
private theorem cSub_eq_9_0 : cN_9 0 = cE_9 0 := by decide +kernel
private theorem cSub_eq_9_1 : cN_9 1 = cE_9 1 := by decide +kernel
private theorem cSub_eq_9_2 : cN_9 2 = cE_9 2 := by decide +kernel
private theorem cSub_eq_9_3 : cN_9 3 = cE_9 3 := by decide +kernel
private theorem cSub_eq_9_4 : cN_9 4 = cE_9 4 := by decide +kernel
private theorem cSub_eq_9_5 : cN_9 5 = cE_9 5 := by decide +kernel
private theorem cSub_eq_9_6 : cN_9 6 = cE_9 6 := by decide +kernel
private theorem cSub_eq_9_7 : cN_9 7 = cE_9 7 := by decide +kernel
private theorem cSub_eq_9_8 : cN_9 8 = cE_9 8 := by decide +kernel
private theorem cSub_eq_9_9 : cN_9 9 = cE_9 9 := by decide +kernel
private theorem cSub_eq_9_10 : cN_9 10 = cE_9 10 := by decide +kernel
private theorem cSub_eq_9_11 : cN_9 11 = cE_9 11 := by decide +kernel
private theorem cSub_eq_9_12 : cN_9 12 = cE_9 12 := by decide +kernel
private theorem cSub_eq_9_13 : cN_9 13 = cE_9 13 := by decide +kernel
private theorem cSub_eq_9_14 : cN_9 14 = cE_9 14 := by decide +kernel
private theorem cSub_eq_9_15 : cN_9 15 = cE_9 15 := by decide +kernel
private theorem cSub_eq_9_16 : cN_9 16 = cE_9 16 := by decide +kernel
private theorem cSub_eq_9_17 : cN_9 17 = cE_9 17 := by decide +kernel
private theorem cSub_eq_9_18 : cN_9 18 = cE_9 18 := by decide +kernel
private theorem cSub_eq_9_19 : cN_9 19 = cE_9 19 := by decide +kernel
private theorem cSub_eq_9_20 : cN_9 20 = cE_9 20 := by decide +kernel
private theorem cSub_eq_9_21 : cN_9 21 = cE_9 21 := by decide +kernel
private theorem cSub_eq_9_22 : cN_9 22 = cE_9 22 := by decide +kernel
private theorem cSub_eq_9_23 : cN_9 23 = cE_9 23 := by decide +kernel
private theorem cSub_eq_9_24 : cN_9 24 = cE_9 24 := by decide +kernel
private theorem cSub_eq_9_25 : cN_9 25 = cE_9 25 := by decide +kernel
private theorem cSub_eq_9_26 : cN_9 26 = cE_9 26 := by decide +kernel
private theorem cSub_eq_9_27 : cN_9 27 = cE_9 27 := by decide +kernel
private theorem cSub_eq_9_28 : cN_9 28 = cE_9 28 := by decide +kernel
private theorem cSub_eq_9_29 : cN_9 29 = cE_9 29 := by decide +kernel
private theorem cSub_eq_9_30 : cN_9 30 = cE_9 30 := by decide +kernel
private theorem cSub_eq_9_31 : cN_9 31 = cE_9 31 := by decide +kernel
private theorem cSub_eq_9_32 : cN_9 32 = cE_9 32 := by decide +kernel
private theorem cSub_eq_9_33 : cN_9 33 = cE_9 33 := by decide +kernel
private theorem cSub_eq_9_34 : cN_9 34 = cE_9 34 := by decide +kernel
private theorem cSub_eq_9_35 : cN_9 35 = cE_9 35 := by decide +kernel
private theorem cSub_eq_9_36 : cN_9 36 = cE_9 36 := by decide +kernel
private theorem cSub_eq_9_37 : cN_9 37 = cE_9 37 := by decide +kernel
private theorem cSub_eq_9_38 : cN_9 38 = cE_9 38 := by decide +kernel
private theorem cSub_eq_9_39 : cN_9 39 = cE_9 39 := by decide +kernel
private theorem cSub_eq_9_40 : cN_9 40 = cE_9 40 := by decide +kernel
private theorem cSub_eq_9_41 : cN_9 41 = cE_9 41 := by decide +kernel
private theorem cSub_eq_9_42 : cN_9 42 = cE_9 42 := by decide +kernel
private theorem cSub_eq_9_43 : cN_9 43 = cE_9 43 := by decide +kernel
private theorem cSub_eq_9_44 : cN_9 44 = cE_9 44 := by decide +kernel
private theorem cSub_eq_9_45 : cN_9 45 = cE_9 45 := by decide +kernel
private theorem cSub_eq_9_46 : cN_9 46 = cE_9 46 := by decide +kernel
private theorem cSub_eq_9_47 : cN_9 47 = cE_9 47 := by decide +kernel
private theorem cSub_eq_9_48 : cN_9 48 = cE_9 48 := by decide +kernel
private theorem cSub_eq_9_49 : cN_9 49 = cE_9 49 := by decide +kernel
private theorem cSub_eq_9_50 : cN_9 50 = cE_9 50 := by decide +kernel
private theorem cSub_eq_9_51 : cN_9 51 = cE_9 51 := by decide +kernel
private theorem cSub_eq_9_52 : cN_9 52 = cE_9 52 := by decide +kernel
private theorem cSub_eq_9_53 : cN_9 53 = cE_9 53 := by decide +kernel
private theorem cSub_eq_9_54 : cN_9 54 = cE_9 54 := by decide +kernel
private theorem cSub_eq_9_55 : cN_9 55 = cE_9 55 := by decide +kernel
private theorem cSub_eq_9_56 : cN_9 56 = cE_9 56 := by decide +kernel
private theorem cSub_eq_9_57 : cN_9 57 = cE_9 57 := by decide +kernel
private theorem cSub_eq_9_58 : cN_9 58 = cE_9 58 := by decide +kernel
private theorem cSub_eq_9_59 : cN_9 59 = cE_9 59 := by decide +kernel
private theorem cSub_eq_9_60 : cN_9 60 = cE_9 60 := by decide +kernel
private theorem cSub_eq_9_61 : cN_9 61 = cE_9 61 := by decide +kernel
private theorem cSub_eq_9_62 : cN_9 62 = cE_9 62 := by decide +kernel
private theorem cSub_eq_9_63 : cN_9 63 = cE_9 63 := by decide +kernel
private theorem cBank_9_eq : cBank_9 =
  buildContractBank 17 16 9 15 9 stateBankCell sharedEBank
   panelOnes panelMask bank10_17_16 :=
 PairBank.eq_build_of_navOK cLeaf_9 7 6 64 cBank_9 rfl
  (by decide +kernel)
  ⟨cSub_eq_9_0, cSub_eq_9_1, cSub_eq_9_2, cSub_eq_9_3, cSub_eq_9_4, cSub_eq_9_5, cSub_eq_9_6, cSub_eq_9_7, cSub_eq_9_8, cSub_eq_9_9, cSub_eq_9_10, cSub_eq_9_11, cSub_eq_9_12, cSub_eq_9_13, cSub_eq_9_14, cSub_eq_9_15, cSub_eq_9_16, cSub_eq_9_17, cSub_eq_9_18, cSub_eq_9_19, cSub_eq_9_20, cSub_eq_9_21, cSub_eq_9_22, cSub_eq_9_23, cSub_eq_9_24, cSub_eq_9_25, cSub_eq_9_26, cSub_eq_9_27, cSub_eq_9_28, cSub_eq_9_29, cSub_eq_9_30, cSub_eq_9_31, cSub_eq_9_32, cSub_eq_9_33, cSub_eq_9_34, cSub_eq_9_35, cSub_eq_9_36, cSub_eq_9_37, cSub_eq_9_38, cSub_eq_9_39, cSub_eq_9_40, cSub_eq_9_41, cSub_eq_9_42, cSub_eq_9_43, cSub_eq_9_44, cSub_eq_9_45, cSub_eq_9_46, cSub_eq_9_47, cSub_eq_9_48, cSub_eq_9_49, cSub_eq_9_50, cSub_eq_9_51, cSub_eq_9_52, cSub_eq_9_53, cSub_eq_9_54, cSub_eq_9_55, cSub_eq_9_56, cSub_eq_9_57, cSub_eq_9_58, cSub_eq_9_59, cSub_eq_9_60, cSub_eq_9_61, cSub_eq_9_62, cSub_eq_9_63, trivial⟩
private theorem cMeta_ok_9 : checkRange 0 6006 (checkContractMeta 17 16 9 9 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF9 : ℕ → Bool := (checkStepFast 17 16 9 15 rad17_16 quota17_16 stateBankCell panelOnes 9 cBank_9 bank9_17_16)
private abbrev SF9 (a b : ℕ) : Prop := checkRange a b PF9 = true
private theorem sF9_0 : SF9 0 64 := by decide +kernel
private theorem sF9_1 : SF9 64 128 := by decide +kernel
private theorem sF9_2 : SF9 128 192 := by decide +kernel
private theorem sF9_3 : SF9 192 256 := by decide +kernel
private theorem sF9_4 : SF9 256 320 := by decide +kernel
private theorem sF9_5 : SF9 320 384 := by decide +kernel
private theorem sF9_6 : SF9 384 448 := by decide +kernel
private theorem sF9_7 : SF9 448 512 := by decide +kernel
private theorem sF9_8 : SF9 512 576 := by decide +kernel
private theorem sF9_9 : SF9 576 640 := by decide +kernel
private theorem sF9_10 : SF9 640 704 := by decide +kernel
private theorem sF9_11 : SF9 704 768 := by decide +kernel
private theorem sF9_12 : SF9 768 832 := by decide +kernel
private theorem sF9_13 : SF9 832 896 := by decide +kernel
private theorem sF9_14 : SF9 896 960 := by decide +kernel
private theorem sF9_15 : SF9 960 1024 := by decide +kernel
private theorem sF9_16 : SF9 1024 1088 := by decide +kernel
private theorem sF9_17 : SF9 1088 1152 := by decide +kernel
private theorem sF9_18 : SF9 1152 1216 := by decide +kernel
private theorem sF9_19 : SF9 1216 1280 := by decide +kernel
private theorem sF9_20 : SF9 1280 1344 := by decide +kernel
private theorem sF9_21 : SF9 1344 1408 := by decide +kernel
private theorem sF9_22 : SF9 1408 1472 := by decide +kernel
private theorem sF9_23 : SF9 1472 1536 := by decide +kernel
private theorem sF9_24 : SF9 1536 1600 := by decide +kernel
private theorem sF9_25 : SF9 1600 1664 := by decide +kernel
private theorem sF9_26 : SF9 1664 1728 := by decide +kernel
private theorem sF9_27 : SF9 1728 1792 := by decide +kernel
private theorem sF9_28 : SF9 1792 1856 := by decide +kernel
private theorem sF9_29 : SF9 1856 1920 := by decide +kernel
private theorem sF9_30 : SF9 1920 1984 := by decide +kernel
private theorem sF9_31 : SF9 1984 2002 := by decide +kernel
private theorem step_fast_9 : checkRange 0 2002 (checkStepFast 17 16 9 15 rad17_16 quota17_16 stateBankCell panelOnes 9 cBank_9 bank9_17_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF9_0, sF9_1, sF9_2, sF9_3, sF9_4, sF9_5, sF9_6, sF9_7, sF9_8, sF9_9, sF9_10, sF9_11, sF9_12, sF9_13, sF9_14, sF9_15, sF9_16, sF9_17, sF9_18, sF9_19, sF9_20, sF9_21, sF9_22, sF9_23, sF9_24, sF9_25, sF9_26, sF9_27, sF9_28, sF9_29, sF9_30, sF9_31, trivial⟩
theorem step_block_9 : checkRange 0 2002 (checkStepAt 17 16 9 rad17_16 quota17_16 stateBankCell sharedEBank panelOnes panelMask 9 bank9_17_16 bank10_17_16) = true :=
 checkStepFast_to_checkStep 17 16 9 15 rad17_16 quota17_16 stateBankCell sharedEBank 9 cBank_9 bank9_17_16 bank10_17_16 checkRankInv9_ok cBank_9_eq cMeta_ok_9 step_fast_9
#print axioms step_block_9
end Uniform2754.ChainDetailed.Product.Cell17_16
