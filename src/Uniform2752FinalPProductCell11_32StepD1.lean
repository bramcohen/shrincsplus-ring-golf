import Uniform2752FinalPProductCell11_32Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell11_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ11
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_6 : ℕ → ℕ × ℕ := contractLeaf 11 32 9 15 6 stateBankCell sharedEBank panelOnes panelMask bank7_11_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_6 : PairBank := eval% PairBank.build cLeaf_6 13 0 1
private abbrev cN_6 (i : ℕ) : PairBank := cBank_6.nav 6 i
private abbrev cE_6 (i : ℕ) : PairBank := PairBank.build cLeaf_6 7 i 64
private theorem cSub_eq_6_0 : cN_6 0 = cE_6 0 := by decide +kernel
private theorem cSub_eq_6_1 : cN_6 1 = cE_6 1 := by decide +kernel
private theorem cSub_eq_6_2 : cN_6 2 = cE_6 2 := by decide +kernel
private theorem cSub_eq_6_3 : cN_6 3 = cE_6 3 := by decide +kernel
private theorem cSub_eq_6_4 : cN_6 4 = cE_6 4 := by decide +kernel
private theorem cSub_eq_6_5 : cN_6 5 = cE_6 5 := by decide +kernel
private theorem cSub_eq_6_6 : cN_6 6 = cE_6 6 := by decide +kernel
private theorem cSub_eq_6_7 : cN_6 7 = cE_6 7 := by decide +kernel
private theorem cSub_eq_6_8 : cN_6 8 = cE_6 8 := by decide +kernel
private theorem cSub_eq_6_9 : cN_6 9 = cE_6 9 := by decide +kernel
private theorem cSub_eq_6_10 : cN_6 10 = cE_6 10 := by decide +kernel
private theorem cSub_eq_6_11 : cN_6 11 = cE_6 11 := by decide +kernel
private theorem cSub_eq_6_12 : cN_6 12 = cE_6 12 := by decide +kernel
private theorem cSub_eq_6_13 : cN_6 13 = cE_6 13 := by decide +kernel
private theorem cSub_eq_6_14 : cN_6 14 = cE_6 14 := by decide +kernel
private theorem cSub_eq_6_15 : cN_6 15 = cE_6 15 := by decide +kernel
private theorem cSub_eq_6_16 : cN_6 16 = cE_6 16 := by decide +kernel
private theorem cSub_eq_6_17 : cN_6 17 = cE_6 17 := by decide +kernel
private theorem cSub_eq_6_18 : cN_6 18 = cE_6 18 := by decide +kernel
private theorem cSub_eq_6_19 : cN_6 19 = cE_6 19 := by decide +kernel
private theorem cSub_eq_6_20 : cN_6 20 = cE_6 20 := by decide +kernel
private theorem cSub_eq_6_21 : cN_6 21 = cE_6 21 := by decide +kernel
private theorem cSub_eq_6_22 : cN_6 22 = cE_6 22 := by decide +kernel
private theorem cSub_eq_6_23 : cN_6 23 = cE_6 23 := by decide +kernel
private theorem cSub_eq_6_24 : cN_6 24 = cE_6 24 := by decide +kernel
private theorem cSub_eq_6_25 : cN_6 25 = cE_6 25 := by decide +kernel
private theorem cSub_eq_6_26 : cN_6 26 = cE_6 26 := by decide +kernel
private theorem cSub_eq_6_27 : cN_6 27 = cE_6 27 := by decide +kernel
private theorem cSub_eq_6_28 : cN_6 28 = cE_6 28 := by decide +kernel
private theorem cSub_eq_6_29 : cN_6 29 = cE_6 29 := by decide +kernel
private theorem cSub_eq_6_30 : cN_6 30 = cE_6 30 := by decide +kernel
private theorem cSub_eq_6_31 : cN_6 31 = cE_6 31 := by decide +kernel
private theorem cSub_eq_6_32 : cN_6 32 = cE_6 32 := by decide +kernel
private theorem cSub_eq_6_33 : cN_6 33 = cE_6 33 := by decide +kernel
private theorem cSub_eq_6_34 : cN_6 34 = cE_6 34 := by decide +kernel
private theorem cSub_eq_6_35 : cN_6 35 = cE_6 35 := by decide +kernel
private theorem cSub_eq_6_36 : cN_6 36 = cE_6 36 := by decide +kernel
private theorem cSub_eq_6_37 : cN_6 37 = cE_6 37 := by decide +kernel
private theorem cSub_eq_6_38 : cN_6 38 = cE_6 38 := by decide +kernel
private theorem cSub_eq_6_39 : cN_6 39 = cE_6 39 := by decide +kernel
private theorem cSub_eq_6_40 : cN_6 40 = cE_6 40 := by decide +kernel
private theorem cSub_eq_6_41 : cN_6 41 = cE_6 41 := by decide +kernel
private theorem cSub_eq_6_42 : cN_6 42 = cE_6 42 := by decide +kernel
private theorem cSub_eq_6_43 : cN_6 43 = cE_6 43 := by decide +kernel
private theorem cSub_eq_6_44 : cN_6 44 = cE_6 44 := by decide +kernel
private theorem cSub_eq_6_45 : cN_6 45 = cE_6 45 := by decide +kernel
private theorem cSub_eq_6_46 : cN_6 46 = cE_6 46 := by decide +kernel
private theorem cSub_eq_6_47 : cN_6 47 = cE_6 47 := by decide +kernel
private theorem cSub_eq_6_48 : cN_6 48 = cE_6 48 := by decide +kernel
private theorem cSub_eq_6_49 : cN_6 49 = cE_6 49 := by decide +kernel
private theorem cSub_eq_6_50 : cN_6 50 = cE_6 50 := by decide +kernel
private theorem cSub_eq_6_51 : cN_6 51 = cE_6 51 := by decide +kernel
private theorem cSub_eq_6_52 : cN_6 52 = cE_6 52 := by decide +kernel
private theorem cSub_eq_6_53 : cN_6 53 = cE_6 53 := by decide +kernel
private theorem cSub_eq_6_54 : cN_6 54 = cE_6 54 := by decide +kernel
private theorem cSub_eq_6_55 : cN_6 55 = cE_6 55 := by decide +kernel
private theorem cSub_eq_6_56 : cN_6 56 = cE_6 56 := by decide +kernel
private theorem cSub_eq_6_57 : cN_6 57 = cE_6 57 := by decide +kernel
private theorem cSub_eq_6_58 : cN_6 58 = cE_6 58 := by decide +kernel
private theorem cSub_eq_6_59 : cN_6 59 = cE_6 59 := by decide +kernel
private theorem cSub_eq_6_60 : cN_6 60 = cE_6 60 := by decide +kernel
private theorem cSub_eq_6_61 : cN_6 61 = cE_6 61 := by decide +kernel
private theorem cSub_eq_6_62 : cN_6 62 = cE_6 62 := by decide +kernel
private theorem cSub_eq_6_63 : cN_6 63 = cE_6 63 := by decide +kernel
private theorem cBank_6_eq : cBank_6 =
  buildContractBank 11 32 9 15 6 stateBankCell sharedEBank
   panelOnes panelMask bank7_11_32 :=
 PairBank.eq_build_of_navOK cLeaf_6 7 6 64 cBank_6 rfl
  (by decide +kernel)
  ⟨cSub_eq_6_0, cSub_eq_6_1, cSub_eq_6_2, cSub_eq_6_3, cSub_eq_6_4, cSub_eq_6_5, cSub_eq_6_6, cSub_eq_6_7, cSub_eq_6_8, cSub_eq_6_9, cSub_eq_6_10, cSub_eq_6_11, cSub_eq_6_12, cSub_eq_6_13, cSub_eq_6_14, cSub_eq_6_15, cSub_eq_6_16, cSub_eq_6_17, cSub_eq_6_18, cSub_eq_6_19, cSub_eq_6_20, cSub_eq_6_21, cSub_eq_6_22, cSub_eq_6_23, cSub_eq_6_24, cSub_eq_6_25, cSub_eq_6_26, cSub_eq_6_27, cSub_eq_6_28, cSub_eq_6_29, cSub_eq_6_30, cSub_eq_6_31, cSub_eq_6_32, cSub_eq_6_33, cSub_eq_6_34, cSub_eq_6_35, cSub_eq_6_36, cSub_eq_6_37, cSub_eq_6_38, cSub_eq_6_39, cSub_eq_6_40, cSub_eq_6_41, cSub_eq_6_42, cSub_eq_6_43, cSub_eq_6_44, cSub_eq_6_45, cSub_eq_6_46, cSub_eq_6_47, cSub_eq_6_48, cSub_eq_6_49, cSub_eq_6_50, cSub_eq_6_51, cSub_eq_6_52, cSub_eq_6_53, cSub_eq_6_54, cSub_eq_6_55, cSub_eq_6_56, cSub_eq_6_57, cSub_eq_6_58, cSub_eq_6_59, cSub_eq_6_60, cSub_eq_6_61, cSub_eq_6_62, cSub_eq_6_63, trivial⟩
private theorem cMeta_ok_6 : checkRange 0 6006 (checkContractMeta 11 32 9 6 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF6 : ℕ → Bool := (checkStepFast 11 32 9 15 rad11_32 quota11_32 stateBankCell panelOnes 6 cBank_6 bank6_11_32)
private abbrev SF6 (a b : ℕ) : Prop := checkRange a b PF6 = true
private theorem sF6_0 : SF6 0 64 := by decide +kernel
private theorem sF6_1 : SF6 64 128 := by decide +kernel
private theorem sF6_2 : SF6 128 192 := by decide +kernel
private theorem sF6_3 : SF6 192 256 := by decide +kernel
private theorem sF6_4 : SF6 256 320 := by decide +kernel
private theorem sF6_5 : SF6 320 384 := by decide +kernel
private theorem sF6_6 : SF6 384 448 := by decide +kernel
private theorem sF6_7 : SF6 448 512 := by decide +kernel
private theorem sF6_8 : SF6 512 576 := by decide +kernel
private theorem sF6_9 : SF6 576 640 := by decide +kernel
private theorem sF6_10 : SF6 640 704 := by decide +kernel
private theorem sF6_11 : SF6 704 768 := by decide +kernel
private theorem sF6_12 : SF6 768 832 := by decide +kernel
private theorem sF6_13 : SF6 832 896 := by decide +kernel
private theorem sF6_14 : SF6 896 960 := by decide +kernel
private theorem sF6_15 : SF6 960 1024 := by decide +kernel
private theorem sF6_16 : SF6 1024 1088 := by decide +kernel
private theorem sF6_17 : SF6 1088 1152 := by decide +kernel
private theorem sF6_18 : SF6 1152 1216 := by decide +kernel
private theorem sF6_19 : SF6 1216 1280 := by decide +kernel
private theorem sF6_20 : SF6 1280 1344 := by decide +kernel
private theorem sF6_21 : SF6 1344 1408 := by decide +kernel
private theorem sF6_22 : SF6 1408 1472 := by decide +kernel
private theorem sF6_23 : SF6 1472 1536 := by decide +kernel
private theorem sF6_24 : SF6 1536 1600 := by decide +kernel
private theorem sF6_25 : SF6 1600 1664 := by decide +kernel
private theorem sF6_26 : SF6 1664 1728 := by decide +kernel
private theorem sF6_27 : SF6 1728 1792 := by decide +kernel
private theorem sF6_28 : SF6 1792 1856 := by decide +kernel
private theorem sF6_29 : SF6 1856 1920 := by decide +kernel
private theorem sF6_30 : SF6 1920 1984 := by decide +kernel
private theorem sF6_31 : SF6 1984 2002 := by decide +kernel
private theorem step_fast_6 : checkRange 0 2002 (checkStepFast 11 32 9 15 rad11_32 quota11_32 stateBankCell panelOnes 6 cBank_6 bank6_11_32) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF6_0, sF6_1, sF6_2, sF6_3, sF6_4, sF6_5, sF6_6, sF6_7, sF6_8, sF6_9, sF6_10, sF6_11, sF6_12, sF6_13, sF6_14, sF6_15, sF6_16, sF6_17, sF6_18, sF6_19, sF6_20, sF6_21, sF6_22, sF6_23, sF6_24, sF6_25, sF6_26, sF6_27, sF6_28, sF6_29, sF6_30, sF6_31, trivial⟩
theorem step_block_6 : checkRange 0 2002 (checkStepAt 11 32 9 rad11_32 quota11_32 stateBankCell sharedEBank panelOnes panelMask 6 bank6_11_32 bank7_11_32) = true :=
 checkStepFast_to_checkStep 11 32 9 15 rad11_32 quota11_32 stateBankCell sharedEBank 6 cBank_6 bank6_11_32 bank7_11_32 checkRankInv9_ok cBank_6_eq cMeta_ok_6 step_fast_6
#print axioms step_block_6
end Uniform2754.ChainDetailed.Product.Cell11_32
