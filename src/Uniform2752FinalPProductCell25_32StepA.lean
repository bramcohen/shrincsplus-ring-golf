import Uniform2752FinalPProductCell25_32Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell25_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ25
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_0 : PairBank := eval% PairBank.build (contractLeaf 25 32 9 15 0 stateBankCell sharedEBank panelOnes panelMask bank1_25_32) 13 0 1
private theorem cBank_0_eq : cBank_0 =
 buildContractBank 25 32 9 15 0 stateBankCell sharedEBank
  panelOnes panelMask bank1_25_32 := by decide +kernel
private theorem cMeta_ok_0 : checkRange 0 6006 (checkContractMeta 25 32 9 0 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF0 : ℕ → Bool := (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 0 cBank_0 bank0_25_32)
private abbrev SF0 (a b : ℕ) : Prop := checkRange a b PF0 = true
private theorem sF0_0 : SF0 0 64 := by decide +kernel
private theorem sF0_1 : SF0 64 128 := by decide +kernel
private theorem sF0_2 : SF0 128 192 := by decide +kernel
private theorem sF0_3 : SF0 192 256 := by decide +kernel
private theorem sF0_4 : SF0 256 320 := by decide +kernel
private theorem sF0_5 : SF0 320 384 := by decide +kernel
private theorem sF0_6 : SF0 384 448 := by decide +kernel
private theorem sF0_7 : SF0 448 512 := by decide +kernel
private theorem sF0_8 : SF0 512 576 := by decide +kernel
private theorem sF0_9 : SF0 576 640 := by decide +kernel
private theorem sF0_10 : SF0 640 704 := by decide +kernel
private theorem sF0_11 : SF0 704 768 := by decide +kernel
private theorem sF0_12 : SF0 768 832 := by decide +kernel
private theorem sF0_13 : SF0 832 896 := by decide +kernel
private theorem sF0_14 : SF0 896 960 := by decide +kernel
private theorem sF0_15 : SF0 960 1024 := by decide +kernel
private theorem sF0_16 : SF0 1024 1088 := by decide +kernel
private theorem sF0_17 : SF0 1088 1152 := by decide +kernel
private theorem sF0_18 : SF0 1152 1216 := by decide +kernel
private theorem sF0_19 : SF0 1216 1280 := by decide +kernel
private theorem sF0_20 : SF0 1280 1344 := by decide +kernel
private theorem sF0_21 : SF0 1344 1408 := by decide +kernel
private theorem sF0_22 : SF0 1408 1472 := by decide +kernel
private theorem sF0_23 : SF0 1472 1536 := by decide +kernel
private theorem sF0_24 : SF0 1536 1600 := by decide +kernel
private theorem sF0_25 : SF0 1600 1664 := by decide +kernel
private theorem sF0_26 : SF0 1664 1728 := by decide +kernel
private theorem sF0_27 : SF0 1728 1792 := by decide +kernel
private theorem sF0_28 : SF0 1792 1856 := by decide +kernel
private theorem sF0_29 : SF0 1856 1920 := by decide +kernel
private theorem sF0_30 : SF0 1920 1984 := by decide +kernel
private theorem sF0_31 : SF0 1984 2002 := by decide +kernel
private theorem step_fast_0 : checkRange 0 2002 (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 0 cBank_0 bank0_25_32) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF0_0, sF0_1, sF0_2, sF0_3, sF0_4, sF0_5, sF0_6, sF0_7, sF0_8, sF0_9, sF0_10, sF0_11, sF0_12, sF0_13, sF0_14, sF0_15, sF0_16, sF0_17, sF0_18, sF0_19, sF0_20, sF0_21, sF0_22, sF0_23, sF0_24, sF0_25, sF0_26, sF0_27, sF0_28, sF0_29, sF0_30, sF0_31, trivial⟩
theorem step_block_0 : checkRange 0 2002 (checkStepAt 25 32 9 rad25_32 quota25_32 stateBankCell sharedEBank panelOnes panelMask 0 bank0_25_32 bank1_25_32) = true :=
 checkStepFast_to_checkStep 25 32 9 15 rad25_32 quota25_32 stateBankCell sharedEBank 0 cBank_0 bank0_25_32 bank1_25_32 checkRankInv9_ok cBank_0_eq cMeta_ok_0 step_fast_0
private abbrev cLeaf_1 : ℕ → ℕ × ℕ := contractLeaf 25 32 9 15 1 stateBankCell sharedEBank panelOnes panelMask bank2_25_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_1 : PairBank := eval% PairBank.build cLeaf_1 13 0 1
private abbrev cN_1 (i : ℕ) : PairBank := cBank_1.nav 3 i
private abbrev cE_1 (i : ℕ) : PairBank := PairBank.build cLeaf_1 10 i 8
private theorem cSub_eq_1_0 : cN_1 0 = cE_1 0 := by decide +kernel
private theorem cSub_eq_1_1 : cN_1 1 = cE_1 1 := by decide +kernel
private theorem cSub_eq_1_2 : cN_1 2 = cE_1 2 := by decide +kernel
private theorem cSub_eq_1_3 : cN_1 3 = cE_1 3 := by decide +kernel
private theorem cSub_eq_1_4 : cN_1 4 = cE_1 4 := by decide +kernel
private theorem cSub_eq_1_5 : cN_1 5 = cE_1 5 := by decide +kernel
private theorem cSub_eq_1_6 : cN_1 6 = cE_1 6 := by decide +kernel
private theorem cSub_eq_1_7 : cN_1 7 = cE_1 7 := by decide +kernel
private theorem cBank_1_eq : cBank_1 =
  buildContractBank 25 32 9 15 1 stateBankCell sharedEBank
   panelOnes panelMask bank2_25_32 :=
 PairBank.eq_build_of_navOK cLeaf_1 10 3 8 cBank_1 rfl
  (by decide +kernel)
  ⟨cSub_eq_1_0, cSub_eq_1_1, cSub_eq_1_2, cSub_eq_1_3, cSub_eq_1_4, cSub_eq_1_5, cSub_eq_1_6, cSub_eq_1_7, trivial⟩
private theorem cMeta_ok_1 : checkRange 0 6006 (checkContractMeta 25 32 9 1 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF1 : ℕ → Bool := (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 1 cBank_1 bank1_25_32)
private abbrev SF1 (a b : ℕ) : Prop := checkRange a b PF1 = true
private theorem sF1_0 : SF1 0 64 := by decide +kernel
private theorem sF1_1 : SF1 64 128 := by decide +kernel
private theorem sF1_2 : SF1 128 192 := by decide +kernel
private theorem sF1_3 : SF1 192 256 := by decide +kernel
private theorem sF1_4 : SF1 256 320 := by decide +kernel
private theorem sF1_5 : SF1 320 384 := by decide +kernel
private theorem sF1_6 : SF1 384 448 := by decide +kernel
private theorem sF1_7 : SF1 448 512 := by decide +kernel
private theorem sF1_8 : SF1 512 576 := by decide +kernel
private theorem sF1_9 : SF1 576 640 := by decide +kernel
private theorem sF1_10 : SF1 640 704 := by decide +kernel
private theorem sF1_11 : SF1 704 768 := by decide +kernel
private theorem sF1_12 : SF1 768 832 := by decide +kernel
private theorem sF1_13 : SF1 832 896 := by decide +kernel
private theorem sF1_14 : SF1 896 960 := by decide +kernel
private theorem sF1_15 : SF1 960 1024 := by decide +kernel
private theorem sF1_16 : SF1 1024 1088 := by decide +kernel
private theorem sF1_17 : SF1 1088 1152 := by decide +kernel
private theorem sF1_18 : SF1 1152 1216 := by decide +kernel
private theorem sF1_19 : SF1 1216 1280 := by decide +kernel
private theorem sF1_20 : SF1 1280 1344 := by decide +kernel
private theorem sF1_21 : SF1 1344 1408 := by decide +kernel
private theorem sF1_22 : SF1 1408 1472 := by decide +kernel
private theorem sF1_23 : SF1 1472 1536 := by decide +kernel
private theorem sF1_24 : SF1 1536 1600 := by decide +kernel
private theorem sF1_25 : SF1 1600 1664 := by decide +kernel
private theorem sF1_26 : SF1 1664 1728 := by decide +kernel
private theorem sF1_27 : SF1 1728 1792 := by decide +kernel
private theorem sF1_28 : SF1 1792 1856 := by decide +kernel
private theorem sF1_29 : SF1 1856 1920 := by decide +kernel
private theorem sF1_30 : SF1 1920 1984 := by decide +kernel
private theorem sF1_31 : SF1 1984 2002 := by decide +kernel
private theorem step_fast_1 : checkRange 0 2002 (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 1 cBank_1 bank1_25_32) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF1_0, sF1_1, sF1_2, sF1_3, sF1_4, sF1_5, sF1_6, sF1_7, sF1_8, sF1_9, sF1_10, sF1_11, sF1_12, sF1_13, sF1_14, sF1_15, sF1_16, sF1_17, sF1_18, sF1_19, sF1_20, sF1_21, sF1_22, sF1_23, sF1_24, sF1_25, sF1_26, sF1_27, sF1_28, sF1_29, sF1_30, sF1_31, trivial⟩
theorem step_block_1 : checkRange 0 2002 (checkStepAt 25 32 9 rad25_32 quota25_32 stateBankCell sharedEBank panelOnes panelMask 1 bank1_25_32 bank2_25_32) = true :=
 checkStepFast_to_checkStep 25 32 9 15 rad25_32 quota25_32 stateBankCell sharedEBank 1 cBank_1 bank1_25_32 bank2_25_32 checkRankInv9_ok cBank_1_eq cMeta_ok_1 step_fast_1
private abbrev cLeaf_2 : ℕ → ℕ × ℕ := contractLeaf 25 32 9 15 2 stateBankCell sharedEBank panelOnes panelMask bank3_25_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_2 : PairBank := eval% PairBank.build cLeaf_2 13 0 1
private abbrev cN_2 (i : ℕ) : PairBank := cBank_2.nav 6 i
private abbrev cE_2 (i : ℕ) : PairBank := PairBank.build cLeaf_2 7 i 64
private theorem cSub_eq_2_0 : cN_2 0 = cE_2 0 := by decide +kernel
private theorem cSub_eq_2_1 : cN_2 1 = cE_2 1 := by decide +kernel
private theorem cSub_eq_2_2 : cN_2 2 = cE_2 2 := by decide +kernel
private theorem cSub_eq_2_3 : cN_2 3 = cE_2 3 := by decide +kernel
private theorem cSub_eq_2_4 : cN_2 4 = cE_2 4 := by decide +kernel
private theorem cSub_eq_2_5 : cN_2 5 = cE_2 5 := by decide +kernel
private theorem cSub_eq_2_6 : cN_2 6 = cE_2 6 := by decide +kernel
private theorem cSub_eq_2_7 : cN_2 7 = cE_2 7 := by decide +kernel
private theorem cSub_eq_2_8 : cN_2 8 = cE_2 8 := by decide +kernel
private theorem cSub_eq_2_9 : cN_2 9 = cE_2 9 := by decide +kernel
private theorem cSub_eq_2_10 : cN_2 10 = cE_2 10 := by decide +kernel
private theorem cSub_eq_2_11 : cN_2 11 = cE_2 11 := by decide +kernel
private theorem cSub_eq_2_12 : cN_2 12 = cE_2 12 := by decide +kernel
private theorem cSub_eq_2_13 : cN_2 13 = cE_2 13 := by decide +kernel
private theorem cSub_eq_2_14 : cN_2 14 = cE_2 14 := by decide +kernel
private theorem cSub_eq_2_15 : cN_2 15 = cE_2 15 := by decide +kernel
private theorem cSub_eq_2_16 : cN_2 16 = cE_2 16 := by decide +kernel
private theorem cSub_eq_2_17 : cN_2 17 = cE_2 17 := by decide +kernel
private theorem cSub_eq_2_18 : cN_2 18 = cE_2 18 := by decide +kernel
private theorem cSub_eq_2_19 : cN_2 19 = cE_2 19 := by decide +kernel
private theorem cSub_eq_2_20 : cN_2 20 = cE_2 20 := by decide +kernel
private theorem cSub_eq_2_21 : cN_2 21 = cE_2 21 := by decide +kernel
private theorem cSub_eq_2_22 : cN_2 22 = cE_2 22 := by decide +kernel
private theorem cSub_eq_2_23 : cN_2 23 = cE_2 23 := by decide +kernel
private theorem cSub_eq_2_24 : cN_2 24 = cE_2 24 := by decide +kernel
private theorem cSub_eq_2_25 : cN_2 25 = cE_2 25 := by decide +kernel
private theorem cSub_eq_2_26 : cN_2 26 = cE_2 26 := by decide +kernel
private theorem cSub_eq_2_27 : cN_2 27 = cE_2 27 := by decide +kernel
private theorem cSub_eq_2_28 : cN_2 28 = cE_2 28 := by decide +kernel
private theorem cSub_eq_2_29 : cN_2 29 = cE_2 29 := by decide +kernel
private theorem cSub_eq_2_30 : cN_2 30 = cE_2 30 := by decide +kernel
private theorem cSub_eq_2_31 : cN_2 31 = cE_2 31 := by decide +kernel
private theorem cSub_eq_2_32 : cN_2 32 = cE_2 32 := by decide +kernel
private theorem cSub_eq_2_33 : cN_2 33 = cE_2 33 := by decide +kernel
private theorem cSub_eq_2_34 : cN_2 34 = cE_2 34 := by decide +kernel
private theorem cSub_eq_2_35 : cN_2 35 = cE_2 35 := by decide +kernel
private theorem cSub_eq_2_36 : cN_2 36 = cE_2 36 := by decide +kernel
private theorem cSub_eq_2_37 : cN_2 37 = cE_2 37 := by decide +kernel
private theorem cSub_eq_2_38 : cN_2 38 = cE_2 38 := by decide +kernel
private theorem cSub_eq_2_39 : cN_2 39 = cE_2 39 := by decide +kernel
private theorem cSub_eq_2_40 : cN_2 40 = cE_2 40 := by decide +kernel
private theorem cSub_eq_2_41 : cN_2 41 = cE_2 41 := by decide +kernel
private theorem cSub_eq_2_42 : cN_2 42 = cE_2 42 := by decide +kernel
private theorem cSub_eq_2_43 : cN_2 43 = cE_2 43 := by decide +kernel
private theorem cSub_eq_2_44 : cN_2 44 = cE_2 44 := by decide +kernel
private theorem cSub_eq_2_45 : cN_2 45 = cE_2 45 := by decide +kernel
private theorem cSub_eq_2_46 : cN_2 46 = cE_2 46 := by decide +kernel
private theorem cSub_eq_2_47 : cN_2 47 = cE_2 47 := by decide +kernel
private theorem cSub_eq_2_48 : cN_2 48 = cE_2 48 := by decide +kernel
private theorem cSub_eq_2_49 : cN_2 49 = cE_2 49 := by decide +kernel
private theorem cSub_eq_2_50 : cN_2 50 = cE_2 50 := by decide +kernel
private theorem cSub_eq_2_51 : cN_2 51 = cE_2 51 := by decide +kernel
private theorem cSub_eq_2_52 : cN_2 52 = cE_2 52 := by decide +kernel
private theorem cSub_eq_2_53 : cN_2 53 = cE_2 53 := by decide +kernel
private theorem cSub_eq_2_54 : cN_2 54 = cE_2 54 := by decide +kernel
private theorem cSub_eq_2_55 : cN_2 55 = cE_2 55 := by decide +kernel
private theorem cSub_eq_2_56 : cN_2 56 = cE_2 56 := by decide +kernel
private theorem cSub_eq_2_57 : cN_2 57 = cE_2 57 := by decide +kernel
private theorem cSub_eq_2_58 : cN_2 58 = cE_2 58 := by decide +kernel
private theorem cSub_eq_2_59 : cN_2 59 = cE_2 59 := by decide +kernel
private theorem cSub_eq_2_60 : cN_2 60 = cE_2 60 := by decide +kernel
private theorem cSub_eq_2_61 : cN_2 61 = cE_2 61 := by decide +kernel
private theorem cSub_eq_2_62 : cN_2 62 = cE_2 62 := by decide +kernel
private theorem cSub_eq_2_63 : cN_2 63 = cE_2 63 := by decide +kernel
private theorem cBank_2_eq : cBank_2 =
  buildContractBank 25 32 9 15 2 stateBankCell sharedEBank
   panelOnes panelMask bank3_25_32 :=
 PairBank.eq_build_of_navOK cLeaf_2 7 6 64 cBank_2 rfl
  (by decide +kernel)
  ⟨cSub_eq_2_0, cSub_eq_2_1, cSub_eq_2_2, cSub_eq_2_3, cSub_eq_2_4, cSub_eq_2_5, cSub_eq_2_6, cSub_eq_2_7, cSub_eq_2_8, cSub_eq_2_9, cSub_eq_2_10, cSub_eq_2_11, cSub_eq_2_12, cSub_eq_2_13, cSub_eq_2_14, cSub_eq_2_15, cSub_eq_2_16, cSub_eq_2_17, cSub_eq_2_18, cSub_eq_2_19, cSub_eq_2_20, cSub_eq_2_21, cSub_eq_2_22, cSub_eq_2_23, cSub_eq_2_24, cSub_eq_2_25, cSub_eq_2_26, cSub_eq_2_27, cSub_eq_2_28, cSub_eq_2_29, cSub_eq_2_30, cSub_eq_2_31, cSub_eq_2_32, cSub_eq_2_33, cSub_eq_2_34, cSub_eq_2_35, cSub_eq_2_36, cSub_eq_2_37, cSub_eq_2_38, cSub_eq_2_39, cSub_eq_2_40, cSub_eq_2_41, cSub_eq_2_42, cSub_eq_2_43, cSub_eq_2_44, cSub_eq_2_45, cSub_eq_2_46, cSub_eq_2_47, cSub_eq_2_48, cSub_eq_2_49, cSub_eq_2_50, cSub_eq_2_51, cSub_eq_2_52, cSub_eq_2_53, cSub_eq_2_54, cSub_eq_2_55, cSub_eq_2_56, cSub_eq_2_57, cSub_eq_2_58, cSub_eq_2_59, cSub_eq_2_60, cSub_eq_2_61, cSub_eq_2_62, cSub_eq_2_63, trivial⟩
private theorem cMeta_ok_2 : checkRange 0 6006 (checkContractMeta 25 32 9 2 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF2 : ℕ → Bool := (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 2 cBank_2 bank2_25_32)
private abbrev SF2 (a b : ℕ) : Prop := checkRange a b PF2 = true
private theorem sF2_0 : SF2 0 64 := by decide +kernel
private theorem sF2_1 : SF2 64 128 := by decide +kernel
private theorem sF2_2 : SF2 128 192 := by decide +kernel
private theorem sF2_3 : SF2 192 256 := by decide +kernel
private theorem sF2_4 : SF2 256 320 := by decide +kernel
private theorem sF2_5 : SF2 320 384 := by decide +kernel
private theorem sF2_6 : SF2 384 448 := by decide +kernel
private theorem sF2_7 : SF2 448 512 := by decide +kernel
private theorem sF2_8 : SF2 512 576 := by decide +kernel
private theorem sF2_9 : SF2 576 640 := by decide +kernel
private theorem sF2_10 : SF2 640 704 := by decide +kernel
private theorem sF2_11 : SF2 704 768 := by decide +kernel
private theorem sF2_12 : SF2 768 832 := by decide +kernel
private theorem sF2_13 : SF2 832 896 := by decide +kernel
private theorem sF2_14 : SF2 896 960 := by decide +kernel
private theorem sF2_15 : SF2 960 1024 := by decide +kernel
private theorem sF2_16 : SF2 1024 1088 := by decide +kernel
private theorem sF2_17 : SF2 1088 1152 := by decide +kernel
private theorem sF2_18 : SF2 1152 1216 := by decide +kernel
private theorem sF2_19 : SF2 1216 1280 := by decide +kernel
private theorem sF2_20 : SF2 1280 1344 := by decide +kernel
private theorem sF2_21 : SF2 1344 1408 := by decide +kernel
private theorem sF2_22 : SF2 1408 1472 := by decide +kernel
private theorem sF2_23 : SF2 1472 1536 := by decide +kernel
private theorem sF2_24 : SF2 1536 1600 := by decide +kernel
private theorem sF2_25 : SF2 1600 1664 := by decide +kernel
private theorem sF2_26 : SF2 1664 1728 := by decide +kernel
private theorem sF2_27 : SF2 1728 1792 := by decide +kernel
private theorem sF2_28 : SF2 1792 1856 := by decide +kernel
private theorem sF2_29 : SF2 1856 1920 := by decide +kernel
private theorem sF2_30 : SF2 1920 1984 := by decide +kernel
private theorem sF2_31 : SF2 1984 2002 := by decide +kernel
private theorem step_fast_2 : checkRange 0 2002 (checkStepFast 25 32 9 15 rad25_32 quota25_32 stateBankCell panelOnes 2 cBank_2 bank2_25_32) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1344, 1408, 1472, 1536, 1600, 1664, 1728, 1792, 1856, 1920, 1984, 2002] 0 (by decide)
  ⟨sF2_0, sF2_1, sF2_2, sF2_3, sF2_4, sF2_5, sF2_6, sF2_7, sF2_8, sF2_9, sF2_10, sF2_11, sF2_12, sF2_13, sF2_14, sF2_15, sF2_16, sF2_17, sF2_18, sF2_19, sF2_20, sF2_21, sF2_22, sF2_23, sF2_24, sF2_25, sF2_26, sF2_27, sF2_28, sF2_29, sF2_30, sF2_31, trivial⟩
theorem step_block_2 : checkRange 0 2002 (checkStepAt 25 32 9 rad25_32 quota25_32 stateBankCell sharedEBank panelOnes panelMask 2 bank2_25_32 bank3_25_32) = true :=
 checkStepFast_to_checkStep 25 32 9 15 rad25_32 quota25_32 stateBankCell sharedEBank 2 cBank_2 bank2_25_32 bank3_25_32 checkRankInv9_ok cBank_2_eq cMeta_ok_2 step_fast_2
#print axioms step_block_0
#print axioms step_block_1
#print axioms step_block_2
end Uniform2754.ChainDetailed.Product.Cell25_32
