import Uniform2752FinalPProductCell8_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell8_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ8
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_4 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 4 stateBankCell sharedEBank panelOnes panelMask bank5_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 12 0 1
private abbrev cN_4 (i : ℕ) : PairBank := cBank_4.nav 5 i
private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 7 i 32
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
private theorem cBank_4_eq : cBank_4 =
  buildContractBank 8 16 8 7 4 stateBankCell sharedEBank
   panelOnes panelMask bank5_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_4 7 5 32 cBank_4 rfl
  (by decide +kernel)
  ⟨cSub_eq_4_0, cSub_eq_4_1, cSub_eq_4_2, cSub_eq_4_3, cSub_eq_4_4, cSub_eq_4_5, cSub_eq_4_6, cSub_eq_4_7, cSub_eq_4_8, cSub_eq_4_9, cSub_eq_4_10, cSub_eq_4_11, cSub_eq_4_12, cSub_eq_4_13, cSub_eq_4_14, cSub_eq_4_15, cSub_eq_4_16, cSub_eq_4_17, cSub_eq_4_18, cSub_eq_4_19, cSub_eq_4_20, cSub_eq_4_21, cSub_eq_4_22, cSub_eq_4_23, cSub_eq_4_24, cSub_eq_4_25, cSub_eq_4_26, cSub_eq_4_27, cSub_eq_4_28, cSub_eq_4_29, cSub_eq_4_30, cSub_eq_4_31, trivial⟩
private theorem cMeta_ok_4 : checkRange 0 3861 (checkContractMeta 8 16 8 4 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF4 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 4 cBank_4 bank4_8_16)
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
private theorem sF4_20 : SF4 1280 1287 := by decide +kernel
private theorem step_fast_4 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 4 cBank_4 bank4_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF4_0, sF4_1, sF4_2, sF4_3, sF4_4, sF4_5, sF4_6, sF4_7, sF4_8, sF4_9, sF4_10, sF4_11, sF4_12, sF4_13, sF4_14, sF4_15, sF4_16, sF4_17, sF4_18, sF4_19, sF4_20, trivial⟩
theorem step_block_4 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 4 bank4_8_16 bank5_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 4 cBank_4 bank4_8_16 bank5_8_16 checkRankInv8_ok cBank_4_eq cMeta_ok_4 step_fast_4
private abbrev cLeaf_5 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 5 stateBankCell sharedEBank panelOnes panelMask bank6_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 12 0 1
private abbrev cN_5 (i : ℕ) : PairBank := cBank_5.nav 5 i
private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 7 i 32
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
private theorem cBank_5_eq : cBank_5 =
  buildContractBank 8 16 8 7 5 stateBankCell sharedEBank
   panelOnes panelMask bank6_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_5 7 5 32 cBank_5 rfl
  (by decide +kernel)
  ⟨cSub_eq_5_0, cSub_eq_5_1, cSub_eq_5_2, cSub_eq_5_3, cSub_eq_5_4, cSub_eq_5_5, cSub_eq_5_6, cSub_eq_5_7, cSub_eq_5_8, cSub_eq_5_9, cSub_eq_5_10, cSub_eq_5_11, cSub_eq_5_12, cSub_eq_5_13, cSub_eq_5_14, cSub_eq_5_15, cSub_eq_5_16, cSub_eq_5_17, cSub_eq_5_18, cSub_eq_5_19, cSub_eq_5_20, cSub_eq_5_21, cSub_eq_5_22, cSub_eq_5_23, cSub_eq_5_24, cSub_eq_5_25, cSub_eq_5_26, cSub_eq_5_27, cSub_eq_5_28, cSub_eq_5_29, cSub_eq_5_30, cSub_eq_5_31, trivial⟩
private theorem cMeta_ok_5 : checkRange 0 3861 (checkContractMeta 8 16 8 5 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF5 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 5 cBank_5 bank5_8_16)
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
private theorem sF5_20 : SF5 1280 1287 := by decide +kernel
private theorem step_fast_5 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 5 cBank_5 bank5_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF5_0, sF5_1, sF5_2, sF5_3, sF5_4, sF5_5, sF5_6, sF5_7, sF5_8, sF5_9, sF5_10, sF5_11, sF5_12, sF5_13, sF5_14, sF5_15, sF5_16, sF5_17, sF5_18, sF5_19, sF5_20, trivial⟩
theorem step_block_5 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 5 bank5_8_16 bank6_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 5 cBank_5 bank5_8_16 bank6_8_16 checkRankInv8_ok cBank_5_eq cMeta_ok_5 step_fast_5
private abbrev cLeaf_6 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 6 stateBankCell sharedEBank panelOnes panelMask bank7_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_6 : PairBank := eval% PairBank.build cLeaf_6 12 0 1
private abbrev cN_6 (i : ℕ) : PairBank := cBank_6.nav 5 i
private abbrev cE_6 (i : ℕ) : PairBank := PairBank.build cLeaf_6 7 i 32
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
private theorem cBank_6_eq : cBank_6 =
  buildContractBank 8 16 8 7 6 stateBankCell sharedEBank
   panelOnes panelMask bank7_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_6 7 5 32 cBank_6 rfl
  (by decide +kernel)
  ⟨cSub_eq_6_0, cSub_eq_6_1, cSub_eq_6_2, cSub_eq_6_3, cSub_eq_6_4, cSub_eq_6_5, cSub_eq_6_6, cSub_eq_6_7, cSub_eq_6_8, cSub_eq_6_9, cSub_eq_6_10, cSub_eq_6_11, cSub_eq_6_12, cSub_eq_6_13, cSub_eq_6_14, cSub_eq_6_15, cSub_eq_6_16, cSub_eq_6_17, cSub_eq_6_18, cSub_eq_6_19, cSub_eq_6_20, cSub_eq_6_21, cSub_eq_6_22, cSub_eq_6_23, cSub_eq_6_24, cSub_eq_6_25, cSub_eq_6_26, cSub_eq_6_27, cSub_eq_6_28, cSub_eq_6_29, cSub_eq_6_30, cSub_eq_6_31, trivial⟩
private theorem cMeta_ok_6 : checkRange 0 3861 (checkContractMeta 8 16 8 6 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF6 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 6 cBank_6 bank6_8_16)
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
private theorem sF6_20 : SF6 1280 1287 := by decide +kernel
private theorem step_fast_6 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 6 cBank_6 bank6_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF6_0, sF6_1, sF6_2, sF6_3, sF6_4, sF6_5, sF6_6, sF6_7, sF6_8, sF6_9, sF6_10, sF6_11, sF6_12, sF6_13, sF6_14, sF6_15, sF6_16, sF6_17, sF6_18, sF6_19, sF6_20, trivial⟩
theorem step_block_6 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 6 bank6_8_16 bank7_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 6 cBank_6 bank6_8_16 bank7_8_16 checkRankInv8_ok cBank_6_eq cMeta_ok_6 step_fast_6
private abbrev cLeaf_7 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 7 stateBankCell sharedEBank panelOnes panelMask bank8_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 12 0 1
private abbrev cN_7 (i : ℕ) : PairBank := cBank_7.nav 5 i
private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 7 i 32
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
private theorem cBank_7_eq : cBank_7 =
  buildContractBank 8 16 8 7 7 stateBankCell sharedEBank
   panelOnes panelMask bank8_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_7 7 5 32 cBank_7 rfl
  (by decide +kernel)
  ⟨cSub_eq_7_0, cSub_eq_7_1, cSub_eq_7_2, cSub_eq_7_3, cSub_eq_7_4, cSub_eq_7_5, cSub_eq_7_6, cSub_eq_7_7, cSub_eq_7_8, cSub_eq_7_9, cSub_eq_7_10, cSub_eq_7_11, cSub_eq_7_12, cSub_eq_7_13, cSub_eq_7_14, cSub_eq_7_15, cSub_eq_7_16, cSub_eq_7_17, cSub_eq_7_18, cSub_eq_7_19, cSub_eq_7_20, cSub_eq_7_21, cSub_eq_7_22, cSub_eq_7_23, cSub_eq_7_24, cSub_eq_7_25, cSub_eq_7_26, cSub_eq_7_27, cSub_eq_7_28, cSub_eq_7_29, cSub_eq_7_30, cSub_eq_7_31, trivial⟩
private theorem cMeta_ok_7 : checkRange 0 3861 (checkContractMeta 8 16 8 7 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF7 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 7 cBank_7 bank7_8_16)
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
private theorem sF7_20 : SF7 1280 1287 := by decide +kernel
private theorem step_fast_7 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 7 cBank_7 bank7_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF7_0, sF7_1, sF7_2, sF7_3, sF7_4, sF7_5, sF7_6, sF7_7, sF7_8, sF7_9, sF7_10, sF7_11, sF7_12, sF7_13, sF7_14, sF7_15, sF7_16, sF7_17, sF7_18, sF7_19, sF7_20, trivial⟩
theorem step_block_7 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 7 bank7_8_16 bank8_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 7 cBank_7 bank7_8_16 bank8_8_16 checkRankInv8_ok cBank_7_eq cMeta_ok_7 step_fast_7
#print axioms step_block_4
#print axioms step_block_5
#print axioms step_block_6
#print axioms step_block_7
end Uniform2754.ChainDetailed.Product.Cell8_16
