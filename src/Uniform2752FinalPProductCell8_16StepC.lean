import Uniform2752FinalPProductCell8_16Defs
import Uniform2752FinalPProductGBankQ8A
import Uniform2752FinalPProductGBankQ8B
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
private abbrev cLeaf_8 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 8 stateBankCell sharedEBank panelOnes panelMask bank9_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_8 : PairBank := eval% PairBank.build cLeaf_8 12 0 1
private abbrev cN_8 (i : ℕ) : PairBank := cBank_8.nav 5 i
private abbrev cE_8 (i : ℕ) : PairBank := PairBank.build cLeaf_8 7 i 32
private theorem cSub_eq_8_0 : cN_8 0 = cE_8 0 := by decide +kernel
private theorem cSub_eq_8_1 : cN_8 1 = cE_8 1 := by decide +kernel
private theorem cSub_eq_8_2 : cN_8 2 = cE_8 2 := by decide +kernel
private theorem cSub_eq_8_3 : cN_8 3 = cE_8 3 := by decide +kernel
private theorem cSub_eq_8_4 : cN_8 4 = cE_8 4 := by decide +kernel
private theorem cSub_eq_8_5 : cN_8 5 = cE_8 5 := by decide +kernel
private theorem cSub_eq_8_6 : cN_8 6 = cE_8 6 := by decide +kernel
private theorem cSub_eq_8_7 : cN_8 7 = cE_8 7 := by decide +kernel
private theorem cSub_eq_8_8 : cN_8 8 = cE_8 8 := by decide +kernel
private theorem cSub_eq_8_9 : cN_8 9 = cE_8 9 := by decide +kernel
private theorem cSub_eq_8_10 : cN_8 10 = cE_8 10 := by decide +kernel
private theorem cSub_eq_8_11 : cN_8 11 = cE_8 11 := by decide +kernel
private theorem cSub_eq_8_12 : cN_8 12 = cE_8 12 := by decide +kernel
private theorem cSub_eq_8_13 : cN_8 13 = cE_8 13 := by decide +kernel
private theorem cSub_eq_8_14 : cN_8 14 = cE_8 14 := by decide +kernel
private theorem cSub_eq_8_15 : cN_8 15 = cE_8 15 := by decide +kernel
private theorem cSub_eq_8_16 : cN_8 16 = cE_8 16 := by decide +kernel
private theorem cSub_eq_8_17 : cN_8 17 = cE_8 17 := by decide +kernel
private theorem cSub_eq_8_18 : cN_8 18 = cE_8 18 := by decide +kernel
private theorem cSub_eq_8_19 : cN_8 19 = cE_8 19 := by decide +kernel
private theorem cSub_eq_8_20 : cN_8 20 = cE_8 20 := by decide +kernel
private theorem cSub_eq_8_21 : cN_8 21 = cE_8 21 := by decide +kernel
private theorem cSub_eq_8_22 : cN_8 22 = cE_8 22 := by decide +kernel
private theorem cSub_eq_8_23 : cN_8 23 = cE_8 23 := by decide +kernel
private theorem cSub_eq_8_24 : cN_8 24 = cE_8 24 := by decide +kernel
private theorem cSub_eq_8_25 : cN_8 25 = cE_8 25 := by decide +kernel
private theorem cSub_eq_8_26 : cN_8 26 = cE_8 26 := by decide +kernel
private theorem cSub_eq_8_27 : cN_8 27 = cE_8 27 := by decide +kernel
private theorem cSub_eq_8_28 : cN_8 28 = cE_8 28 := by decide +kernel
private theorem cSub_eq_8_29 : cN_8 29 = cE_8 29 := by decide +kernel
private theorem cSub_eq_8_30 : cN_8 30 = cE_8 30 := by decide +kernel
private theorem cSub_eq_8_31 : cN_8 31 = cE_8 31 := by decide +kernel
private theorem cBank_8_eq : cBank_8 =
  buildContractBank 8 16 8 7 8 stateBankCell sharedEBank
   panelOnes panelMask bank9_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_8 7 5 32 cBank_8 rfl
  (by decide +kernel)
  ⟨cSub_eq_8_0, cSub_eq_8_1, cSub_eq_8_2, cSub_eq_8_3, cSub_eq_8_4, cSub_eq_8_5, cSub_eq_8_6, cSub_eq_8_7, cSub_eq_8_8, cSub_eq_8_9, cSub_eq_8_10, cSub_eq_8_11, cSub_eq_8_12, cSub_eq_8_13, cSub_eq_8_14, cSub_eq_8_15, cSub_eq_8_16, cSub_eq_8_17, cSub_eq_8_18, cSub_eq_8_19, cSub_eq_8_20, cSub_eq_8_21, cSub_eq_8_22, cSub_eq_8_23, cSub_eq_8_24, cSub_eq_8_25, cSub_eq_8_26, cSub_eq_8_27, cSub_eq_8_28, cSub_eq_8_29, cSub_eq_8_30, cSub_eq_8_31, trivial⟩
private theorem cMeta_ok_8 : checkRange 0 3861 (checkContractMeta 8 16 8 8 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF8 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 8 cBank_8 bank8_8_16)
private abbrev SF8 (a b : ℕ) : Prop := checkRange a b PF8 = true
private theorem sF8_0 : SF8 0 64 := by decide +kernel
private theorem sF8_1 : SF8 64 128 := by decide +kernel
private theorem sF8_2 : SF8 128 192 := by decide +kernel
private theorem sF8_3 : SF8 192 256 := by decide +kernel
private theorem sF8_4 : SF8 256 320 := by decide +kernel
private theorem sF8_5 : SF8 320 384 := by decide +kernel
private theorem sF8_6 : SF8 384 448 := by decide +kernel
private theorem sF8_7 : SF8 448 512 := by decide +kernel
private theorem sF8_8 : SF8 512 576 := by decide +kernel
private theorem sF8_9 : SF8 576 640 := by decide +kernel
private theorem sF8_10 : SF8 640 704 := by decide +kernel
private theorem sF8_11 : SF8 704 768 := by decide +kernel
private theorem sF8_12 : SF8 768 832 := by decide +kernel
private theorem sF8_13 : SF8 832 896 := by decide +kernel
private theorem sF8_14 : SF8 896 960 := by decide +kernel
private theorem sF8_15 : SF8 960 1024 := by decide +kernel
private theorem sF8_16 : SF8 1024 1088 := by decide +kernel
private theorem sF8_17 : SF8 1088 1152 := by decide +kernel
private theorem sF8_18 : SF8 1152 1216 := by decide +kernel
private theorem sF8_19 : SF8 1216 1280 := by decide +kernel
private theorem sF8_20 : SF8 1280 1287 := by decide +kernel
private theorem step_fast_8 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 8 cBank_8 bank8_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF8_0, sF8_1, sF8_2, sF8_3, sF8_4, sF8_5, sF8_6, sF8_7, sF8_8, sF8_9, sF8_10, sF8_11, sF8_12, sF8_13, sF8_14, sF8_15, sF8_16, sF8_17, sF8_18, sF8_19, sF8_20, trivial⟩
theorem step_block_8 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 8 bank8_8_16 bank9_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 8 cBank_8 bank8_8_16 bank9_8_16 checkRankInv8_ok cBank_8_eq cMeta_ok_8 step_fast_8
private abbrev cLeaf_9 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 9 stateBankCell sharedEBank panelOnes panelMask bank10_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_9 : PairBank := eval% PairBank.build cLeaf_9 12 0 1
private abbrev cN_9 (i : ℕ) : PairBank := cBank_9.nav 5 i
private abbrev cE_9 (i : ℕ) : PairBank := PairBank.build cLeaf_9 7 i 32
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
private theorem cBank_9_eq : cBank_9 =
  buildContractBank 8 16 8 7 9 stateBankCell sharedEBank
   panelOnes panelMask bank10_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_9 7 5 32 cBank_9 rfl
  (by decide +kernel)
  ⟨cSub_eq_9_0, cSub_eq_9_1, cSub_eq_9_2, cSub_eq_9_3, cSub_eq_9_4, cSub_eq_9_5, cSub_eq_9_6, cSub_eq_9_7, cSub_eq_9_8, cSub_eq_9_9, cSub_eq_9_10, cSub_eq_9_11, cSub_eq_9_12, cSub_eq_9_13, cSub_eq_9_14, cSub_eq_9_15, cSub_eq_9_16, cSub_eq_9_17, cSub_eq_9_18, cSub_eq_9_19, cSub_eq_9_20, cSub_eq_9_21, cSub_eq_9_22, cSub_eq_9_23, cSub_eq_9_24, cSub_eq_9_25, cSub_eq_9_26, cSub_eq_9_27, cSub_eq_9_28, cSub_eq_9_29, cSub_eq_9_30, cSub_eq_9_31, trivial⟩
private theorem cMeta_ok_9 : checkRange 0 3861 (checkContractMeta 8 16 8 9 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF9 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 9 cBank_9 bank9_8_16)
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
private theorem sF9_20 : SF9 1280 1287 := by decide +kernel
private theorem step_fast_9 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 9 cBank_9 bank9_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF9_0, sF9_1, sF9_2, sF9_3, sF9_4, sF9_5, sF9_6, sF9_7, sF9_8, sF9_9, sF9_10, sF9_11, sF9_12, sF9_13, sF9_14, sF9_15, sF9_16, sF9_17, sF9_18, sF9_19, sF9_20, trivial⟩
theorem step_block_9 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 9 bank9_8_16 bank10_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 9 cBank_9 bank9_8_16 bank10_8_16 checkRankInv8_ok cBank_9_eq cMeta_ok_9 step_fast_9
private abbrev cLeaf_10 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 10 stateBankCell sharedEBank panelOnes panelMask bank11_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_10 : PairBank := eval% PairBank.build cLeaf_10 12 0 1
private abbrev cN_10 (i : ℕ) : PairBank := cBank_10.nav 5 i
private abbrev cE_10 (i : ℕ) : PairBank := PairBank.build cLeaf_10 7 i 32
private theorem cSub_eq_10_0 : cN_10 0 = cE_10 0 := by decide +kernel
private theorem cSub_eq_10_1 : cN_10 1 = cE_10 1 := by decide +kernel
private theorem cSub_eq_10_2 : cN_10 2 = cE_10 2 := by decide +kernel
private theorem cSub_eq_10_3 : cN_10 3 = cE_10 3 := by decide +kernel
private theorem cSub_eq_10_4 : cN_10 4 = cE_10 4 := by decide +kernel
private theorem cSub_eq_10_5 : cN_10 5 = cE_10 5 := by decide +kernel
private theorem cSub_eq_10_6 : cN_10 6 = cE_10 6 := by decide +kernel
private theorem cSub_eq_10_7 : cN_10 7 = cE_10 7 := by decide +kernel
private theorem cSub_eq_10_8 : cN_10 8 = cE_10 8 := by decide +kernel
private theorem cSub_eq_10_9 : cN_10 9 = cE_10 9 := by decide +kernel
private theorem cSub_eq_10_10 : cN_10 10 = cE_10 10 := by decide +kernel
private theorem cSub_eq_10_11 : cN_10 11 = cE_10 11 := by decide +kernel
private theorem cSub_eq_10_12 : cN_10 12 = cE_10 12 := by decide +kernel
private theorem cSub_eq_10_13 : cN_10 13 = cE_10 13 := by decide +kernel
private theorem cSub_eq_10_14 : cN_10 14 = cE_10 14 := by decide +kernel
private theorem cSub_eq_10_15 : cN_10 15 = cE_10 15 := by decide +kernel
private theorem cSub_eq_10_16 : cN_10 16 = cE_10 16 := by decide +kernel
private theorem cSub_eq_10_17 : cN_10 17 = cE_10 17 := by decide +kernel
private theorem cSub_eq_10_18 : cN_10 18 = cE_10 18 := by decide +kernel
private theorem cSub_eq_10_19 : cN_10 19 = cE_10 19 := by decide +kernel
private theorem cSub_eq_10_20 : cN_10 20 = cE_10 20 := by decide +kernel
private theorem cSub_eq_10_21 : cN_10 21 = cE_10 21 := by decide +kernel
private theorem cSub_eq_10_22 : cN_10 22 = cE_10 22 := by decide +kernel
private theorem cSub_eq_10_23 : cN_10 23 = cE_10 23 := by decide +kernel
private theorem cSub_eq_10_24 : cN_10 24 = cE_10 24 := by decide +kernel
private theorem cSub_eq_10_25 : cN_10 25 = cE_10 25 := by decide +kernel
private theorem cSub_eq_10_26 : cN_10 26 = cE_10 26 := by decide +kernel
private theorem cSub_eq_10_27 : cN_10 27 = cE_10 27 := by decide +kernel
private theorem cSub_eq_10_28 : cN_10 28 = cE_10 28 := by decide +kernel
private theorem cSub_eq_10_29 : cN_10 29 = cE_10 29 := by decide +kernel
private theorem cSub_eq_10_30 : cN_10 30 = cE_10 30 := by decide +kernel
private theorem cSub_eq_10_31 : cN_10 31 = cE_10 31 := by decide +kernel
private theorem cBank_10_eq : cBank_10 =
  buildContractBank 8 16 8 7 10 stateBankCell sharedEBank
   panelOnes panelMask bank11_8_16 :=
 PairBank.eq_build_of_navOK cLeaf_10 7 5 32 cBank_10 rfl
  (by decide +kernel)
  ⟨cSub_eq_10_0, cSub_eq_10_1, cSub_eq_10_2, cSub_eq_10_3, cSub_eq_10_4, cSub_eq_10_5, cSub_eq_10_6, cSub_eq_10_7, cSub_eq_10_8, cSub_eq_10_9, cSub_eq_10_10, cSub_eq_10_11, cSub_eq_10_12, cSub_eq_10_13, cSub_eq_10_14, cSub_eq_10_15, cSub_eq_10_16, cSub_eq_10_17, cSub_eq_10_18, cSub_eq_10_19, cSub_eq_10_20, cSub_eq_10_21, cSub_eq_10_22, cSub_eq_10_23, cSub_eq_10_24, cSub_eq_10_25, cSub_eq_10_26, cSub_eq_10_27, cSub_eq_10_28, cSub_eq_10_29, cSub_eq_10_30, cSub_eq_10_31, trivial⟩
private theorem cMeta_ok_10 : checkRange 0 3861 (checkContractMeta 8 16 8 10 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF10 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 10 cBank_10 bank10_8_16)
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
private theorem sF10_20 : SF10 1280 1287 := by decide +kernel
private theorem step_fast_10 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 10 cBank_10 bank10_8_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
  ⟨sF10_0, sF10_1, sF10_2, sF10_3, sF10_4, sF10_5, sF10_6, sF10_7, sF10_8, sF10_9, sF10_10, sF10_11, sF10_12, sF10_13, sF10_14, sF10_15, sF10_16, sF10_17, sF10_18, sF10_19, sF10_20, trivial⟩
theorem step_block_10 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 10 bank10_8_16 bank11_8_16) = true :=
 checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 10 cBank_10 bank10_8_16 bank11_8_16 checkRankInv8_ok cBank_10_eq cMeta_ok_10 step_fast_10
private theorem natBank_unfold5 (f : ℕ → ℕ) :
 NatBank.build f 12 0 1 = (.bit (.bit (.bit (.bit (.bit (NatBank.build f 7 0 32) (NatBank.build f 7 16 32)) (.bit (NatBank.build f 7 8 32) (NatBank.build f 7 24 32))) (.bit (.bit (NatBank.build f 7 4 32) (NatBank.build f 7 20 32)) (.bit (NatBank.build f 7 12 32) (NatBank.build f 7 28 32)))) (.bit (.bit (.bit (NatBank.build f 7 2 32) (NatBank.build f 7 18 32)) (.bit (NatBank.build f 7 10 32) (NatBank.build f 7 26 32))) (.bit (.bit (NatBank.build f 7 6 32) (NatBank.build f 7 22 32)) (.bit (NatBank.build f 7 14 32) (NatBank.build f 7 30 32))))) (.bit (.bit (.bit (.bit (NatBank.build f 7 1 32) (NatBank.build f 7 17 32)) (.bit (NatBank.build f 7 9 32) (NatBank.build f 7 25 32))) (.bit (.bit (NatBank.build f 7 5 32) (NatBank.build f 7 21 32)) (.bit (NatBank.build f 7 13 32) (NatBank.build f 7 29 32)))) (.bit (.bit (.bit (NatBank.build f 7 3 32) (NatBank.build f 7 19 32)) (.bit (NatBank.build f 7 11 32) (NatBank.build f 7 27 32))) (.bit (.bit (NatBank.build f 7 7 32) (NatBank.build f 7 23 32)) (.bit (NatBank.build f 7 15 32) (NatBank.build f 7 31 32)))))) := rfl
theorem gBankQ8_eq : gBankQ8 = buildGuardFeeBank 8 :=
 Eq.trans (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_0 gSub_eq_16) (natBank_bit_eq gSub_eq_8 gSub_eq_24)) (natBank_bit_eq (natBank_bit_eq gSub_eq_4 gSub_eq_20) (natBank_bit_eq gSub_eq_12 gSub_eq_28))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_2 gSub_eq_18) (natBank_bit_eq gSub_eq_10 gSub_eq_26)) (natBank_bit_eq (natBank_bit_eq gSub_eq_6 gSub_eq_22) (natBank_bit_eq gSub_eq_14 gSub_eq_30)))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_1 gSub_eq_17) (natBank_bit_eq gSub_eq_9 gSub_eq_25)) (natBank_bit_eq (natBank_bit_eq gSub_eq_5 gSub_eq_21) (natBank_bit_eq gSub_eq_13 gSub_eq_29))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_3 gSub_eq_19) (natBank_bit_eq gSub_eq_11 gSub_eq_27)) (natBank_bit_eq (natBank_bit_eq gSub_eq_7 gSub_eq_23) (natBank_bit_eq gSub_eq_15 gSub_eq_31))))) (natBank_unfold5 (guardFeeLeaf 8)).symm
private abbrev PW0 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 0 bank0_8_16)
private abbrev SW0 (a b : ℕ) : Prop := checkRange a b PW0 = true
private theorem sW0_0 : SW0 0 100 := by decide +kernel
private theorem sW0_1 : SW0 100 200 := by decide +kernel
private theorem sW0_2 : SW0 200 300 := by decide +kernel
private theorem sW0_3 : SW0 300 400 := by decide +kernel
private theorem sW0_4 : SW0 400 500 := by decide +kernel
private theorem sW0_5 : SW0 500 600 := by decide +kernel
private theorem sW0_6 : SW0 600 700 := by decide +kernel
private theorem sW0_7 : SW0 700 800 := by decide +kernel
private theorem sW0_8 : SW0 800 900 := by decide +kernel
private theorem sW0_9 : SW0 900 1000 := by decide +kernel
private theorem sW0_10 : SW0 1000 1100 := by decide +kernel
private theorem sW0_11 : SW0 1100 1200 := by decide +kernel
private theorem sW0_12 : SW0 1200 1287 := by decide +kernel
private theorem wf_ok_0 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 0 bank0_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW0_0, sW0_1, sW0_2, sW0_3, sW0_4, sW0_5, sW0_6, sW0_7, sW0_8, sW0_9, sW0_10, sW0_11, sW0_12, trivial⟩
private abbrev PW1 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 1 bank1_8_16)
private abbrev SW1 (a b : ℕ) : Prop := checkRange a b PW1 = true
private theorem sW1_0 : SW1 0 100 := by decide +kernel
private theorem sW1_1 : SW1 100 200 := by decide +kernel
private theorem sW1_2 : SW1 200 300 := by decide +kernel
private theorem sW1_3 : SW1 300 400 := by decide +kernel
private theorem sW1_4 : SW1 400 500 := by decide +kernel
private theorem sW1_5 : SW1 500 600 := by decide +kernel
private theorem sW1_6 : SW1 600 700 := by decide +kernel
private theorem sW1_7 : SW1 700 800 := by decide +kernel
private theorem sW1_8 : SW1 800 900 := by decide +kernel
private theorem sW1_9 : SW1 900 1000 := by decide +kernel
private theorem sW1_10 : SW1 1000 1100 := by decide +kernel
private theorem sW1_11 : SW1 1100 1200 := by decide +kernel
private theorem sW1_12 : SW1 1200 1287 := by decide +kernel
private theorem wf_ok_1 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 1 bank1_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW1_0, sW1_1, sW1_2, sW1_3, sW1_4, sW1_5, sW1_6, sW1_7, sW1_8, sW1_9, sW1_10, sW1_11, sW1_12, trivial⟩
private abbrev PW2 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 2 bank2_8_16)
private abbrev SW2 (a b : ℕ) : Prop := checkRange a b PW2 = true
private theorem sW2_0 : SW2 0 100 := by decide +kernel
private theorem sW2_1 : SW2 100 200 := by decide +kernel
private theorem sW2_2 : SW2 200 300 := by decide +kernel
private theorem sW2_3 : SW2 300 400 := by decide +kernel
private theorem sW2_4 : SW2 400 500 := by decide +kernel
private theorem sW2_5 : SW2 500 600 := by decide +kernel
private theorem sW2_6 : SW2 600 700 := by decide +kernel
private theorem sW2_7 : SW2 700 800 := by decide +kernel
private theorem sW2_8 : SW2 800 900 := by decide +kernel
private theorem sW2_9 : SW2 900 1000 := by decide +kernel
private theorem sW2_10 : SW2 1000 1100 := by decide +kernel
private theorem sW2_11 : SW2 1100 1200 := by decide +kernel
private theorem sW2_12 : SW2 1200 1287 := by decide +kernel
private theorem wf_ok_2 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 2 bank2_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW2_0, sW2_1, sW2_2, sW2_3, sW2_4, sW2_5, sW2_6, sW2_7, sW2_8, sW2_9, sW2_10, sW2_11, sW2_12, trivial⟩
private abbrev PW3 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 3 bank3_8_16)
private abbrev SW3 (a b : ℕ) : Prop := checkRange a b PW3 = true
private theorem sW3_0 : SW3 0 100 := by decide +kernel
private theorem sW3_1 : SW3 100 200 := by decide +kernel
private theorem sW3_2 : SW3 200 300 := by decide +kernel
private theorem sW3_3 : SW3 300 400 := by decide +kernel
private theorem sW3_4 : SW3 400 500 := by decide +kernel
private theorem sW3_5 : SW3 500 600 := by decide +kernel
private theorem sW3_6 : SW3 600 700 := by decide +kernel
private theorem sW3_7 : SW3 700 800 := by decide +kernel
private theorem sW3_8 : SW3 800 900 := by decide +kernel
private theorem sW3_9 : SW3 900 1000 := by decide +kernel
private theorem sW3_10 : SW3 1000 1100 := by decide +kernel
private theorem sW3_11 : SW3 1100 1200 := by decide +kernel
private theorem sW3_12 : SW3 1200 1287 := by decide +kernel
private theorem wf_ok_3 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 3 bank3_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW3_0, sW3_1, sW3_2, sW3_3, sW3_4, sW3_5, sW3_6, sW3_7, sW3_8, sW3_9, sW3_10, sW3_11, sW3_12, trivial⟩
private abbrev PW4 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 4 bank4_8_16)
private abbrev SW4 (a b : ℕ) : Prop := checkRange a b PW4 = true
private theorem sW4_0 : SW4 0 100 := by decide +kernel
private theorem sW4_1 : SW4 100 200 := by decide +kernel
private theorem sW4_2 : SW4 200 300 := by decide +kernel
private theorem sW4_3 : SW4 300 400 := by decide +kernel
private theorem sW4_4 : SW4 400 500 := by decide +kernel
private theorem sW4_5 : SW4 500 600 := by decide +kernel
private theorem sW4_6 : SW4 600 700 := by decide +kernel
private theorem sW4_7 : SW4 700 800 := by decide +kernel
private theorem sW4_8 : SW4 800 900 := by decide +kernel
private theorem sW4_9 : SW4 900 1000 := by decide +kernel
private theorem sW4_10 : SW4 1000 1100 := by decide +kernel
private theorem sW4_11 : SW4 1100 1200 := by decide +kernel
private theorem sW4_12 : SW4 1200 1287 := by decide +kernel
private theorem wf_ok_4 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 4 bank4_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW4_0, sW4_1, sW4_2, sW4_3, sW4_4, sW4_5, sW4_6, sW4_7, sW4_8, sW4_9, sW4_10, sW4_11, sW4_12, trivial⟩
private abbrev PW5 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 5 bank5_8_16)
private abbrev SW5 (a b : ℕ) : Prop := checkRange a b PW5 = true
private theorem sW5_0 : SW5 0 100 := by decide +kernel
private theorem sW5_1 : SW5 100 200 := by decide +kernel
private theorem sW5_2 : SW5 200 300 := by decide +kernel
private theorem sW5_3 : SW5 300 400 := by decide +kernel
private theorem sW5_4 : SW5 400 500 := by decide +kernel
private theorem sW5_5 : SW5 500 600 := by decide +kernel
private theorem sW5_6 : SW5 600 700 := by decide +kernel
private theorem sW5_7 : SW5 700 800 := by decide +kernel
private theorem sW5_8 : SW5 800 900 := by decide +kernel
private theorem sW5_9 : SW5 900 1000 := by decide +kernel
private theorem sW5_10 : SW5 1000 1100 := by decide +kernel
private theorem sW5_11 : SW5 1100 1200 := by decide +kernel
private theorem sW5_12 : SW5 1200 1287 := by decide +kernel
private theorem wf_ok_5 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 5 bank5_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW5_0, sW5_1, sW5_2, sW5_3, sW5_4, sW5_5, sW5_6, sW5_7, sW5_8, sW5_9, sW5_10, sW5_11, sW5_12, trivial⟩
private abbrev PW6 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 6 bank6_8_16)
private abbrev SW6 (a b : ℕ) : Prop := checkRange a b PW6 = true
private theorem sW6_0 : SW6 0 100 := by decide +kernel
private theorem sW6_1 : SW6 100 200 := by decide +kernel
private theorem sW6_2 : SW6 200 300 := by decide +kernel
private theorem sW6_3 : SW6 300 400 := by decide +kernel
private theorem sW6_4 : SW6 400 500 := by decide +kernel
private theorem sW6_5 : SW6 500 600 := by decide +kernel
private theorem sW6_6 : SW6 600 700 := by decide +kernel
private theorem sW6_7 : SW6 700 800 := by decide +kernel
private theorem sW6_8 : SW6 800 900 := by decide +kernel
private theorem sW6_9 : SW6 900 1000 := by decide +kernel
private theorem sW6_10 : SW6 1000 1100 := by decide +kernel
private theorem sW6_11 : SW6 1100 1200 := by decide +kernel
private theorem sW6_12 : SW6 1200 1287 := by decide +kernel
private theorem wf_ok_6 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 6 bank6_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW6_0, sW6_1, sW6_2, sW6_3, sW6_4, sW6_5, sW6_6, sW6_7, sW6_8, sW6_9, sW6_10, sW6_11, sW6_12, trivial⟩
private abbrev PW7 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 7 bank7_8_16)
private abbrev SW7 (a b : ℕ) : Prop := checkRange a b PW7 = true
private theorem sW7_0 : SW7 0 100 := by decide +kernel
private theorem sW7_1 : SW7 100 200 := by decide +kernel
private theorem sW7_2 : SW7 200 300 := by decide +kernel
private theorem sW7_3 : SW7 300 400 := by decide +kernel
private theorem sW7_4 : SW7 400 500 := by decide +kernel
private theorem sW7_5 : SW7 500 600 := by decide +kernel
private theorem sW7_6 : SW7 600 700 := by decide +kernel
private theorem sW7_7 : SW7 700 800 := by decide +kernel
private theorem sW7_8 : SW7 800 900 := by decide +kernel
private theorem sW7_9 : SW7 900 1000 := by decide +kernel
private theorem sW7_10 : SW7 1000 1100 := by decide +kernel
private theorem sW7_11 : SW7 1100 1200 := by decide +kernel
private theorem sW7_12 : SW7 1200 1287 := by decide +kernel
private theorem wf_ok_7 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 7 bank7_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW7_0, sW7_1, sW7_2, sW7_3, sW7_4, sW7_5, sW7_6, sW7_7, sW7_8, sW7_9, sW7_10, sW7_11, sW7_12, trivial⟩
private abbrev PW8 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 8 bank8_8_16)
private abbrev SW8 (a b : ℕ) : Prop := checkRange a b PW8 = true
private theorem sW8_0 : SW8 0 100 := by decide +kernel
private theorem sW8_1 : SW8 100 200 := by decide +kernel
private theorem sW8_2 : SW8 200 300 := by decide +kernel
private theorem sW8_3 : SW8 300 400 := by decide +kernel
private theorem sW8_4 : SW8 400 500 := by decide +kernel
private theorem sW8_5 : SW8 500 600 := by decide +kernel
private theorem sW8_6 : SW8 600 700 := by decide +kernel
private theorem sW8_7 : SW8 700 800 := by decide +kernel
private theorem sW8_8 : SW8 800 900 := by decide +kernel
private theorem sW8_9 : SW8 900 1000 := by decide +kernel
private theorem sW8_10 : SW8 1000 1100 := by decide +kernel
private theorem sW8_11 : SW8 1100 1200 := by decide +kernel
private theorem sW8_12 : SW8 1200 1287 := by decide +kernel
private theorem wf_ok_8 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 8 bank8_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW8_0, sW8_1, sW8_2, sW8_3, sW8_4, sW8_5, sW8_6, sW8_7, sW8_8, sW8_9, sW8_10, sW8_11, sW8_12, trivial⟩
private abbrev PW9 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 9 bank9_8_16)
private abbrev SW9 (a b : ℕ) : Prop := checkRange a b PW9 = true
private theorem sW9_0 : SW9 0 100 := by decide +kernel
private theorem sW9_1 : SW9 100 200 := by decide +kernel
private theorem sW9_2 : SW9 200 300 := by decide +kernel
private theorem sW9_3 : SW9 300 400 := by decide +kernel
private theorem sW9_4 : SW9 400 500 := by decide +kernel
private theorem sW9_5 : SW9 500 600 := by decide +kernel
private theorem sW9_6 : SW9 600 700 := by decide +kernel
private theorem sW9_7 : SW9 700 800 := by decide +kernel
private theorem sW9_8 : SW9 800 900 := by decide +kernel
private theorem sW9_9 : SW9 900 1000 := by decide +kernel
private theorem sW9_10 : SW9 1000 1100 := by decide +kernel
private theorem sW9_11 : SW9 1100 1200 := by decide +kernel
private theorem sW9_12 : SW9 1200 1287 := by decide +kernel
private theorem wf_ok_9 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 9 bank9_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW9_0, sW9_1, sW9_2, sW9_3, sW9_4, sW9_5, sW9_6, sW9_7, sW9_8, sW9_9, sW9_10, sW9_11, sW9_12, trivial⟩
private abbrev PW10 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 10 bank10_8_16)
private abbrev SW10 (a b : ℕ) : Prop := checkRange a b PW10 = true
private theorem sW10_0 : SW10 0 100 := by decide +kernel
private theorem sW10_1 : SW10 100 200 := by decide +kernel
private theorem sW10_2 : SW10 200 300 := by decide +kernel
private theorem sW10_3 : SW10 300 400 := by decide +kernel
private theorem sW10_4 : SW10 400 500 := by decide +kernel
private theorem sW10_5 : SW10 500 600 := by decide +kernel
private theorem sW10_6 : SW10 600 700 := by decide +kernel
private theorem sW10_7 : SW10 700 800 := by decide +kernel
private theorem sW10_8 : SW10 800 900 := by decide +kernel
private theorem sW10_9 : SW10 900 1000 := by decide +kernel
private theorem sW10_10 : SW10 1000 1100 := by decide +kernel
private theorem sW10_11 : SW10 1100 1200 := by decide +kernel
private theorem sW10_12 : SW10 1200 1287 := by decide +kernel
private theorem wf_ok_10 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 10 bank10_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW10_0, sW10_1, sW10_2, sW10_3, sW10_4, sW10_5, sW10_6, sW10_7, sW10_8, sW10_9, sW10_10, sW10_11, sW10_12, trivial⟩
private abbrev PW11 : ℕ → Bool := (checkWellFormedAt 8 stateBankCell 11 bank11_8_16)
private abbrev SW11 (a b : ℕ) : Prop := checkRange a b PW11 = true
private theorem sW11_0 : SW11 0 100 := by decide +kernel
private theorem sW11_1 : SW11 100 200 := by decide +kernel
private theorem sW11_2 : SW11 200 300 := by decide +kernel
private theorem sW11_3 : SW11 300 400 := by decide +kernel
private theorem sW11_4 : SW11 400 500 := by decide +kernel
private theorem sW11_5 : SW11 500 600 := by decide +kernel
private theorem sW11_6 : SW11 600 700 := by decide +kernel
private theorem sW11_7 : SW11 700 800 := by decide +kernel
private theorem sW11_8 : SW11 800 900 := by decide +kernel
private theorem sW11_9 : SW11 900 1000 := by decide +kernel
private theorem sW11_10 : SW11 1000 1100 := by decide +kernel
private theorem sW11_11 : SW11 1100 1200 := by decide +kernel
private theorem sW11_12 : SW11 1200 1287 := by decide +kernel
private theorem wf_ok_11 : checkRange 0 1287 (checkWellFormedAt 8 stateBankCell 11 bank11_8_16) = true :=
 checkRange_of_cuts [100, 200, 300, 400, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1287] 0 (by decide)
  ⟨sW11_0, sW11_1, sW11_2, sW11_3, sW11_4, sW11_5, sW11_6, sW11_7, sW11_8, sW11_9, sW11_10, sW11_11, sW11_12, trivial⟩
theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :
  checkRange 0 1287 (checkWellFormedAt 8 stateBankCell j (bankAt8_16 j)) = true := by
 rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
 · exact wf_ok_0
 · exact wf_ok_1
 · exact wf_ok_2
 · exact wf_ok_3
 · exact wf_ok_4
 · exact wf_ok_5
 · exact wf_ok_6
 · exact wf_ok_7
 · exact wf_ok_8
 · exact wf_ok_9
 · exact wf_ok_10
 · exact wf_ok_11
 · omega
private abbrev PG : ℕ → Bool := (checkGuardAt 8 stateBankCell gBankQ8 bank11_8_16)
private abbrev SG (a b : ℕ) : Prop := checkRange a b PG = true
private theorem sG_0 : SG 0 32 := by decide +kernel
private theorem sG_1 : SG 32 64 := by decide +kernel
private theorem sG_2 : SG 64 96 := by decide +kernel
private theorem sG_3 : SG 96 128 := by decide +kernel
private theorem sG_4 : SG 128 160 := by decide +kernel
private theorem sG_5 : SG 160 192 := by decide +kernel
private theorem sG_6 : SG 192 224 := by decide +kernel
private theorem sG_7 : SG 224 256 := by decide +kernel
private theorem sG_8 : SG 256 288 := by decide +kernel
private theorem sG_9 : SG 288 320 := by decide +kernel
private theorem sG_10 : SG 320 352 := by decide +kernel
private theorem sG_11 : SG 352 384 := by decide +kernel
private theorem sG_12 : SG 384 416 := by decide +kernel
private theorem sG_13 : SG 416 448 := by decide +kernel
private theorem sG_14 : SG 448 480 := by decide +kernel
private theorem sG_15 : SG 480 512 := by decide +kernel
private theorem sG_16 : SG 512 544 := by decide +kernel
private theorem sG_17 : SG 544 576 := by decide +kernel
private theorem sG_18 : SG 576 608 := by decide +kernel
private theorem sG_19 : SG 608 640 := by decide +kernel
private theorem sG_20 : SG 640 672 := by decide +kernel
private theorem sG_21 : SG 672 704 := by decide +kernel
private theorem sG_22 : SG 704 736 := by decide +kernel
private theorem sG_23 : SG 736 768 := by decide +kernel
private theorem sG_24 : SG 768 800 := by decide +kernel
private theorem sG_25 : SG 800 832 := by decide +kernel
private theorem sG_26 : SG 832 864 := by decide +kernel
private theorem sG_27 : SG 864 896 := by decide +kernel
private theorem sG_28 : SG 896 928 := by decide +kernel
private theorem sG_29 : SG 928 960 := by decide +kernel
private theorem sG_30 : SG 960 992 := by decide +kernel
private theorem sG_31 : SG 992 1024 := by decide +kernel
private theorem sG_32 : SG 1024 1056 := by decide +kernel
private theorem sG_33 : SG 1056 1088 := by decide +kernel
private theorem sG_34 : SG 1088 1120 := by decide +kernel
private theorem sG_35 : SG 1120 1152 := by decide +kernel
private theorem sG_36 : SG 1152 1184 := by decide +kernel
private theorem sG_37 : SG 1184 1216 := by decide +kernel
private theorem sG_38 : SG 1216 1248 := by decide +kernel
private theorem sG_39 : SG 1248 1280 := by decide +kernel
private theorem sG_40 : SG 1280 1287 := by decide +kernel
theorem guard_ok : checkRange 0 1287 (checkGuardAt 8 stateBankCell gBankQ8 bank11_8_16) = true :=
 checkRange_of_cuts [32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480, 512, 544, 576, 608, 640, 672, 704, 736, 768, 800, 832, 864, 896, 928, 960, 992, 1024, 1056, 1088, 1120, 1152, 1184, 1216, 1248, 1280, 1287] 0 (by decide)
  ⟨sG_0, sG_1, sG_2, sG_3, sG_4, sG_5, sG_6, sG_7, sG_8, sG_9, sG_10, sG_11, sG_12, sG_13, sG_14, sG_15, sG_16, sG_17, sG_18, sG_19, sG_20, sG_21, sG_22, sG_23, sG_24, sG_25, sG_26, sG_27, sG_28, sG_29, sG_30, sG_31, sG_32, sG_33, sG_34, sG_35, sG_36, sG_37, sG_38, sG_39, sG_40, trivial⟩
#print axioms step_block_8
#print axioms step_block_9
#print axioms step_block_10
#print axioms gBankQ8_eq
#print axioms wf_ok_all
#print axioms guard_ok
end Uniform2754.ChainDetailed.Product.Cell8_16
