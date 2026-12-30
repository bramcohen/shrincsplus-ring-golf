import ShrinkMetaBank2752
import Uniform2752FinalPProductCell8_16Defs
import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell8_16.MetaProbe

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ8
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_0 : PairBank := eval% PairBank.build (contractLeaf 8 16 8 7 0 stateBankCell sharedEBank panelOnes panelMask bank1_8_16) 12 0 1

private theorem cBank_0_eq : cBank_0 =
    buildContractBank 8 16 8 7 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_8_16 := by decide +kernel

private theorem cMeta_ok_0 : checkRange 0 3861 (checkContractMeta 8 16 8 0 stateBankCell sharedEBank) = true :=
  shared_metadata 8 16 0 stateBankCell 0 3861 (by decide)
private abbrev PF0 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 0 cBank_0 bank0_8_16)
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
private theorem sF0_20 : SF0 1280 1287 := by decide +kernel
private theorem step_fast_0 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 0 cBank_0 bank0_8_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
    ⟨sF0_0, sF0_1, sF0_2, sF0_3, sF0_4, sF0_5, sF0_6, sF0_7, sF0_8, sF0_9, sF0_10, sF0_11, sF0_12, sF0_13, sF0_14, sF0_15, sF0_16, sF0_17, sF0_18, sF0_19, sF0_20, trivial⟩

theorem step_block_0 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 0 bank0_8_16 bank1_8_16) = true :=
  checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 0 cBank_0 bank0_8_16 bank1_8_16 checkRankInv8_ok cBank_0_eq cMeta_ok_0 step_fast_0

/-- Contract leaf function of block `1`. -/
private abbrev cLeaf_1 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 1 stateBankCell sharedEBank panelOnes panelMask bank2_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_1 : PairBank := eval% PairBank.build cLeaf_1 12 0 1
private abbrev cN_1 (i : ℕ) : PairBank := cBank_1.nav 2 i
private abbrev cE_1 (i : ℕ) : PairBank := PairBank.build cLeaf_1 10 i 4


private theorem cSub_eq_1_0 : cN_1 0 = cE_1 0 := by decide +kernel
private theorem cSub_eq_1_1 : cN_1 1 = cE_1 1 := by decide +kernel
private theorem cSub_eq_1_2 : cN_1 2 = cE_1 2 := by decide +kernel
private theorem cSub_eq_1_3 : cN_1 3 = cE_1 3 := by decide +kernel


private theorem cBank_1_eq : cBank_1 =
    buildContractBank 8 16 8 7 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_8_16 :=
  PairBank.eq_build_of_navOK cLeaf_1 10 2 4 cBank_1 rfl
    (by decide +kernel)
    ⟨cSub_eq_1_0, cSub_eq_1_1, cSub_eq_1_2, cSub_eq_1_3, trivial⟩

private theorem cMeta_ok_1 : checkRange 0 3861 (checkContractMeta 8 16 8 1 stateBankCell sharedEBank) = true :=
  shared_metadata 8 16 1 stateBankCell 0 3861 (by decide)
private abbrev PF1 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 1 cBank_1 bank1_8_16)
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
private theorem sF1_20 : SF1 1280 1287 := by decide +kernel
private theorem step_fast_1 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 1 cBank_1 bank1_8_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
    ⟨sF1_0, sF1_1, sF1_2, sF1_3, sF1_4, sF1_5, sF1_6, sF1_7, sF1_8, sF1_9, sF1_10, sF1_11, sF1_12, sF1_13, sF1_14, sF1_15, sF1_16, sF1_17, sF1_18, sF1_19, sF1_20, trivial⟩

theorem step_block_1 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 1 bank1_8_16 bank2_8_16) = true :=
  checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 1 cBank_1 bank1_8_16 bank2_8_16 checkRankInv8_ok cBank_1_eq cMeta_ok_1 step_fast_1

/-- Contract leaf function of block `2`. -/
private abbrev cLeaf_2 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 2 stateBankCell sharedEBank panelOnes panelMask bank3_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_2 : PairBank := eval% PairBank.build cLeaf_2 12 0 1
private abbrev cN_2 (i : ℕ) : PairBank := cBank_2.nav 5 i
private abbrev cE_2 (i : ℕ) : PairBank := PairBank.build cLeaf_2 7 i 32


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


private theorem cBank_2_eq : cBank_2 =
    buildContractBank 8 16 8 7 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_8_16 :=
  PairBank.eq_build_of_navOK cLeaf_2 7 5 32 cBank_2 rfl
    (by decide +kernel)
    ⟨cSub_eq_2_0, cSub_eq_2_1, cSub_eq_2_2, cSub_eq_2_3, cSub_eq_2_4, cSub_eq_2_5, cSub_eq_2_6, cSub_eq_2_7, cSub_eq_2_8, cSub_eq_2_9, cSub_eq_2_10, cSub_eq_2_11, cSub_eq_2_12, cSub_eq_2_13, cSub_eq_2_14, cSub_eq_2_15, cSub_eq_2_16, cSub_eq_2_17, cSub_eq_2_18, cSub_eq_2_19, cSub_eq_2_20, cSub_eq_2_21, cSub_eq_2_22, cSub_eq_2_23, cSub_eq_2_24, cSub_eq_2_25, cSub_eq_2_26, cSub_eq_2_27, cSub_eq_2_28, cSub_eq_2_29, cSub_eq_2_30, cSub_eq_2_31, trivial⟩

private theorem cMeta_ok_2 : checkRange 0 3861 (checkContractMeta 8 16 8 2 stateBankCell sharedEBank) = true :=
  shared_metadata 8 16 2 stateBankCell 0 3861 (by decide)
private abbrev PF2 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 2 cBank_2 bank2_8_16)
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
private theorem sF2_20 : SF2 1280 1287 := by decide +kernel
private theorem step_fast_2 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 2 cBank_2 bank2_8_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 832, 896, 960, 1024, 1088, 1152, 1216, 1280, 1287] 0 (by decide)
    ⟨sF2_0, sF2_1, sF2_2, sF2_3, sF2_4, sF2_5, sF2_6, sF2_7, sF2_8, sF2_9, sF2_10, sF2_11, sF2_12, sF2_13, sF2_14, sF2_15, sF2_16, sF2_17, sF2_18, sF2_19, sF2_20, trivial⟩

theorem step_block_2 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 2 bank2_8_16 bank3_8_16) = true :=
  checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 2 cBank_2 bank2_8_16 bank3_8_16 checkRankInv8_ok cBank_2_eq cMeta_ok_2 step_fast_2

/-- Contract leaf function of block `3`. -/
private abbrev cLeaf_3 : ℕ → ℕ × ℕ := contractLeaf 8 16 8 7 3 stateBankCell sharedEBank panelOnes panelMask bank4_8_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_3 : PairBank := eval% PairBank.build cLeaf_3 15 0 1
private abbrev cN_3 (i : ℕ) : PairBank := cBank_3.nav 7 i
private abbrev cE_3 (i : ℕ) : PairBank := PairBank.build cLeaf_3 8 i 128


private theorem cSub_eq_3_0 : cN_3 0 = cE_3 0 := by decide +kernel
private theorem cSub_eq_3_1 : cN_3 1 = cE_3 1 := by decide +kernel
private theorem cSub_eq_3_2 : cN_3 2 = cE_3 2 := by decide +kernel
private theorem cSub_eq_3_3 : cN_3 3 = cE_3 3 := by decide +kernel
private theorem cSub_eq_3_4 : cN_3 4 = cE_3 4 := by decide +kernel
private theorem cSub_eq_3_5 : cN_3 5 = cE_3 5 := by decide +kernel
private theorem cSub_eq_3_6 : cN_3 6 = cE_3 6 := by decide +kernel
private theorem cSub_eq_3_7 : cN_3 7 = cE_3 7 := by decide +kernel
private theorem cSub_eq_3_8 : cN_3 8 = cE_3 8 := by decide +kernel
private theorem cSub_eq_3_9 : cN_3 9 = cE_3 9 := by decide +kernel
private theorem cSub_eq_3_10 : cN_3 10 = cE_3 10 := by decide +kernel
private theorem cSub_eq_3_11 : cN_3 11 = cE_3 11 := by decide +kernel
private theorem cSub_eq_3_12 : cN_3 12 = cE_3 12 := by decide +kernel
private theorem cSub_eq_3_13 : cN_3 13 = cE_3 13 := by decide +kernel
private theorem cSub_eq_3_14 : cN_3 14 = cE_3 14 := by decide +kernel
private theorem cSub_eq_3_15 : cN_3 15 = cE_3 15 := by decide +kernel
private theorem cSub_eq_3_16 : cN_3 16 = cE_3 16 := by decide +kernel
private theorem cSub_eq_3_17 : cN_3 17 = cE_3 17 := by decide +kernel
private theorem cSub_eq_3_18 : cN_3 18 = cE_3 18 := by decide +kernel
private theorem cSub_eq_3_19 : cN_3 19 = cE_3 19 := by decide +kernel
private theorem cSub_eq_3_20 : cN_3 20 = cE_3 20 := by decide +kernel
private theorem cSub_eq_3_21 : cN_3 21 = cE_3 21 := by decide +kernel
private theorem cSub_eq_3_22 : cN_3 22 = cE_3 22 := by decide +kernel
private theorem cSub_eq_3_23 : cN_3 23 = cE_3 23 := by decide +kernel
private theorem cSub_eq_3_24 : cN_3 24 = cE_3 24 := by decide +kernel
private theorem cSub_eq_3_25 : cN_3 25 = cE_3 25 := by decide +kernel
private theorem cSub_eq_3_26 : cN_3 26 = cE_3 26 := by decide +kernel
private theorem cSub_eq_3_27 : cN_3 27 = cE_3 27 := by decide +kernel
private theorem cSub_eq_3_28 : cN_3 28 = cE_3 28 := by decide +kernel
private theorem cSub_eq_3_29 : cN_3 29 = cE_3 29 := by decide +kernel
private theorem cSub_eq_3_30 : cN_3 30 = cE_3 30 := by decide +kernel
private theorem cSub_eq_3_31 : cN_3 31 = cE_3 31 := by decide +kernel
private theorem cSub_eq_3_32 : cN_3 32 = cE_3 32 := by decide +kernel
private theorem cSub_eq_3_33 : cN_3 33 = cE_3 33 := by decide +kernel
private theorem cSub_eq_3_34 : cN_3 34 = cE_3 34 := by decide +kernel
private theorem cSub_eq_3_35 : cN_3 35 = cE_3 35 := by decide +kernel
private theorem cSub_eq_3_36 : cN_3 36 = cE_3 36 := by decide +kernel
private theorem cSub_eq_3_37 : cN_3 37 = cE_3 37 := by decide +kernel
private theorem cSub_eq_3_38 : cN_3 38 = cE_3 38 := by decide +kernel
private theorem cSub_eq_3_39 : cN_3 39 = cE_3 39 := by decide +kernel
private theorem cSub_eq_3_40 : cN_3 40 = cE_3 40 := by decide +kernel
private theorem cSub_eq_3_41 : cN_3 41 = cE_3 41 := by decide +kernel
private theorem cSub_eq_3_42 : cN_3 42 = cE_3 42 := by decide +kernel
private theorem cSub_eq_3_43 : cN_3 43 = cE_3 43 := by decide +kernel
private theorem cSub_eq_3_44 : cN_3 44 = cE_3 44 := by decide +kernel
private theorem cSub_eq_3_45 : cN_3 45 = cE_3 45 := by decide +kernel
private theorem cSub_eq_3_46 : cN_3 46 = cE_3 46 := by decide +kernel
private theorem cSub_eq_3_47 : cN_3 47 = cE_3 47 := by decide +kernel
private theorem cSub_eq_3_48 : cN_3 48 = cE_3 48 := by decide +kernel
private theorem cSub_eq_3_49 : cN_3 49 = cE_3 49 := by decide +kernel
private theorem cSub_eq_3_50 : cN_3 50 = cE_3 50 := by decide +kernel
private theorem cSub_eq_3_51 : cN_3 51 = cE_3 51 := by decide +kernel
private theorem cSub_eq_3_52 : cN_3 52 = cE_3 52 := by decide +kernel
private theorem cSub_eq_3_53 : cN_3 53 = cE_3 53 := by decide +kernel
private theorem cSub_eq_3_54 : cN_3 54 = cE_3 54 := by decide +kernel
private theorem cSub_eq_3_55 : cN_3 55 = cE_3 55 := by decide +kernel
private theorem cSub_eq_3_56 : cN_3 56 = cE_3 56 := by decide +kernel
private theorem cSub_eq_3_57 : cN_3 57 = cE_3 57 := by decide +kernel
private theorem cSub_eq_3_58 : cN_3 58 = cE_3 58 := by decide +kernel
private theorem cSub_eq_3_59 : cN_3 59 = cE_3 59 := by decide +kernel
private theorem cSub_eq_3_60 : cN_3 60 = cE_3 60 := by decide +kernel
private theorem cSub_eq_3_61 : cN_3 61 = cE_3 61 := by decide +kernel
private theorem cSub_eq_3_62 : cN_3 62 = cE_3 62 := by decide +kernel
private theorem cSub_eq_3_63 : cN_3 63 = cE_3 63 := by decide +kernel
private theorem cSub_eq_3_64 : cN_3 64 = cE_3 64 := by decide +kernel
private theorem cSub_eq_3_65 : cN_3 65 = cE_3 65 := by decide +kernel
private theorem cSub_eq_3_66 : cN_3 66 = cE_3 66 := by decide +kernel
private theorem cSub_eq_3_67 : cN_3 67 = cE_3 67 := by decide +kernel
private theorem cSub_eq_3_68 : cN_3 68 = cE_3 68 := by decide +kernel
private theorem cSub_eq_3_69 : cN_3 69 = cE_3 69 := by decide +kernel
private theorem cSub_eq_3_70 : cN_3 70 = cE_3 70 := by decide +kernel
private theorem cSub_eq_3_71 : cN_3 71 = cE_3 71 := by decide +kernel
private theorem cSub_eq_3_72 : cN_3 72 = cE_3 72 := by decide +kernel
private theorem cSub_eq_3_73 : cN_3 73 = cE_3 73 := by decide +kernel
private theorem cSub_eq_3_74 : cN_3 74 = cE_3 74 := by decide +kernel
private theorem cSub_eq_3_75 : cN_3 75 = cE_3 75 := by decide +kernel
private theorem cSub_eq_3_76 : cN_3 76 = cE_3 76 := by decide +kernel
private theorem cSub_eq_3_77 : cN_3 77 = cE_3 77 := by decide +kernel
private theorem cSub_eq_3_78 : cN_3 78 = cE_3 78 := by decide +kernel
private theorem cSub_eq_3_79 : cN_3 79 = cE_3 79 := by decide +kernel
private theorem cSub_eq_3_80 : cN_3 80 = cE_3 80 := by decide +kernel
private theorem cSub_eq_3_81 : cN_3 81 = cE_3 81 := by decide +kernel
private theorem cSub_eq_3_82 : cN_3 82 = cE_3 82 := by decide +kernel
private theorem cSub_eq_3_83 : cN_3 83 = cE_3 83 := by decide +kernel
private theorem cSub_eq_3_84 : cN_3 84 = cE_3 84 := by decide +kernel
private theorem cSub_eq_3_85 : cN_3 85 = cE_3 85 := by decide +kernel
private theorem cSub_eq_3_86 : cN_3 86 = cE_3 86 := by decide +kernel
private theorem cSub_eq_3_87 : cN_3 87 = cE_3 87 := by decide +kernel
private theorem cSub_eq_3_88 : cN_3 88 = cE_3 88 := by decide +kernel
private theorem cSub_eq_3_89 : cN_3 89 = cE_3 89 := by decide +kernel
private theorem cSub_eq_3_90 : cN_3 90 = cE_3 90 := by decide +kernel
private theorem cSub_eq_3_91 : cN_3 91 = cE_3 91 := by decide +kernel
private theorem cSub_eq_3_92 : cN_3 92 = cE_3 92 := by decide +kernel
private theorem cSub_eq_3_93 : cN_3 93 = cE_3 93 := by decide +kernel
private theorem cSub_eq_3_94 : cN_3 94 = cE_3 94 := by decide +kernel
private theorem cSub_eq_3_95 : cN_3 95 = cE_3 95 := by decide +kernel
private theorem cSub_eq_3_96 : cN_3 96 = cE_3 96 := by decide +kernel
private theorem cSub_eq_3_97 : cN_3 97 = cE_3 97 := by decide +kernel
private theorem cSub_eq_3_98 : cN_3 98 = cE_3 98 := by decide +kernel
private theorem cSub_eq_3_99 : cN_3 99 = cE_3 99 := by decide +kernel
private theorem cSub_eq_3_100 : cN_3 100 = cE_3 100 := by decide +kernel
private theorem cSub_eq_3_101 : cN_3 101 = cE_3 101 := by decide +kernel
private theorem cSub_eq_3_102 : cN_3 102 = cE_3 102 := by decide +kernel
private theorem cSub_eq_3_103 : cN_3 103 = cE_3 103 := by decide +kernel
private theorem cSub_eq_3_104 : cN_3 104 = cE_3 104 := by decide +kernel
private theorem cSub_eq_3_105 : cN_3 105 = cE_3 105 := by decide +kernel
private theorem cSub_eq_3_106 : cN_3 106 = cE_3 106 := by decide +kernel
private theorem cSub_eq_3_107 : cN_3 107 = cE_3 107 := by decide +kernel
private theorem cSub_eq_3_108 : cN_3 108 = cE_3 108 := by decide +kernel
private theorem cSub_eq_3_109 : cN_3 109 = cE_3 109 := by decide +kernel
private theorem cSub_eq_3_110 : cN_3 110 = cE_3 110 := by decide +kernel
private theorem cSub_eq_3_111 : cN_3 111 = cE_3 111 := by decide +kernel
private theorem cSub_eq_3_112 : cN_3 112 = cE_3 112 := by decide +kernel
private theorem cSub_eq_3_113 : cN_3 113 = cE_3 113 := by decide +kernel
private theorem cSub_eq_3_114 : cN_3 114 = cE_3 114 := by decide +kernel
private theorem cSub_eq_3_115 : cN_3 115 = cE_3 115 := by decide +kernel
private theorem cSub_eq_3_116 : cN_3 116 = cE_3 116 := by decide +kernel
private theorem cSub_eq_3_117 : cN_3 117 = cE_3 117 := by decide +kernel
private theorem cSub_eq_3_118 : cN_3 118 = cE_3 118 := by decide +kernel
private theorem cSub_eq_3_119 : cN_3 119 = cE_3 119 := by decide +kernel
private theorem cSub_eq_3_120 : cN_3 120 = cE_3 120 := by decide +kernel
private theorem cSub_eq_3_121 : cN_3 121 = cE_3 121 := by decide +kernel
private theorem cSub_eq_3_122 : cN_3 122 = cE_3 122 := by decide +kernel
private theorem cSub_eq_3_123 : cN_3 123 = cE_3 123 := by decide +kernel
private theorem cSub_eq_3_124 : cN_3 124 = cE_3 124 := by decide +kernel
private theorem cSub_eq_3_125 : cN_3 125 = cE_3 125 := by decide +kernel
private theorem cSub_eq_3_126 : cN_3 126 = cE_3 126 := by decide +kernel
private theorem cSub_eq_3_127 : cN_3 127 = cE_3 127 := by decide +kernel


private theorem cBank_3_eq : cBank_3 =
    buildContractBank 8 16 8 7 3 stateBankCell sharedEBank
      panelOnes panelMask bank4_8_16 :=
  PairBank.eq_build_of_navOK cLeaf_3 8 7 128 cBank_3 rfl
    (by decide +kernel)
    ⟨cSub_eq_3_0, cSub_eq_3_1, cSub_eq_3_2, cSub_eq_3_3, cSub_eq_3_4, cSub_eq_3_5, cSub_eq_3_6, cSub_eq_3_7, cSub_eq_3_8, cSub_eq_3_9, cSub_eq_3_10, cSub_eq_3_11, cSub_eq_3_12, cSub_eq_3_13, cSub_eq_3_14, cSub_eq_3_15, cSub_eq_3_16, cSub_eq_3_17, cSub_eq_3_18, cSub_eq_3_19, cSub_eq_3_20, cSub_eq_3_21, cSub_eq_3_22, cSub_eq_3_23, cSub_eq_3_24, cSub_eq_3_25, cSub_eq_3_26, cSub_eq_3_27, cSub_eq_3_28, cSub_eq_3_29, cSub_eq_3_30, cSub_eq_3_31, cSub_eq_3_32, cSub_eq_3_33, cSub_eq_3_34, cSub_eq_3_35, cSub_eq_3_36, cSub_eq_3_37, cSub_eq_3_38, cSub_eq_3_39, cSub_eq_3_40, cSub_eq_3_41, cSub_eq_3_42, cSub_eq_3_43, cSub_eq_3_44, cSub_eq_3_45, cSub_eq_3_46, cSub_eq_3_47, cSub_eq_3_48, cSub_eq_3_49, cSub_eq_3_50, cSub_eq_3_51, cSub_eq_3_52, cSub_eq_3_53, cSub_eq_3_54, cSub_eq_3_55, cSub_eq_3_56, cSub_eq_3_57, cSub_eq_3_58, cSub_eq_3_59, cSub_eq_3_60, cSub_eq_3_61, cSub_eq_3_62, cSub_eq_3_63, cSub_eq_3_64, cSub_eq_3_65, cSub_eq_3_66, cSub_eq_3_67, cSub_eq_3_68, cSub_eq_3_69, cSub_eq_3_70, cSub_eq_3_71, cSub_eq_3_72, cSub_eq_3_73, cSub_eq_3_74, cSub_eq_3_75, cSub_eq_3_76, cSub_eq_3_77, cSub_eq_3_78, cSub_eq_3_79, cSub_eq_3_80, cSub_eq_3_81, cSub_eq_3_82, cSub_eq_3_83, cSub_eq_3_84, cSub_eq_3_85, cSub_eq_3_86, cSub_eq_3_87, cSub_eq_3_88, cSub_eq_3_89, cSub_eq_3_90, cSub_eq_3_91, cSub_eq_3_92, cSub_eq_3_93, cSub_eq_3_94, cSub_eq_3_95, cSub_eq_3_96, cSub_eq_3_97, cSub_eq_3_98, cSub_eq_3_99, cSub_eq_3_100, cSub_eq_3_101, cSub_eq_3_102, cSub_eq_3_103, cSub_eq_3_104, cSub_eq_3_105, cSub_eq_3_106, cSub_eq_3_107, cSub_eq_3_108, cSub_eq_3_109, cSub_eq_3_110, cSub_eq_3_111, cSub_eq_3_112, cSub_eq_3_113, cSub_eq_3_114, cSub_eq_3_115, cSub_eq_3_116, cSub_eq_3_117, cSub_eq_3_118, cSub_eq_3_119, cSub_eq_3_120, cSub_eq_3_121, cSub_eq_3_122, cSub_eq_3_123, cSub_eq_3_124, cSub_eq_3_125, cSub_eq_3_126, cSub_eq_3_127, trivial⟩

private theorem cMeta_ok_3 : checkRange 0 3861 (checkContractMeta 8 16 8 3 stateBankCell sharedEBank) = true :=
  shared_metadata 8 16 3 stateBankCell 0 3861 (by decide)
private abbrev PF3 : ℕ → Bool := (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 3 cBank_3 bank3_8_16)
private abbrev SF3 (a b : ℕ) : Prop := checkRange a b PF3 = true
private theorem sF3_0 : SF3 0 37 := by decide +kernel
private theorem sF3_1 : SF3 37 83 := by decide +kernel
private theorem sF3_2 : SF3 83 146 := by decide +kernel
private theorem sF3_3 : SF3 146 209 := by decide +kernel
private theorem sF3_4 : SF3 209 273 := by decide +kernel
private theorem sF3_5 : SF3 273 337 := by decide +kernel
private theorem sF3_6 : SF3 337 401 := by decide +kernel
private theorem sF3_7 : SF3 401 465 := by decide +kernel
private theorem sF3_8 : SF3 465 529 := by decide +kernel
private theorem sF3_9 : SF3 529 592 := by decide +kernel
private theorem sF3_10 : SF3 592 656 := by decide +kernel
private theorem sF3_11 : SF3 656 720 := by decide +kernel
private theorem sF3_12 : SF3 720 784 := by decide +kernel
private theorem sF3_13 : SF3 784 848 := by decide +kernel
private theorem sF3_14 : SF3 848 912 := by decide +kernel
private theorem sF3_15 : SF3 912 976 := by decide +kernel
private theorem sF3_16 : SF3 976 1040 := by decide +kernel
private theorem sF3_17 : SF3 1040 1104 := by decide +kernel
private theorem sF3_18 : SF3 1104 1168 := by decide +kernel
private theorem sF3_19 : SF3 1168 1232 := by decide +kernel
private theorem sF3_20 : SF3 1232 1287 := by decide +kernel
private theorem step_fast_3 : checkRange 0 1287 (checkStepFast 8 16 8 7 rad8_16 quota8_16 stateBankCell panelOnes 3 cBank_3 bank3_8_16) = true :=
  checkRange_of_cuts [37, 83, 146, 209, 273, 337, 401, 465, 529, 592, 656, 720, 784, 848, 912, 976, 1040, 1104, 1168, 1232, 1287] 0 (by decide)
    ⟨sF3_0, sF3_1, sF3_2, sF3_3, sF3_4, sF3_5, sF3_6, sF3_7, sF3_8, sF3_9, sF3_10, sF3_11, sF3_12, sF3_13, sF3_14, sF3_15, sF3_16, sF3_17, sF3_18, sF3_19, sF3_20, trivial⟩

theorem step_block_3 : checkRange 0 1287 (checkStepAt 8 16 8 rad8_16 quota8_16 stateBankCell sharedEBank panelOnes panelMask 3 bank3_8_16 bank4_8_16) = true :=
  checkStepFast_to_checkStep 8 16 8 7 rad8_16 quota8_16 stateBankCell sharedEBank 3 cBank_3 bank3_8_16 bank4_8_16 checkRankInv8_ok cBank_3_eq cMeta_ok_3 step_fast_3

#print axioms step_block_0
#print axioms step_block_1
#print axioms step_block_2
#print axioms step_block_3
end Uniform2754.ChainDetailed.Product.Cell8_16.MetaProbe
