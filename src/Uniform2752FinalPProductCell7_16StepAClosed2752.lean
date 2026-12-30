import ShrinkMetaBank2752
import Uniform2752FinalPProductCell7_16Defs
import Uniform2752FinalPProductCellCompact

/-! Shrink2752.md, Contract metadata from one edge invariant. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell7_16.MetaProbe

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ7
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_0 : PairBank := eval% PairBank.build (contractLeaf 7 16 7 7 0 stateBankCell sharedEBank panelOnes panelMask bank1_7_16) 12 0 1

private theorem cBank_0_eq : cBank_0 =
    buildContractBank 7 16 7 7 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_7_16 := by decide +kernel

private theorem cMeta_ok_0 : checkRange 0 2376 (checkContractMeta 7 16 7 0 stateBankCell sharedEBank) = true :=
  shared_metadata 7 16 0 stateBankCell 0 2376 (by decide)
private abbrev PF0 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 0 cBank_0 bank0_7_16)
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
private theorem sF0_12 : SF0 768 792 := by decide +kernel
private theorem step_fast_0 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 0 cBank_0 bank0_7_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
    ⟨sF0_0, sF0_1, sF0_2, sF0_3, sF0_4, sF0_5, sF0_6, sF0_7, sF0_8, sF0_9, sF0_10, sF0_11, sF0_12, trivial⟩

theorem step_block_0 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 0 bank0_7_16 bank1_7_16) = true :=
  checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 0 cBank_0 bank0_7_16 bank1_7_16 checkRankInv7_ok cBank_0_eq cMeta_ok_0 step_fast_0

/-- Contract leaf function of block `1`. -/
private abbrev cLeaf_1 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 1 stateBankCell sharedEBank panelOnes panelMask bank2_7_16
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
    buildContractBank 7 16 7 7 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_7_16 :=
  PairBank.eq_build_of_navOK cLeaf_1 10 2 4 cBank_1 rfl
    (by decide +kernel)
    ⟨cSub_eq_1_0, cSub_eq_1_1, cSub_eq_1_2, cSub_eq_1_3, trivial⟩

private theorem cMeta_ok_1 : checkRange 0 2376 (checkContractMeta 7 16 7 1 stateBankCell sharedEBank) = true :=
  shared_metadata 7 16 1 stateBankCell 0 2376 (by decide)
private abbrev PF1 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 1 cBank_1 bank1_7_16)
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
private theorem sF1_12 : SF1 768 792 := by decide +kernel
private theorem step_fast_1 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 1 cBank_1 bank1_7_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
    ⟨sF1_0, sF1_1, sF1_2, sF1_3, sF1_4, sF1_5, sF1_6, sF1_7, sF1_8, sF1_9, sF1_10, sF1_11, sF1_12, trivial⟩

theorem step_block_1 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 1 bank1_7_16 bank2_7_16) = true :=
  checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 1 cBank_1 bank1_7_16 bank2_7_16 checkRankInv7_ok cBank_1_eq cMeta_ok_1 step_fast_1

/-- Contract leaf function of block `2`. -/
private abbrev cLeaf_2 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 2 stateBankCell sharedEBank panelOnes panelMask bank3_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_2 : PairBank := eval% PairBank.build cLeaf_2 12 0 1
private abbrev cN_2 (i : ℕ) : PairBank := cBank_2.nav 4 i
private abbrev cE_2 (i : ℕ) : PairBank := PairBank.build cLeaf_2 8 i 16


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


private theorem cBank_2_eq : cBank_2 =
    buildContractBank 7 16 7 7 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_7_16 :=
  PairBank.eq_build_of_navOK cLeaf_2 8 4 16 cBank_2 rfl
    (by decide +kernel)
    ⟨cSub_eq_2_0, cSub_eq_2_1, cSub_eq_2_2, cSub_eq_2_3, cSub_eq_2_4, cSub_eq_2_5, cSub_eq_2_6, cSub_eq_2_7, cSub_eq_2_8, cSub_eq_2_9, cSub_eq_2_10, cSub_eq_2_11, cSub_eq_2_12, cSub_eq_2_13, cSub_eq_2_14, cSub_eq_2_15, trivial⟩

private theorem cMeta_ok_2 : checkRange 0 2376 (checkContractMeta 7 16 7 2 stateBankCell sharedEBank) = true :=
  shared_metadata 7 16 2 stateBankCell 0 2376 (by decide)
private abbrev PF2 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 2 cBank_2 bank2_7_16)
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
private theorem sF2_12 : SF2 768 792 := by decide +kernel
private theorem step_fast_2 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 2 cBank_2 bank2_7_16) = true :=
  checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
    ⟨sF2_0, sF2_1, sF2_2, sF2_3, sF2_4, sF2_5, sF2_6, sF2_7, sF2_8, sF2_9, sF2_10, sF2_11, sF2_12, trivial⟩

theorem step_block_2 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 2 bank2_7_16 bank3_7_16) = true :=
  checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 2 cBank_2 bank2_7_16 bank3_7_16 checkRankInv7_ok cBank_2_eq cMeta_ok_2 step_fast_2

/-- Contract leaf function of block `3`. -/
private abbrev cLeaf_3 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 3 stateBankCell sharedEBank panelOnes panelMask bank4_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_3 : PairBank := eval% PairBank.build cLeaf_3 14 0 1
private abbrev cN_3 (i : ℕ) : PairBank := cBank_3.nav 6 i
private abbrev cE_3 (i : ℕ) : PairBank := PairBank.build cLeaf_3 8 i 64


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


private theorem cBank_3_eq : cBank_3 =
    buildContractBank 7 16 7 7 3 stateBankCell sharedEBank
      panelOnes panelMask bank4_7_16 :=
  PairBank.eq_build_of_navOK cLeaf_3 8 6 64 cBank_3 rfl
    (by decide +kernel)
    ⟨cSub_eq_3_0, cSub_eq_3_1, cSub_eq_3_2, cSub_eq_3_3, cSub_eq_3_4, cSub_eq_3_5, cSub_eq_3_6, cSub_eq_3_7, cSub_eq_3_8, cSub_eq_3_9, cSub_eq_3_10, cSub_eq_3_11, cSub_eq_3_12, cSub_eq_3_13, cSub_eq_3_14, cSub_eq_3_15, cSub_eq_3_16, cSub_eq_3_17, cSub_eq_3_18, cSub_eq_3_19, cSub_eq_3_20, cSub_eq_3_21, cSub_eq_3_22, cSub_eq_3_23, cSub_eq_3_24, cSub_eq_3_25, cSub_eq_3_26, cSub_eq_3_27, cSub_eq_3_28, cSub_eq_3_29, cSub_eq_3_30, cSub_eq_3_31, cSub_eq_3_32, cSub_eq_3_33, cSub_eq_3_34, cSub_eq_3_35, cSub_eq_3_36, cSub_eq_3_37, cSub_eq_3_38, cSub_eq_3_39, cSub_eq_3_40, cSub_eq_3_41, cSub_eq_3_42, cSub_eq_3_43, cSub_eq_3_44, cSub_eq_3_45, cSub_eq_3_46, cSub_eq_3_47, cSub_eq_3_48, cSub_eq_3_49, cSub_eq_3_50, cSub_eq_3_51, cSub_eq_3_52, cSub_eq_3_53, cSub_eq_3_54, cSub_eq_3_55, cSub_eq_3_56, cSub_eq_3_57, cSub_eq_3_58, cSub_eq_3_59, cSub_eq_3_60, cSub_eq_3_61, cSub_eq_3_62, cSub_eq_3_63, trivial⟩

private theorem cMeta_ok_3 : checkRange 0 2376 (checkContractMeta 7 16 7 3 stateBankCell sharedEBank) = true :=
  shared_metadata 7 16 3 stateBankCell 0 2376 (by decide)
private abbrev PF3 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 3 cBank_3 bank3_7_16)
private abbrev SF3 (a b : ℕ) : Prop := checkRange a b PF3 = true
private theorem sF3_0 : SF3 0 32 := by decide +kernel
private theorem sF3_1 : SF3 32 75 := by decide +kernel
private theorem sF3_2 : SF3 75 135 := by decide +kernel
private theorem sF3_3 : SF3 135 178 := by decide +kernel
private theorem sF3_4 : SF3 178 242 := by decide +kernel
private theorem sF3_5 : SF3 242 306 := by decide +kernel
private theorem sF3_6 : SF3 306 368 := by decide +kernel
private theorem sF3_7 : SF3 368 429 := by decide +kernel
private theorem sF3_8 : SF3 429 493 := by decide +kernel
private theorem sF3_9 : SF3 493 557 := by decide +kernel
private theorem sF3_10 : SF3 557 621 := by decide +kernel
private theorem sF3_11 : SF3 621 685 := by decide +kernel
private theorem sF3_12 : SF3 685 749 := by decide +kernel
private theorem sF3_13 : SF3 749 792 := by decide +kernel
private theorem step_fast_3 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 3 cBank_3 bank3_7_16) = true :=
  checkRange_of_cuts [32, 75, 135, 178, 242, 306, 368, 429, 493, 557, 621, 685, 749, 792] 0 (by decide)
    ⟨sF3_0, sF3_1, sF3_2, sF3_3, sF3_4, sF3_5, sF3_6, sF3_7, sF3_8, sF3_9, sF3_10, sF3_11, sF3_12, sF3_13, trivial⟩

theorem step_block_3 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 3 bank3_7_16 bank4_7_16) = true :=
  checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 3 cBank_3 bank3_7_16 bank4_7_16 checkRankInv7_ok cBank_3_eq cMeta_ok_3 step_fast_3

#print axioms step_block_0
#print axioms step_block_1
#print axioms step_block_2
#print axioms step_block_3
end Uniform2754.ChainDetailed.Product.Cell7_16.MetaProbe
