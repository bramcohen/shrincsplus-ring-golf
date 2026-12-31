import Uniform2752FinalPProductCell7_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell7_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.GBankQ7
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
private abbrev cLeaf_4 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 4 stateBankCell sharedEBank panelOnes panelMask bank5_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 12 0 1
private abbrev cN_4 (i : ℕ) : PairBank := cBank_4.nav 4 i
private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 8 i 16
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
private theorem cBank_4_eq : cBank_4 =
  buildContractBank 7 16 7 7 4 stateBankCell sharedEBank
   panelOnes panelMask bank5_7_16 :=
 PairBank.eq_build_of_navOK cLeaf_4 8 4 16 cBank_4 rfl
  (by decide +kernel)
  ⟨cSub_eq_4_0, cSub_eq_4_1, cSub_eq_4_2, cSub_eq_4_3, cSub_eq_4_4, cSub_eq_4_5, cSub_eq_4_6, cSub_eq_4_7, cSub_eq_4_8, cSub_eq_4_9, cSub_eq_4_10, cSub_eq_4_11, cSub_eq_4_12, cSub_eq_4_13, cSub_eq_4_14, cSub_eq_4_15, trivial⟩
private theorem cMeta_ok_4 : checkRange 0 2376 (checkContractMeta 7 16 7 4 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF4 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 4 cBank_4 bank4_7_16)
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
private theorem sF4_12 : SF4 768 792 := by decide +kernel
private theorem step_fast_4 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 4 cBank_4 bank4_7_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
  ⟨sF4_0, sF4_1, sF4_2, sF4_3, sF4_4, sF4_5, sF4_6, sF4_7, sF4_8, sF4_9, sF4_10, sF4_11, sF4_12, trivial⟩
theorem step_block_4 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 4 bank4_7_16 bank5_7_16) = true :=
 checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 4 cBank_4 bank4_7_16 bank5_7_16 checkRankInv7_ok cBank_4_eq cMeta_ok_4 step_fast_4
private abbrev cLeaf_5 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 5 stateBankCell sharedEBank panelOnes panelMask bank6_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 12 0 1
private abbrev cN_5 (i : ℕ) : PairBank := cBank_5.nav 4 i
private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 8 i 16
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
private theorem cBank_5_eq : cBank_5 =
  buildContractBank 7 16 7 7 5 stateBankCell sharedEBank
   panelOnes panelMask bank6_7_16 :=
 PairBank.eq_build_of_navOK cLeaf_5 8 4 16 cBank_5 rfl
  (by decide +kernel)
  ⟨cSub_eq_5_0, cSub_eq_5_1, cSub_eq_5_2, cSub_eq_5_3, cSub_eq_5_4, cSub_eq_5_5, cSub_eq_5_6, cSub_eq_5_7, cSub_eq_5_8, cSub_eq_5_9, cSub_eq_5_10, cSub_eq_5_11, cSub_eq_5_12, cSub_eq_5_13, cSub_eq_5_14, cSub_eq_5_15, trivial⟩
private theorem cMeta_ok_5 : checkRange 0 2376 (checkContractMeta 7 16 7 5 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF5 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 5 cBank_5 bank5_7_16)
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
private theorem sF5_12 : SF5 768 792 := by decide +kernel
private theorem step_fast_5 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 5 cBank_5 bank5_7_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
  ⟨sF5_0, sF5_1, sF5_2, sF5_3, sF5_4, sF5_5, sF5_6, sF5_7, sF5_8, sF5_9, sF5_10, sF5_11, sF5_12, trivial⟩
theorem step_block_5 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 5 bank5_7_16 bank6_7_16) = true :=
 checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 5 cBank_5 bank5_7_16 bank6_7_16 checkRankInv7_ok cBank_5_eq cMeta_ok_5 step_fast_5
private abbrev cLeaf_6 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 6 stateBankCell sharedEBank panelOnes panelMask bank7_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_6 : PairBank := eval% PairBank.build cLeaf_6 12 0 1
private abbrev cN_6 (i : ℕ) : PairBank := cBank_6.nav 4 i
private abbrev cE_6 (i : ℕ) : PairBank := PairBank.build cLeaf_6 8 i 16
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
private theorem cBank_6_eq : cBank_6 =
  buildContractBank 7 16 7 7 6 stateBankCell sharedEBank
   panelOnes panelMask bank7_7_16 :=
 PairBank.eq_build_of_navOK cLeaf_6 8 4 16 cBank_6 rfl
  (by decide +kernel)
  ⟨cSub_eq_6_0, cSub_eq_6_1, cSub_eq_6_2, cSub_eq_6_3, cSub_eq_6_4, cSub_eq_6_5, cSub_eq_6_6, cSub_eq_6_7, cSub_eq_6_8, cSub_eq_6_9, cSub_eq_6_10, cSub_eq_6_11, cSub_eq_6_12, cSub_eq_6_13, cSub_eq_6_14, cSub_eq_6_15, trivial⟩
private theorem cMeta_ok_6 : checkRange 0 2376 (checkContractMeta 7 16 7 6 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF6 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 6 cBank_6 bank6_7_16)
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
private theorem sF6_12 : SF6 768 792 := by decide +kernel
private theorem step_fast_6 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 6 cBank_6 bank6_7_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
  ⟨sF6_0, sF6_1, sF6_2, sF6_3, sF6_4, sF6_5, sF6_6, sF6_7, sF6_8, sF6_9, sF6_10, sF6_11, sF6_12, trivial⟩
theorem step_block_6 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 6 bank6_7_16 bank7_7_16) = true :=
 checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 6 cBank_6 bank6_7_16 bank7_7_16 checkRankInv7_ok cBank_6_eq cMeta_ok_6 step_fast_6
private abbrev cLeaf_7 : ℕ → ℕ × ℕ := contractLeaf 7 16 7 7 7 stateBankCell sharedEBank panelOnes panelMask bank8_7_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 12 0 1
private abbrev cN_7 (i : ℕ) : PairBank := cBank_7.nav 4 i
private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 8 i 16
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
private theorem cBank_7_eq : cBank_7 =
  buildContractBank 7 16 7 7 7 stateBankCell sharedEBank
   panelOnes panelMask bank8_7_16 :=
 PairBank.eq_build_of_navOK cLeaf_7 8 4 16 cBank_7 rfl
  (by decide +kernel)
  ⟨cSub_eq_7_0, cSub_eq_7_1, cSub_eq_7_2, cSub_eq_7_3, cSub_eq_7_4, cSub_eq_7_5, cSub_eq_7_6, cSub_eq_7_7, cSub_eq_7_8, cSub_eq_7_9, cSub_eq_7_10, cSub_eq_7_11, cSub_eq_7_12, cSub_eq_7_13, cSub_eq_7_14, cSub_eq_7_15, trivial⟩
private theorem cMeta_ok_7 : checkRange 0 2376 (checkContractMeta 7 16 7 7 stateBankCell sharedEBank) = true := by decide +kernel
private abbrev PF7 : ℕ → Bool := (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 7 cBank_7 bank7_7_16)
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
private theorem sF7_12 : SF7 768 792 := by decide +kernel
private theorem step_fast_7 : checkRange 0 792 (checkStepFast 7 16 7 7 rad7_16 quota7_16 stateBankCell panelOnes 7 cBank_7 bank7_7_16) = true :=
 checkRange_of_cuts [64, 128, 192, 256, 320, 384, 448, 512, 576, 640, 704, 768, 792] 0 (by decide)
  ⟨sF7_0, sF7_1, sF7_2, sF7_3, sF7_4, sF7_5, sF7_6, sF7_7, sF7_8, sF7_9, sF7_10, sF7_11, sF7_12, trivial⟩
theorem step_block_7 : checkRange 0 792 (checkStepAt 7 16 7 rad7_16 quota7_16 stateBankCell sharedEBank panelOnes panelMask 7 bank7_7_16 bank8_7_16) = true :=
 checkStepFast_to_checkStep 7 16 7 7 rad7_16 quota7_16 stateBankCell sharedEBank 7 cBank_7 bank7_7_16 bank8_7_16 checkRankInv7_ok cBank_7_eq cMeta_ok_7 step_fast_7
#print axioms step_block_4
#print axioms step_block_5
#print axioms step_block_6
#print axioms step_block_7
end Uniform2754.ChainDetailed.Product.Cell7_16
