import Uniform2752FinalPProductCell18_32Defs
import Uniform2752FinalPProductCell18_16StepC1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell18_32

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private theorem cBank_4_eq :
    Cell18_16.cBank_4 = buildContractBank 18 32 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_18_32 :=
  Cell18_16.cBank_4_eq.trans
    (buildContractBank_congr_j4 18 9 15 15 stateBankCell sharedEBank
      panelOnes panelMask Cell18_16.bank5_18_16)

private theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta 18 32 9 4 stateBankCell sharedEBank) = true := by
  rw [← checkContractMeta_congr_j4 18 9 stateBankCell sharedEBank]
  exact Cell18_16.cMeta_ok_4

private theorem bank4_noSentinel10 : bank4_18_32.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_4 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 18 32 9 15 rad18_32 quota18_32 stateBankCell 4 Cell18_16.cBank_4

private abbrev sN_4 (i : ℕ) : PairBank := bank4_18_32.nav 5 i
private abbrev sE_4 (i : ℕ) : PairBank := PairBank.build sLeaf_4 6 i 32

private theorem sSub_4_0 : sN_4 0 = sE_4 0 := by decide +kernel
private theorem sSub_4_1 : sN_4 1 = sE_4 1 := by decide +kernel
private theorem sSub_4_2 : sN_4 2 = sE_4 2 := by decide +kernel
private theorem sSub_4_3 : sN_4 3 = sE_4 3 := by decide +kernel
private theorem sSub_4_4 : sN_4 4 = sE_4 4 := by decide +kernel
private theorem sSub_4_5 : sN_4 5 = sE_4 5 := by decide +kernel
private theorem sSub_4_6 : sN_4 6 = sE_4 6 := by decide +kernel
private theorem sSub_4_7 : sN_4 7 = sE_4 7 := by decide +kernel
private theorem sSub_4_8 : sN_4 8 = sE_4 8 := by decide +kernel
private theorem sSub_4_9 : sN_4 9 = sE_4 9 := by decide +kernel
private theorem sSub_4_10 : sN_4 10 = sE_4 10 := by decide +kernel
private theorem sSub_4_11 : sN_4 11 = sE_4 11 := by decide +kernel
private theorem sSub_4_12 : sN_4 12 = sE_4 12 := by decide +kernel
private theorem sSub_4_13 : sN_4 13 = sE_4 13 := by decide +kernel
private theorem sSub_4_14 : sN_4 14 = sE_4 14 := by decide +kernel
private theorem sSub_4_15 : sN_4 15 = sE_4 15 := by decide +kernel
private theorem sSub_4_16 : sN_4 16 = sE_4 16 := by decide +kernel
private theorem sSub_4_17 : sN_4 17 = sE_4 17 := by decide +kernel
private theorem sSub_4_18 : sN_4 18 = sE_4 18 := by decide +kernel
private theorem sSub_4_19 : sN_4 19 = sE_4 19 := by decide +kernel
private theorem sSub_4_20 : sN_4 20 = sE_4 20 := by decide +kernel
private theorem sSub_4_21 : sN_4 21 = sE_4 21 := by decide +kernel
private theorem sSub_4_22 : sN_4 22 = sE_4 22 := by decide +kernel
private theorem sSub_4_23 : sN_4 23 = sE_4 23 := by decide +kernel
private theorem sSub_4_24 : sN_4 24 = sE_4 24 := by decide +kernel
private theorem sSub_4_25 : sN_4 25 = sE_4 25 := by decide +kernel
private theorem sSub_4_26 : sN_4 26 = sE_4 26 := by decide +kernel
private theorem sSub_4_27 : sN_4 27 = sE_4 27 := by decide +kernel
private theorem sSub_4_28 : sN_4 28 = sE_4 28 := by decide +kernel
private theorem sSub_4_29 : sN_4 29 = sE_4 29 := by decide +kernel
private theorem sSub_4_30 : sN_4 30 = sE_4 30 := by decide +kernel
private theorem sSub_4_31 : sN_4 31 = sE_4 31 := by decide +kernel

private theorem bank4_eq_checked :
    bank4_18_32 = PairBank.build sLeaf_4 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_4 6 5 32 bank4_18_32 rfl (by decide +kernel)
    ⟨sSub_4_0, sSub_4_1, sSub_4_2, sSub_4_3, sSub_4_4, sSub_4_5, sSub_4_6, sSub_4_7,
     sSub_4_8, sSub_4_9, sSub_4_10, sSub_4_11, sSub_4_12, sSub_4_13, sSub_4_14, sSub_4_15,
     sSub_4_16, sSub_4_17, sSub_4_18, sSub_4_19, sSub_4_20, sSub_4_21, sSub_4_22, sSub_4_23,
     sSub_4_24, sSub_4_25, sSub_4_26, sSub_4_27, sSub_4_28, sSub_4_29, sSub_4_30, sSub_4_31,
     trivial⟩

theorem wf_ok_4 :
    checkRange 0 2002 (checkWellFormedAt 18 stateBankCell 4 bank4_18_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    Cell18_16.wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).1

theorem step_block_4 :
    checkRange 0 2002 (checkStepAt 18 32 9 rad18_32 quota18_32
      stateBankCell sharedEBank panelOnes panelMask 4 bank4_18_32 bank5_18_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    Cell18_16.wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).2

#print axioms wf_ok_4
#print axioms step_block_4
end Uniform2754.ChainDetailed.Product.Cell18_32
