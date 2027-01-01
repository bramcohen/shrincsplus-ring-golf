import Uniform2752FinalPProductCell15_16Defs
import Uniform2752FinalPProductCell15_16StepE
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell15_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_8 : ℕ → ℕ × ℕ :=
  contractLeafFast 15 16 9 15 8 stateBankCell sharedEBank panelOnes panelMask bank9_15_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_8 : PairBank := eval% PairBank.build cLeaf_8 13 0 1

private abbrev cN_8 (i : ℕ) : PairBank := cBank_8.nav 6 i
private abbrev cE_8 (i : ℕ) : PairBank := PairBank.build cLeaf_8 7 i 64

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
private theorem cSub_eq_8_32 : cN_8 32 = cE_8 32 := by decide +kernel
private theorem cSub_eq_8_33 : cN_8 33 = cE_8 33 := by decide +kernel
private theorem cSub_eq_8_34 : cN_8 34 = cE_8 34 := by decide +kernel
private theorem cSub_eq_8_35 : cN_8 35 = cE_8 35 := by decide +kernel
private theorem cSub_eq_8_36 : cN_8 36 = cE_8 36 := by decide +kernel
private theorem cSub_eq_8_37 : cN_8 37 = cE_8 37 := by decide +kernel
private theorem cSub_eq_8_38 : cN_8 38 = cE_8 38 := by decide +kernel
private theorem cSub_eq_8_39 : cN_8 39 = cE_8 39 := by decide +kernel
private theorem cSub_eq_8_40 : cN_8 40 = cE_8 40 := by decide +kernel
private theorem cSub_eq_8_41 : cN_8 41 = cE_8 41 := by decide +kernel
private theorem cSub_eq_8_42 : cN_8 42 = cE_8 42 := by decide +kernel
private theorem cSub_eq_8_43 : cN_8 43 = cE_8 43 := by decide +kernel
private theorem cSub_eq_8_44 : cN_8 44 = cE_8 44 := by decide +kernel
private theorem cSub_eq_8_45 : cN_8 45 = cE_8 45 := by decide +kernel
private theorem cSub_eq_8_46 : cN_8 46 = cE_8 46 := by decide +kernel
private theorem cSub_eq_8_47 : cN_8 47 = cE_8 47 := by decide +kernel
private theorem cSub_eq_8_48 : cN_8 48 = cE_8 48 := by decide +kernel
private theorem cSub_eq_8_49 : cN_8 49 = cE_8 49 := by decide +kernel
private theorem cSub_eq_8_50 : cN_8 50 = cE_8 50 := by decide +kernel
private theorem cSub_eq_8_51 : cN_8 51 = cE_8 51 := by decide +kernel
private theorem cSub_eq_8_52 : cN_8 52 = cE_8 52 := by decide +kernel
private theorem cSub_eq_8_53 : cN_8 53 = cE_8 53 := by decide +kernel
private theorem cSub_eq_8_54 : cN_8 54 = cE_8 54 := by decide +kernel
private theorem cSub_eq_8_55 : cN_8 55 = cE_8 55 := by decide +kernel
private theorem cSub_eq_8_56 : cN_8 56 = cE_8 56 := by decide +kernel
private theorem cSub_eq_8_57 : cN_8 57 = cE_8 57 := by decide +kernel
private theorem cSub_eq_8_58 : cN_8 58 = cE_8 58 := by decide +kernel
private theorem cSub_eq_8_59 : cN_8 59 = cE_8 59 := by decide +kernel
private theorem cSub_eq_8_60 : cN_8 60 = cE_8 60 := by decide +kernel
private theorem cSub_eq_8_61 : cN_8 61 = cE_8 61 := by decide +kernel
private theorem cSub_eq_8_62 : cN_8 62 = cE_8 62 := by decide +kernel
private theorem cSub_eq_8_63 : cN_8 63 = cE_8 63 := by decide +kernel

private theorem cBank_8_eq :
    cBank_8 = buildContractBank 15 16 9 15 8 stateBankCell sharedEBank
      panelOnes panelMask bank9_15_16 :=
  (PairBank.eq_build_of_navOK cLeaf_8 7 6 64 cBank_8 rfl (by decide +kernel)
    ⟨cSub_eq_8_0, cSub_eq_8_1, cSub_eq_8_2, cSub_eq_8_3, cSub_eq_8_4, cSub_eq_8_5, cSub_eq_8_6, cSub_eq_8_7,
     cSub_eq_8_8, cSub_eq_8_9, cSub_eq_8_10, cSub_eq_8_11, cSub_eq_8_12, cSub_eq_8_13, cSub_eq_8_14, cSub_eq_8_15,
     cSub_eq_8_16, cSub_eq_8_17, cSub_eq_8_18, cSub_eq_8_19, cSub_eq_8_20, cSub_eq_8_21, cSub_eq_8_22, cSub_eq_8_23,
     cSub_eq_8_24, cSub_eq_8_25, cSub_eq_8_26, cSub_eq_8_27, cSub_eq_8_28, cSub_eq_8_29, cSub_eq_8_30, cSub_eq_8_31,
     cSub_eq_8_32, cSub_eq_8_33, cSub_eq_8_34, cSub_eq_8_35, cSub_eq_8_36, cSub_eq_8_37, cSub_eq_8_38, cSub_eq_8_39,
     cSub_eq_8_40, cSub_eq_8_41, cSub_eq_8_42, cSub_eq_8_43, cSub_eq_8_44, cSub_eq_8_45, cSub_eq_8_46, cSub_eq_8_47,
     cSub_eq_8_48, cSub_eq_8_49, cSub_eq_8_50, cSub_eq_8_51, cSub_eq_8_52, cSub_eq_8_53, cSub_eq_8_54, cSub_eq_8_55,
     cSub_eq_8_56, cSub_eq_8_57, cSub_eq_8_58, cSub_eq_8_59, cSub_eq_8_60, cSub_eq_8_61, cSub_eq_8_62, cSub_eq_8_63,
     trivial⟩).trans
    (buildContractBankFast_eq 15 16 9 15 8 stateBankCell sharedEBank
      panelOnes panelMask bank9_15_16)

private theorem cMeta_ok_8 :
    checkRange 0 6006 (checkContractMeta 15 16 9 8 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank8_noSentinel10 : bank8_15_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_8 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 15 16 9 15 rad15_16 quota15_16 stateBankCell 8 cBank_8

private abbrev sN_8 (i : ℕ) : PairBank := bank8_15_16.nav 5 i
private abbrev sE_8 (i : ℕ) : PairBank := PairBank.build sLeaf_8 6 i 32

private theorem sSub_8_0 : sN_8 0 = sE_8 0 := by decide +kernel
private theorem sSub_8_1 : sN_8 1 = sE_8 1 := by decide +kernel
private theorem sSub_8_2 : sN_8 2 = sE_8 2 := by decide +kernel
private theorem sSub_8_3 : sN_8 3 = sE_8 3 := by decide +kernel
private theorem sSub_8_4 : sN_8 4 = sE_8 4 := by decide +kernel
private theorem sSub_8_5 : sN_8 5 = sE_8 5 := by decide +kernel
private theorem sSub_8_6 : sN_8 6 = sE_8 6 := by decide +kernel
private theorem sSub_8_7 : sN_8 7 = sE_8 7 := by decide +kernel
private theorem sSub_8_8 : sN_8 8 = sE_8 8 := by decide +kernel
private theorem sSub_8_9 : sN_8 9 = sE_8 9 := by decide +kernel
private theorem sSub_8_10 : sN_8 10 = sE_8 10 := by decide +kernel
private theorem sSub_8_11 : sN_8 11 = sE_8 11 := by decide +kernel
private theorem sSub_8_12 : sN_8 12 = sE_8 12 := by decide +kernel
private theorem sSub_8_13 : sN_8 13 = sE_8 13 := by decide +kernel
private theorem sSub_8_14 : sN_8 14 = sE_8 14 := by decide +kernel
private theorem sSub_8_15 : sN_8 15 = sE_8 15 := by decide +kernel
private theorem sSub_8_16 : sN_8 16 = sE_8 16 := by decide +kernel
private theorem sSub_8_17 : sN_8 17 = sE_8 17 := by decide +kernel
private theorem sSub_8_18 : sN_8 18 = sE_8 18 := by decide +kernel
private theorem sSub_8_19 : sN_8 19 = sE_8 19 := by decide +kernel
private theorem sSub_8_20 : sN_8 20 = sE_8 20 := by decide +kernel
private theorem sSub_8_21 : sN_8 21 = sE_8 21 := by decide +kernel
private theorem sSub_8_22 : sN_8 22 = sE_8 22 := by decide +kernel
private theorem sSub_8_23 : sN_8 23 = sE_8 23 := by decide +kernel
private theorem sSub_8_24 : sN_8 24 = sE_8 24 := by decide +kernel
private theorem sSub_8_25 : sN_8 25 = sE_8 25 := by decide +kernel
private theorem sSub_8_26 : sN_8 26 = sE_8 26 := by decide +kernel
private theorem sSub_8_27 : sN_8 27 = sE_8 27 := by decide +kernel
private theorem sSub_8_28 : sN_8 28 = sE_8 28 := by decide +kernel
private theorem sSub_8_29 : sN_8 29 = sE_8 29 := by decide +kernel
private theorem sSub_8_30 : sN_8 30 = sE_8 30 := by decide +kernel
private theorem sSub_8_31 : sN_8 31 = sE_8 31 := by decide +kernel

private theorem bank8_eq_checked :
    bank8_15_16 = PairBank.build sLeaf_8 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_8 6 5 32 bank8_15_16 rfl (by decide +kernel)
    ⟨sSub_8_0, sSub_8_1, sSub_8_2, sSub_8_3, sSub_8_4, sSub_8_5, sSub_8_6, sSub_8_7,
     sSub_8_8, sSub_8_9, sSub_8_10, sSub_8_11, sSub_8_12, sSub_8_13, sSub_8_14, sSub_8_15,
     sSub_8_16, sSub_8_17, sSub_8_18, sSub_8_19, sSub_8_20, sSub_8_21, sSub_8_22, sSub_8_23,
     sSub_8_24, sSub_8_25, sSub_8_26, sSub_8_27, sSub_8_28, sSub_8_29, sSub_8_30, sSub_8_31,
     trivial⟩

theorem wf_ok_8 :
    checkRange 0 2002 (checkWellFormedAt 15 stateBankCell 8 bank8_15_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 8 < 11) rfl checkRankInv9_ok
    wf_ok_9 cBank_8_eq cMeta_ok_8 bank8_noSentinel10 bank8_eq_checked).1

theorem step_block_8 :
    checkRange 0 2002 (checkStepAt 15 16 9 rad15_16 quota15_16
      stateBankCell sharedEBank panelOnes panelMask 8 bank8_15_16 bank9_15_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 8 < 11) rfl checkRankInv9_ok
    wf_ok_9 cBank_8_eq cMeta_ok_8 bank8_noSentinel10 bank8_eq_checked).2

#print axioms wf_ok_8
#print axioms step_block_8
end Uniform2754.ChainDetailed.Product.Cell15_16
