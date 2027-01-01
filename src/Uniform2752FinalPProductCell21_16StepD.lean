import Uniform2752FinalPProductCell21_16Defs
import Uniform2752FinalPProductCell21_16StepE1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell21_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_7 : ℕ → ℕ × ℕ :=
  contractLeafFast 21 16 9 15 7 stateBankCell sharedEBank panelOnes panelMask bank8_21_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 13 0 1

private abbrev cN_7 (i : ℕ) : PairBank := cBank_7.nav 6 i
private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 7 i 64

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
private theorem cSub_eq_7_32 : cN_7 32 = cE_7 32 := by decide +kernel
private theorem cSub_eq_7_33 : cN_7 33 = cE_7 33 := by decide +kernel
private theorem cSub_eq_7_34 : cN_7 34 = cE_7 34 := by decide +kernel
private theorem cSub_eq_7_35 : cN_7 35 = cE_7 35 := by decide +kernel
private theorem cSub_eq_7_36 : cN_7 36 = cE_7 36 := by decide +kernel
private theorem cSub_eq_7_37 : cN_7 37 = cE_7 37 := by decide +kernel
private theorem cSub_eq_7_38 : cN_7 38 = cE_7 38 := by decide +kernel
private theorem cSub_eq_7_39 : cN_7 39 = cE_7 39 := by decide +kernel
private theorem cSub_eq_7_40 : cN_7 40 = cE_7 40 := by decide +kernel
private theorem cSub_eq_7_41 : cN_7 41 = cE_7 41 := by decide +kernel
private theorem cSub_eq_7_42 : cN_7 42 = cE_7 42 := by decide +kernel
private theorem cSub_eq_7_43 : cN_7 43 = cE_7 43 := by decide +kernel
private theorem cSub_eq_7_44 : cN_7 44 = cE_7 44 := by decide +kernel
private theorem cSub_eq_7_45 : cN_7 45 = cE_7 45 := by decide +kernel
private theorem cSub_eq_7_46 : cN_7 46 = cE_7 46 := by decide +kernel
private theorem cSub_eq_7_47 : cN_7 47 = cE_7 47 := by decide +kernel
private theorem cSub_eq_7_48 : cN_7 48 = cE_7 48 := by decide +kernel
private theorem cSub_eq_7_49 : cN_7 49 = cE_7 49 := by decide +kernel
private theorem cSub_eq_7_50 : cN_7 50 = cE_7 50 := by decide +kernel
private theorem cSub_eq_7_51 : cN_7 51 = cE_7 51 := by decide +kernel
private theorem cSub_eq_7_52 : cN_7 52 = cE_7 52 := by decide +kernel
private theorem cSub_eq_7_53 : cN_7 53 = cE_7 53 := by decide +kernel
private theorem cSub_eq_7_54 : cN_7 54 = cE_7 54 := by decide +kernel
private theorem cSub_eq_7_55 : cN_7 55 = cE_7 55 := by decide +kernel
private theorem cSub_eq_7_56 : cN_7 56 = cE_7 56 := by decide +kernel
private theorem cSub_eq_7_57 : cN_7 57 = cE_7 57 := by decide +kernel
private theorem cSub_eq_7_58 : cN_7 58 = cE_7 58 := by decide +kernel
private theorem cSub_eq_7_59 : cN_7 59 = cE_7 59 := by decide +kernel
private theorem cSub_eq_7_60 : cN_7 60 = cE_7 60 := by decide +kernel
private theorem cSub_eq_7_61 : cN_7 61 = cE_7 61 := by decide +kernel
private theorem cSub_eq_7_62 : cN_7 62 = cE_7 62 := by decide +kernel
private theorem cSub_eq_7_63 : cN_7 63 = cE_7 63 := by decide +kernel

private theorem cBank_7_eq :
    cBank_7 = buildContractBank 21 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_21_16 :=
  (PairBank.eq_build_of_navOK cLeaf_7 7 6 64 cBank_7 rfl (by decide +kernel)
    ⟨cSub_eq_7_0, cSub_eq_7_1, cSub_eq_7_2, cSub_eq_7_3, cSub_eq_7_4, cSub_eq_7_5, cSub_eq_7_6, cSub_eq_7_7,
     cSub_eq_7_8, cSub_eq_7_9, cSub_eq_7_10, cSub_eq_7_11, cSub_eq_7_12, cSub_eq_7_13, cSub_eq_7_14, cSub_eq_7_15,
     cSub_eq_7_16, cSub_eq_7_17, cSub_eq_7_18, cSub_eq_7_19, cSub_eq_7_20, cSub_eq_7_21, cSub_eq_7_22, cSub_eq_7_23,
     cSub_eq_7_24, cSub_eq_7_25, cSub_eq_7_26, cSub_eq_7_27, cSub_eq_7_28, cSub_eq_7_29, cSub_eq_7_30, cSub_eq_7_31,
     cSub_eq_7_32, cSub_eq_7_33, cSub_eq_7_34, cSub_eq_7_35, cSub_eq_7_36, cSub_eq_7_37, cSub_eq_7_38, cSub_eq_7_39,
     cSub_eq_7_40, cSub_eq_7_41, cSub_eq_7_42, cSub_eq_7_43, cSub_eq_7_44, cSub_eq_7_45, cSub_eq_7_46, cSub_eq_7_47,
     cSub_eq_7_48, cSub_eq_7_49, cSub_eq_7_50, cSub_eq_7_51, cSub_eq_7_52, cSub_eq_7_53, cSub_eq_7_54, cSub_eq_7_55,
     cSub_eq_7_56, cSub_eq_7_57, cSub_eq_7_58, cSub_eq_7_59, cSub_eq_7_60, cSub_eq_7_61, cSub_eq_7_62, cSub_eq_7_63,
     trivial⟩).trans
    (buildContractBankFast_eq 21 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_21_16)

private theorem cMeta_ok_7 :
    checkRange 0 6006 (checkContractMeta 21 16 9 7 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank7_noSentinel10 : bank7_21_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_7 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 21 16 9 15 rad21_16 quota21_16 stateBankCell 7 cBank_7

private abbrev sN_7 (i : ℕ) : PairBank := bank7_21_16.nav 5 i
private abbrev sE_7 (i : ℕ) : PairBank := PairBank.build sLeaf_7 6 i 32

private theorem sSub_7_0 : sN_7 0 = sE_7 0 := by decide +kernel
private theorem sSub_7_1 : sN_7 1 = sE_7 1 := by decide +kernel
private theorem sSub_7_2 : sN_7 2 = sE_7 2 := by decide +kernel
private theorem sSub_7_3 : sN_7 3 = sE_7 3 := by decide +kernel
private theorem sSub_7_4 : sN_7 4 = sE_7 4 := by decide +kernel
private theorem sSub_7_5 : sN_7 5 = sE_7 5 := by decide +kernel
private theorem sSub_7_6 : sN_7 6 = sE_7 6 := by decide +kernel
private theorem sSub_7_7 : sN_7 7 = sE_7 7 := by decide +kernel
private theorem sSub_7_8 : sN_7 8 = sE_7 8 := by decide +kernel
private theorem sSub_7_9 : sN_7 9 = sE_7 9 := by decide +kernel
private theorem sSub_7_10 : sN_7 10 = sE_7 10 := by decide +kernel
private theorem sSub_7_11 : sN_7 11 = sE_7 11 := by decide +kernel
private theorem sSub_7_12 : sN_7 12 = sE_7 12 := by decide +kernel
private theorem sSub_7_13 : sN_7 13 = sE_7 13 := by decide +kernel
private theorem sSub_7_14 : sN_7 14 = sE_7 14 := by decide +kernel
private theorem sSub_7_15 : sN_7 15 = sE_7 15 := by decide +kernel
private theorem sSub_7_16 : sN_7 16 = sE_7 16 := by decide +kernel
private theorem sSub_7_17 : sN_7 17 = sE_7 17 := by decide +kernel
private theorem sSub_7_18 : sN_7 18 = sE_7 18 := by decide +kernel
private theorem sSub_7_19 : sN_7 19 = sE_7 19 := by decide +kernel
private theorem sSub_7_20 : sN_7 20 = sE_7 20 := by decide +kernel
private theorem sSub_7_21 : sN_7 21 = sE_7 21 := by decide +kernel
private theorem sSub_7_22 : sN_7 22 = sE_7 22 := by decide +kernel
private theorem sSub_7_23 : sN_7 23 = sE_7 23 := by decide +kernel
private theorem sSub_7_24 : sN_7 24 = sE_7 24 := by decide +kernel
private theorem sSub_7_25 : sN_7 25 = sE_7 25 := by decide +kernel
private theorem sSub_7_26 : sN_7 26 = sE_7 26 := by decide +kernel
private theorem sSub_7_27 : sN_7 27 = sE_7 27 := by decide +kernel
private theorem sSub_7_28 : sN_7 28 = sE_7 28 := by decide +kernel
private theorem sSub_7_29 : sN_7 29 = sE_7 29 := by decide +kernel
private theorem sSub_7_30 : sN_7 30 = sE_7 30 := by decide +kernel
private theorem sSub_7_31 : sN_7 31 = sE_7 31 := by decide +kernel

private theorem bank7_eq_checked :
    bank7_21_16 = PairBank.build sLeaf_7 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_7 6 5 32 bank7_21_16 rfl (by decide +kernel)
    ⟨sSub_7_0, sSub_7_1, sSub_7_2, sSub_7_3, sSub_7_4, sSub_7_5, sSub_7_6, sSub_7_7,
     sSub_7_8, sSub_7_9, sSub_7_10, sSub_7_11, sSub_7_12, sSub_7_13, sSub_7_14, sSub_7_15,
     sSub_7_16, sSub_7_17, sSub_7_18, sSub_7_19, sSub_7_20, sSub_7_21, sSub_7_22, sSub_7_23,
     sSub_7_24, sSub_7_25, sSub_7_26, sSub_7_27, sSub_7_28, sSub_7_29, sSub_7_30, sSub_7_31,
     trivial⟩

theorem wf_ok_7 :
    checkRange 0 2002 (checkWellFormedAt 21 stateBankCell 7 bank7_21_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 7 < 11) rfl checkRankInv9_ok
    wf_ok_8 cBank_7_eq cMeta_ok_7 bank7_noSentinel10 bank7_eq_checked).1

theorem step_block_7 :
    checkRange 0 2002 (checkStepAt 21 16 9 rad21_16 quota21_16
      stateBankCell sharedEBank panelOnes panelMask 7 bank7_21_16 bank8_21_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 7 < 11) rfl checkRankInv9_ok
    wf_ok_8 cBank_7_eq cMeta_ok_7 bank7_noSentinel10 bank7_eq_checked).2

#print axioms wf_ok_7
#print axioms step_block_7
end Uniform2754.ChainDetailed.Product.Cell21_16
