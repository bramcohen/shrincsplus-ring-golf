import Uniform2752FinalPProductCell23_16Defs
import Uniform2752FinalPProductCell23_16StepD
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell23_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_6 : ℕ → ℕ × ℕ :=
  contractLeafFast 23 16 9 15 6 stateBankCell sharedEBank panelOnes panelMask bank7_23_16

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

private theorem cBank_6_eq :
    cBank_6 = buildContractBank 23 16 9 15 6 stateBankCell sharedEBank
      panelOnes panelMask bank7_23_16 :=
  (PairBank.eq_build_of_navOK cLeaf_6 7 6 64 cBank_6 rfl (by decide +kernel)
    ⟨cSub_eq_6_0, cSub_eq_6_1, cSub_eq_6_2, cSub_eq_6_3, cSub_eq_6_4, cSub_eq_6_5, cSub_eq_6_6, cSub_eq_6_7,
     cSub_eq_6_8, cSub_eq_6_9, cSub_eq_6_10, cSub_eq_6_11, cSub_eq_6_12, cSub_eq_6_13, cSub_eq_6_14, cSub_eq_6_15,
     cSub_eq_6_16, cSub_eq_6_17, cSub_eq_6_18, cSub_eq_6_19, cSub_eq_6_20, cSub_eq_6_21, cSub_eq_6_22, cSub_eq_6_23,
     cSub_eq_6_24, cSub_eq_6_25, cSub_eq_6_26, cSub_eq_6_27, cSub_eq_6_28, cSub_eq_6_29, cSub_eq_6_30, cSub_eq_6_31,
     cSub_eq_6_32, cSub_eq_6_33, cSub_eq_6_34, cSub_eq_6_35, cSub_eq_6_36, cSub_eq_6_37, cSub_eq_6_38, cSub_eq_6_39,
     cSub_eq_6_40, cSub_eq_6_41, cSub_eq_6_42, cSub_eq_6_43, cSub_eq_6_44, cSub_eq_6_45, cSub_eq_6_46, cSub_eq_6_47,
     cSub_eq_6_48, cSub_eq_6_49, cSub_eq_6_50, cSub_eq_6_51, cSub_eq_6_52, cSub_eq_6_53, cSub_eq_6_54, cSub_eq_6_55,
     cSub_eq_6_56, cSub_eq_6_57, cSub_eq_6_58, cSub_eq_6_59, cSub_eq_6_60, cSub_eq_6_61, cSub_eq_6_62, cSub_eq_6_63,
     trivial⟩).trans
    (buildContractBankFast_eq 23 16 9 15 6 stateBankCell sharedEBank
      panelOnes panelMask bank7_23_16)

private theorem cMeta_ok_6 :
    checkRange 0 6006 (checkContractMeta 23 16 9 6 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank6_noSentinel10 : bank6_23_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_6 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 23 16 9 15 rad23_16 quota23_16 stateBankCell 6 cBank_6

private abbrev sN_6 (i : ℕ) : PairBank := bank6_23_16.nav 5 i
private abbrev sE_6 (i : ℕ) : PairBank := PairBank.build sLeaf_6 6 i 32

private theorem sSub_6_0 : sN_6 0 = sE_6 0 := by decide +kernel
private theorem sSub_6_1 : sN_6 1 = sE_6 1 := by decide +kernel
private theorem sSub_6_2 : sN_6 2 = sE_6 2 := by decide +kernel
private theorem sSub_6_3 : sN_6 3 = sE_6 3 := by decide +kernel
private theorem sSub_6_4 : sN_6 4 = sE_6 4 := by decide +kernel
private theorem sSub_6_5 : sN_6 5 = sE_6 5 := by decide +kernel
private theorem sSub_6_6 : sN_6 6 = sE_6 6 := by decide +kernel
private theorem sSub_6_7 : sN_6 7 = sE_6 7 := by decide +kernel
private theorem sSub_6_8 : sN_6 8 = sE_6 8 := by decide +kernel
private theorem sSub_6_9 : sN_6 9 = sE_6 9 := by decide +kernel
private theorem sSub_6_10 : sN_6 10 = sE_6 10 := by decide +kernel
private theorem sSub_6_11 : sN_6 11 = sE_6 11 := by decide +kernel
private theorem sSub_6_12 : sN_6 12 = sE_6 12 := by decide +kernel
private theorem sSub_6_13 : sN_6 13 = sE_6 13 := by decide +kernel
private theorem sSub_6_14 : sN_6 14 = sE_6 14 := by decide +kernel
private theorem sSub_6_15 : sN_6 15 = sE_6 15 := by decide +kernel
private theorem sSub_6_16 : sN_6 16 = sE_6 16 := by decide +kernel
private theorem sSub_6_17 : sN_6 17 = sE_6 17 := by decide +kernel
private theorem sSub_6_18 : sN_6 18 = sE_6 18 := by decide +kernel
private theorem sSub_6_19 : sN_6 19 = sE_6 19 := by decide +kernel
private theorem sSub_6_20 : sN_6 20 = sE_6 20 := by decide +kernel
private theorem sSub_6_21 : sN_6 21 = sE_6 21 := by decide +kernel
private theorem sSub_6_22 : sN_6 22 = sE_6 22 := by decide +kernel
private theorem sSub_6_23 : sN_6 23 = sE_6 23 := by decide +kernel
private theorem sSub_6_24 : sN_6 24 = sE_6 24 := by decide +kernel
private theorem sSub_6_25 : sN_6 25 = sE_6 25 := by decide +kernel
private theorem sSub_6_26 : sN_6 26 = sE_6 26 := by decide +kernel
private theorem sSub_6_27 : sN_6 27 = sE_6 27 := by decide +kernel
private theorem sSub_6_28 : sN_6 28 = sE_6 28 := by decide +kernel
private theorem sSub_6_29 : sN_6 29 = sE_6 29 := by decide +kernel
private theorem sSub_6_30 : sN_6 30 = sE_6 30 := by decide +kernel
private theorem sSub_6_31 : sN_6 31 = sE_6 31 := by decide +kernel

private theorem bank6_eq_checked :
    bank6_23_16 = PairBank.build sLeaf_6 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_6 6 5 32 bank6_23_16 rfl (by decide +kernel)
    ⟨sSub_6_0, sSub_6_1, sSub_6_2, sSub_6_3, sSub_6_4, sSub_6_5, sSub_6_6, sSub_6_7,
     sSub_6_8, sSub_6_9, sSub_6_10, sSub_6_11, sSub_6_12, sSub_6_13, sSub_6_14, sSub_6_15,
     sSub_6_16, sSub_6_17, sSub_6_18, sSub_6_19, sSub_6_20, sSub_6_21, sSub_6_22, sSub_6_23,
     sSub_6_24, sSub_6_25, sSub_6_26, sSub_6_27, sSub_6_28, sSub_6_29, sSub_6_30, sSub_6_31,
     trivial⟩

theorem wf_ok_6 :
    checkRange 0 2002 (checkWellFormedAt 23 stateBankCell 6 bank6_23_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 6 < 11) rfl checkRankInv9_ok
    wf_ok_7 cBank_6_eq cMeta_ok_6 bank6_noSentinel10 bank6_eq_checked).1

theorem step_block_6 :
    checkRange 0 2002 (checkStepAt 23 16 9 rad23_16 quota23_16
      stateBankCell sharedEBank panelOnes panelMask 6 bank6_23_16 bank7_23_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 6 < 11) rfl checkRankInv9_ok
    wf_ok_7 cBank_6_eq cMeta_ok_6 bank6_noSentinel10 bank6_eq_checked).2

#print axioms wf_ok_6
#print axioms step_block_6
end Uniform2754.ChainDetailed.Product.Cell23_16
