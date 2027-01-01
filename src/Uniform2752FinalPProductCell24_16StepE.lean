import Uniform2752FinalPProductCell24_16Defs
import Uniform2752FinalPProductCell24_16StepF
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell24_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_9 : ℕ → ℕ × ℕ :=
  contractLeafFast 24 16 9 15 9 stateBankCell sharedEBank panelOnes panelMask bank10_24_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_9 : PairBank := eval% PairBank.build cLeaf_9 13 0 1

private abbrev cN_9 (i : ℕ) : PairBank := cBank_9.nav 6 i
private abbrev cE_9 (i : ℕ) : PairBank := PairBank.build cLeaf_9 7 i 64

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
private theorem cSub_eq_9_32 : cN_9 32 = cE_9 32 := by decide +kernel
private theorem cSub_eq_9_33 : cN_9 33 = cE_9 33 := by decide +kernel
private theorem cSub_eq_9_34 : cN_9 34 = cE_9 34 := by decide +kernel
private theorem cSub_eq_9_35 : cN_9 35 = cE_9 35 := by decide +kernel
private theorem cSub_eq_9_36 : cN_9 36 = cE_9 36 := by decide +kernel
private theorem cSub_eq_9_37 : cN_9 37 = cE_9 37 := by decide +kernel
private theorem cSub_eq_9_38 : cN_9 38 = cE_9 38 := by decide +kernel
private theorem cSub_eq_9_39 : cN_9 39 = cE_9 39 := by decide +kernel
private theorem cSub_eq_9_40 : cN_9 40 = cE_9 40 := by decide +kernel
private theorem cSub_eq_9_41 : cN_9 41 = cE_9 41 := by decide +kernel
private theorem cSub_eq_9_42 : cN_9 42 = cE_9 42 := by decide +kernel
private theorem cSub_eq_9_43 : cN_9 43 = cE_9 43 := by decide +kernel
private theorem cSub_eq_9_44 : cN_9 44 = cE_9 44 := by decide +kernel
private theorem cSub_eq_9_45 : cN_9 45 = cE_9 45 := by decide +kernel
private theorem cSub_eq_9_46 : cN_9 46 = cE_9 46 := by decide +kernel
private theorem cSub_eq_9_47 : cN_9 47 = cE_9 47 := by decide +kernel
private theorem cSub_eq_9_48 : cN_9 48 = cE_9 48 := by decide +kernel
private theorem cSub_eq_9_49 : cN_9 49 = cE_9 49 := by decide +kernel
private theorem cSub_eq_9_50 : cN_9 50 = cE_9 50 := by decide +kernel
private theorem cSub_eq_9_51 : cN_9 51 = cE_9 51 := by decide +kernel
private theorem cSub_eq_9_52 : cN_9 52 = cE_9 52 := by decide +kernel
private theorem cSub_eq_9_53 : cN_9 53 = cE_9 53 := by decide +kernel
private theorem cSub_eq_9_54 : cN_9 54 = cE_9 54 := by decide +kernel
private theorem cSub_eq_9_55 : cN_9 55 = cE_9 55 := by decide +kernel
private theorem cSub_eq_9_56 : cN_9 56 = cE_9 56 := by decide +kernel
private theorem cSub_eq_9_57 : cN_9 57 = cE_9 57 := by decide +kernel
private theorem cSub_eq_9_58 : cN_9 58 = cE_9 58 := by decide +kernel
private theorem cSub_eq_9_59 : cN_9 59 = cE_9 59 := by decide +kernel
private theorem cSub_eq_9_60 : cN_9 60 = cE_9 60 := by decide +kernel
private theorem cSub_eq_9_61 : cN_9 61 = cE_9 61 := by decide +kernel
private theorem cSub_eq_9_62 : cN_9 62 = cE_9 62 := by decide +kernel
private theorem cSub_eq_9_63 : cN_9 63 = cE_9 63 := by decide +kernel

private theorem cBank_9_eq :
    cBank_9 = buildContractBank 24 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_24_16 :=
  (PairBank.eq_build_of_navOK cLeaf_9 7 6 64 cBank_9 rfl (by decide +kernel)
    ⟨cSub_eq_9_0, cSub_eq_9_1, cSub_eq_9_2, cSub_eq_9_3, cSub_eq_9_4, cSub_eq_9_5, cSub_eq_9_6, cSub_eq_9_7,
     cSub_eq_9_8, cSub_eq_9_9, cSub_eq_9_10, cSub_eq_9_11, cSub_eq_9_12, cSub_eq_9_13, cSub_eq_9_14, cSub_eq_9_15,
     cSub_eq_9_16, cSub_eq_9_17, cSub_eq_9_18, cSub_eq_9_19, cSub_eq_9_20, cSub_eq_9_21, cSub_eq_9_22, cSub_eq_9_23,
     cSub_eq_9_24, cSub_eq_9_25, cSub_eq_9_26, cSub_eq_9_27, cSub_eq_9_28, cSub_eq_9_29, cSub_eq_9_30, cSub_eq_9_31,
     cSub_eq_9_32, cSub_eq_9_33, cSub_eq_9_34, cSub_eq_9_35, cSub_eq_9_36, cSub_eq_9_37, cSub_eq_9_38, cSub_eq_9_39,
     cSub_eq_9_40, cSub_eq_9_41, cSub_eq_9_42, cSub_eq_9_43, cSub_eq_9_44, cSub_eq_9_45, cSub_eq_9_46, cSub_eq_9_47,
     cSub_eq_9_48, cSub_eq_9_49, cSub_eq_9_50, cSub_eq_9_51, cSub_eq_9_52, cSub_eq_9_53, cSub_eq_9_54, cSub_eq_9_55,
     cSub_eq_9_56, cSub_eq_9_57, cSub_eq_9_58, cSub_eq_9_59, cSub_eq_9_60, cSub_eq_9_61, cSub_eq_9_62, cSub_eq_9_63,
     trivial⟩).trans
    (buildContractBankFast_eq 24 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_24_16)

private theorem cMeta_ok_9 :
    checkRange 0 6006 (checkContractMeta 24 16 9 9 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank9_noSentinel10 : bank9_24_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_9 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 24 16 9 15 rad24_16 quota24_16 stateBankCell 9 cBank_9

private abbrev sN_9 (i : ℕ) : PairBank := bank9_24_16.nav 5 i
private abbrev sE_9 (i : ℕ) : PairBank := PairBank.build sLeaf_9 6 i 32

private theorem sSub_9_0 : sN_9 0 = sE_9 0 := by decide +kernel
private theorem sSub_9_1 : sN_9 1 = sE_9 1 := by decide +kernel
private theorem sSub_9_2 : sN_9 2 = sE_9 2 := by decide +kernel
private theorem sSub_9_3 : sN_9 3 = sE_9 3 := by decide +kernel
private theorem sSub_9_4 : sN_9 4 = sE_9 4 := by decide +kernel
private theorem sSub_9_5 : sN_9 5 = sE_9 5 := by decide +kernel
private theorem sSub_9_6 : sN_9 6 = sE_9 6 := by decide +kernel
private theorem sSub_9_7 : sN_9 7 = sE_9 7 := by decide +kernel
private theorem sSub_9_8 : sN_9 8 = sE_9 8 := by decide +kernel
private theorem sSub_9_9 : sN_9 9 = sE_9 9 := by decide +kernel
private theorem sSub_9_10 : sN_9 10 = sE_9 10 := by decide +kernel
private theorem sSub_9_11 : sN_9 11 = sE_9 11 := by decide +kernel
private theorem sSub_9_12 : sN_9 12 = sE_9 12 := by decide +kernel
private theorem sSub_9_13 : sN_9 13 = sE_9 13 := by decide +kernel
private theorem sSub_9_14 : sN_9 14 = sE_9 14 := by decide +kernel
private theorem sSub_9_15 : sN_9 15 = sE_9 15 := by decide +kernel
private theorem sSub_9_16 : sN_9 16 = sE_9 16 := by decide +kernel
private theorem sSub_9_17 : sN_9 17 = sE_9 17 := by decide +kernel
private theorem sSub_9_18 : sN_9 18 = sE_9 18 := by decide +kernel
private theorem sSub_9_19 : sN_9 19 = sE_9 19 := by decide +kernel
private theorem sSub_9_20 : sN_9 20 = sE_9 20 := by decide +kernel
private theorem sSub_9_21 : sN_9 21 = sE_9 21 := by decide +kernel
private theorem sSub_9_22 : sN_9 22 = sE_9 22 := by decide +kernel
private theorem sSub_9_23 : sN_9 23 = sE_9 23 := by decide +kernel
private theorem sSub_9_24 : sN_9 24 = sE_9 24 := by decide +kernel
private theorem sSub_9_25 : sN_9 25 = sE_9 25 := by decide +kernel
private theorem sSub_9_26 : sN_9 26 = sE_9 26 := by decide +kernel
private theorem sSub_9_27 : sN_9 27 = sE_9 27 := by decide +kernel
private theorem sSub_9_28 : sN_9 28 = sE_9 28 := by decide +kernel
private theorem sSub_9_29 : sN_9 29 = sE_9 29 := by decide +kernel
private theorem sSub_9_30 : sN_9 30 = sE_9 30 := by decide +kernel
private theorem sSub_9_31 : sN_9 31 = sE_9 31 := by decide +kernel

private theorem bank9_eq_checked :
    bank9_24_16 = PairBank.build sLeaf_9 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_9 6 5 32 bank9_24_16 rfl (by decide +kernel)
    ⟨sSub_9_0, sSub_9_1, sSub_9_2, sSub_9_3, sSub_9_4, sSub_9_5, sSub_9_6, sSub_9_7,
     sSub_9_8, sSub_9_9, sSub_9_10, sSub_9_11, sSub_9_12, sSub_9_13, sSub_9_14, sSub_9_15,
     sSub_9_16, sSub_9_17, sSub_9_18, sSub_9_19, sSub_9_20, sSub_9_21, sSub_9_22, sSub_9_23,
     sSub_9_24, sSub_9_25, sSub_9_26, sSub_9_27, sSub_9_28, sSub_9_29, sSub_9_30, sSub_9_31,
     trivial⟩

theorem wf_ok_9 :
    checkRange 0 2002 (checkWellFormedAt 24 stateBankCell 9 bank9_24_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 9 < 11) rfl checkRankInv9_ok
    wf_ok_10 cBank_9_eq cMeta_ok_9 bank9_noSentinel10 bank9_eq_checked).1

theorem step_block_9 :
    checkRange 0 2002 (checkStepAt 24 16 9 rad24_16 quota24_16
      stateBankCell sharedEBank panelOnes panelMask 9 bank9_24_16 bank10_24_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 9 < 11) rfl checkRankInv9_ok
    wf_ok_10 cBank_9_eq cMeta_ok_9 bank9_noSentinel10 bank9_eq_checked).2

#print axioms wf_ok_9
#print axioms step_block_9
end Uniform2754.ChainDetailed.Product.Cell24_16
