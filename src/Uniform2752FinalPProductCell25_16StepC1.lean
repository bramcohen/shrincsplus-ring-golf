import Uniform2752FinalPProductCell25_16Defs
import Uniform2752FinalPProductCell25_16StepC
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell25_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_4 : ℕ → ℕ × ℕ :=
  contractLeafFast 25 16 9 15 4 stateBankCell sharedEBank panelOnes panelMask bank5_25_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 13 0 1

private abbrev cN_4 (i : ℕ) : PairBank := cBank_4.nav 6 i
private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 7 i 64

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
private theorem cSub_eq_4_32 : cN_4 32 = cE_4 32 := by decide +kernel
private theorem cSub_eq_4_33 : cN_4 33 = cE_4 33 := by decide +kernel
private theorem cSub_eq_4_34 : cN_4 34 = cE_4 34 := by decide +kernel
private theorem cSub_eq_4_35 : cN_4 35 = cE_4 35 := by decide +kernel
private theorem cSub_eq_4_36 : cN_4 36 = cE_4 36 := by decide +kernel
private theorem cSub_eq_4_37 : cN_4 37 = cE_4 37 := by decide +kernel
private theorem cSub_eq_4_38 : cN_4 38 = cE_4 38 := by decide +kernel
private theorem cSub_eq_4_39 : cN_4 39 = cE_4 39 := by decide +kernel
private theorem cSub_eq_4_40 : cN_4 40 = cE_4 40 := by decide +kernel
private theorem cSub_eq_4_41 : cN_4 41 = cE_4 41 := by decide +kernel
private theorem cSub_eq_4_42 : cN_4 42 = cE_4 42 := by decide +kernel
private theorem cSub_eq_4_43 : cN_4 43 = cE_4 43 := by decide +kernel
private theorem cSub_eq_4_44 : cN_4 44 = cE_4 44 := by decide +kernel
private theorem cSub_eq_4_45 : cN_4 45 = cE_4 45 := by decide +kernel
private theorem cSub_eq_4_46 : cN_4 46 = cE_4 46 := by decide +kernel
private theorem cSub_eq_4_47 : cN_4 47 = cE_4 47 := by decide +kernel
private theorem cSub_eq_4_48 : cN_4 48 = cE_4 48 := by decide +kernel
private theorem cSub_eq_4_49 : cN_4 49 = cE_4 49 := by decide +kernel
private theorem cSub_eq_4_50 : cN_4 50 = cE_4 50 := by decide +kernel
private theorem cSub_eq_4_51 : cN_4 51 = cE_4 51 := by decide +kernel
private theorem cSub_eq_4_52 : cN_4 52 = cE_4 52 := by decide +kernel
private theorem cSub_eq_4_53 : cN_4 53 = cE_4 53 := by decide +kernel
private theorem cSub_eq_4_54 : cN_4 54 = cE_4 54 := by decide +kernel
private theorem cSub_eq_4_55 : cN_4 55 = cE_4 55 := by decide +kernel
private theorem cSub_eq_4_56 : cN_4 56 = cE_4 56 := by decide +kernel
private theorem cSub_eq_4_57 : cN_4 57 = cE_4 57 := by decide +kernel
private theorem cSub_eq_4_58 : cN_4 58 = cE_4 58 := by decide +kernel
private theorem cSub_eq_4_59 : cN_4 59 = cE_4 59 := by decide +kernel
private theorem cSub_eq_4_60 : cN_4 60 = cE_4 60 := by decide +kernel
private theorem cSub_eq_4_61 : cN_4 61 = cE_4 61 := by decide +kernel
private theorem cSub_eq_4_62 : cN_4 62 = cE_4 62 := by decide +kernel
private theorem cSub_eq_4_63 : cN_4 63 = cE_4 63 := by decide +kernel

theorem cBank_4_eq :
    cBank_4 = buildContractBank 25 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_25_16 :=
  (PairBank.eq_build_of_navOK cLeaf_4 7 6 64 cBank_4 rfl (by decide +kernel)
    ⟨cSub_eq_4_0, cSub_eq_4_1, cSub_eq_4_2, cSub_eq_4_3, cSub_eq_4_4, cSub_eq_4_5, cSub_eq_4_6, cSub_eq_4_7,
     cSub_eq_4_8, cSub_eq_4_9, cSub_eq_4_10, cSub_eq_4_11, cSub_eq_4_12, cSub_eq_4_13, cSub_eq_4_14, cSub_eq_4_15,
     cSub_eq_4_16, cSub_eq_4_17, cSub_eq_4_18, cSub_eq_4_19, cSub_eq_4_20, cSub_eq_4_21, cSub_eq_4_22, cSub_eq_4_23,
     cSub_eq_4_24, cSub_eq_4_25, cSub_eq_4_26, cSub_eq_4_27, cSub_eq_4_28, cSub_eq_4_29, cSub_eq_4_30, cSub_eq_4_31,
     cSub_eq_4_32, cSub_eq_4_33, cSub_eq_4_34, cSub_eq_4_35, cSub_eq_4_36, cSub_eq_4_37, cSub_eq_4_38, cSub_eq_4_39,
     cSub_eq_4_40, cSub_eq_4_41, cSub_eq_4_42, cSub_eq_4_43, cSub_eq_4_44, cSub_eq_4_45, cSub_eq_4_46, cSub_eq_4_47,
     cSub_eq_4_48, cSub_eq_4_49, cSub_eq_4_50, cSub_eq_4_51, cSub_eq_4_52, cSub_eq_4_53, cSub_eq_4_54, cSub_eq_4_55,
     cSub_eq_4_56, cSub_eq_4_57, cSub_eq_4_58, cSub_eq_4_59, cSub_eq_4_60, cSub_eq_4_61, cSub_eq_4_62, cSub_eq_4_63,
     trivial⟩).trans
    (buildContractBankFast_eq 25 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_25_16)

theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta 25 16 9 4 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank4_noSentinel10 : bank4_25_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_4 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 25 16 9 15 rad25_16 quota25_16 stateBankCell 4 cBank_4

private abbrev sN_4 (i : ℕ) : PairBank := bank4_25_16.nav 5 i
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
    bank4_25_16 = PairBank.build sLeaf_4 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_4 6 5 32 bank4_25_16 rfl (by decide +kernel)
    ⟨sSub_4_0, sSub_4_1, sSub_4_2, sSub_4_3, sSub_4_4, sSub_4_5, sSub_4_6, sSub_4_7,
     sSub_4_8, sSub_4_9, sSub_4_10, sSub_4_11, sSub_4_12, sSub_4_13, sSub_4_14, sSub_4_15,
     sSub_4_16, sSub_4_17, sSub_4_18, sSub_4_19, sSub_4_20, sSub_4_21, sSub_4_22, sSub_4_23,
     sSub_4_24, sSub_4_25, sSub_4_26, sSub_4_27, sSub_4_28, sSub_4_29, sSub_4_30, sSub_4_31,
     trivial⟩

theorem wf_ok_4 :
    checkRange 0 2002 (checkWellFormedAt 25 stateBankCell 4 bank4_25_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).1

theorem step_block_4 :
    checkRange 0 2002 (checkStepAt 25 16 9 rad25_16 quota25_16
      stateBankCell sharedEBank panelOnes panelMask 4 bank4_25_16 bank5_25_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).2

#print axioms cBank_4_eq
#print axioms cMeta_ok_4
#print axioms wf_ok_4
#print axioms step_block_4
end Uniform2754.ChainDetailed.Product.Cell25_16
