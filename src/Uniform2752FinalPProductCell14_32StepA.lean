import Uniform2752FinalPProductCell14_32Defs
import Uniform2752FinalPProductCell14_32StepB2
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_32

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_2 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 32 9 15 2 stateBankCell sharedEBank panelOnes panelMask bank3_14_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_2 : PairBank := eval% PairBank.build cLeaf_2 13 0 1

private abbrev cN_2 (i : ℕ) : PairBank := cBank_2.nav 6 i
private abbrev cE_2 (i : ℕ) : PairBank := PairBank.build cLeaf_2 7 i 64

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
private theorem cSub_eq_2_32 : cN_2 32 = cE_2 32 := by decide +kernel
private theorem cSub_eq_2_33 : cN_2 33 = cE_2 33 := by decide +kernel
private theorem cSub_eq_2_34 : cN_2 34 = cE_2 34 := by decide +kernel
private theorem cSub_eq_2_35 : cN_2 35 = cE_2 35 := by decide +kernel
private theorem cSub_eq_2_36 : cN_2 36 = cE_2 36 := by decide +kernel
private theorem cSub_eq_2_37 : cN_2 37 = cE_2 37 := by decide +kernel
private theorem cSub_eq_2_38 : cN_2 38 = cE_2 38 := by decide +kernel
private theorem cSub_eq_2_39 : cN_2 39 = cE_2 39 := by decide +kernel
private theorem cSub_eq_2_40 : cN_2 40 = cE_2 40 := by decide +kernel
private theorem cSub_eq_2_41 : cN_2 41 = cE_2 41 := by decide +kernel
private theorem cSub_eq_2_42 : cN_2 42 = cE_2 42 := by decide +kernel
private theorem cSub_eq_2_43 : cN_2 43 = cE_2 43 := by decide +kernel
private theorem cSub_eq_2_44 : cN_2 44 = cE_2 44 := by decide +kernel
private theorem cSub_eq_2_45 : cN_2 45 = cE_2 45 := by decide +kernel
private theorem cSub_eq_2_46 : cN_2 46 = cE_2 46 := by decide +kernel
private theorem cSub_eq_2_47 : cN_2 47 = cE_2 47 := by decide +kernel
private theorem cSub_eq_2_48 : cN_2 48 = cE_2 48 := by decide +kernel
private theorem cSub_eq_2_49 : cN_2 49 = cE_2 49 := by decide +kernel
private theorem cSub_eq_2_50 : cN_2 50 = cE_2 50 := by decide +kernel
private theorem cSub_eq_2_51 : cN_2 51 = cE_2 51 := by decide +kernel
private theorem cSub_eq_2_52 : cN_2 52 = cE_2 52 := by decide +kernel
private theorem cSub_eq_2_53 : cN_2 53 = cE_2 53 := by decide +kernel
private theorem cSub_eq_2_54 : cN_2 54 = cE_2 54 := by decide +kernel
private theorem cSub_eq_2_55 : cN_2 55 = cE_2 55 := by decide +kernel
private theorem cSub_eq_2_56 : cN_2 56 = cE_2 56 := by decide +kernel
private theorem cSub_eq_2_57 : cN_2 57 = cE_2 57 := by decide +kernel
private theorem cSub_eq_2_58 : cN_2 58 = cE_2 58 := by decide +kernel
private theorem cSub_eq_2_59 : cN_2 59 = cE_2 59 := by decide +kernel
private theorem cSub_eq_2_60 : cN_2 60 = cE_2 60 := by decide +kernel
private theorem cSub_eq_2_61 : cN_2 61 = cE_2 61 := by decide +kernel
private theorem cSub_eq_2_62 : cN_2 62 = cE_2 62 := by decide +kernel
private theorem cSub_eq_2_63 : cN_2 63 = cE_2 63 := by decide +kernel

private theorem cBank_2_eq :
    cBank_2 = buildContractBank 14 32 9 15 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_14_32 :=
  (PairBank.eq_build_of_navOK cLeaf_2 7 6 64 cBank_2 rfl (by decide +kernel)
    ⟨cSub_eq_2_0, cSub_eq_2_1, cSub_eq_2_2, cSub_eq_2_3, cSub_eq_2_4, cSub_eq_2_5, cSub_eq_2_6, cSub_eq_2_7,
     cSub_eq_2_8, cSub_eq_2_9, cSub_eq_2_10, cSub_eq_2_11, cSub_eq_2_12, cSub_eq_2_13, cSub_eq_2_14, cSub_eq_2_15,
     cSub_eq_2_16, cSub_eq_2_17, cSub_eq_2_18, cSub_eq_2_19, cSub_eq_2_20, cSub_eq_2_21, cSub_eq_2_22, cSub_eq_2_23,
     cSub_eq_2_24, cSub_eq_2_25, cSub_eq_2_26, cSub_eq_2_27, cSub_eq_2_28, cSub_eq_2_29, cSub_eq_2_30, cSub_eq_2_31,
     cSub_eq_2_32, cSub_eq_2_33, cSub_eq_2_34, cSub_eq_2_35, cSub_eq_2_36, cSub_eq_2_37, cSub_eq_2_38, cSub_eq_2_39,
     cSub_eq_2_40, cSub_eq_2_41, cSub_eq_2_42, cSub_eq_2_43, cSub_eq_2_44, cSub_eq_2_45, cSub_eq_2_46, cSub_eq_2_47,
     cSub_eq_2_48, cSub_eq_2_49, cSub_eq_2_50, cSub_eq_2_51, cSub_eq_2_52, cSub_eq_2_53, cSub_eq_2_54, cSub_eq_2_55,
     cSub_eq_2_56, cSub_eq_2_57, cSub_eq_2_58, cSub_eq_2_59, cSub_eq_2_60, cSub_eq_2_61, cSub_eq_2_62, cSub_eq_2_63,
     trivial⟩).trans
    (buildContractBankFast_eq 14 32 9 15 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_14_32)

private theorem cMeta_ok_2 :
    checkRange 0 6006 (checkContractMeta 14 32 9 2 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank2_noSentinel10 : bank2_14_32.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_2 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 32 9 15 rad14_32 quota14_32 stateBankCell 2 cBank_2

private abbrev sN_2 (i : ℕ) : PairBank := bank2_14_32.nav 5 i
private abbrev sE_2 (i : ℕ) : PairBank := PairBank.build sLeaf_2 6 i 32

private theorem sSub_2_0 : sN_2 0 = sE_2 0 := by decide +kernel
private theorem sSub_2_1 : sN_2 1 = sE_2 1 := by decide +kernel
private theorem sSub_2_2 : sN_2 2 = sE_2 2 := by decide +kernel
private theorem sSub_2_3 : sN_2 3 = sE_2 3 := by decide +kernel
private theorem sSub_2_4 : sN_2 4 = sE_2 4 := by decide +kernel
private theorem sSub_2_5 : sN_2 5 = sE_2 5 := by decide +kernel
private theorem sSub_2_6 : sN_2 6 = sE_2 6 := by decide +kernel
private theorem sSub_2_7 : sN_2 7 = sE_2 7 := by decide +kernel
private theorem sSub_2_8 : sN_2 8 = sE_2 8 := by decide +kernel
private theorem sSub_2_9 : sN_2 9 = sE_2 9 := by decide +kernel
private theorem sSub_2_10 : sN_2 10 = sE_2 10 := by decide +kernel
private theorem sSub_2_11 : sN_2 11 = sE_2 11 := by decide +kernel
private theorem sSub_2_12 : sN_2 12 = sE_2 12 := by decide +kernel
private theorem sSub_2_13 : sN_2 13 = sE_2 13 := by decide +kernel
private theorem sSub_2_14 : sN_2 14 = sE_2 14 := by decide +kernel
private theorem sSub_2_15 : sN_2 15 = sE_2 15 := by decide +kernel
private theorem sSub_2_16 : sN_2 16 = sE_2 16 := by decide +kernel
private theorem sSub_2_17 : sN_2 17 = sE_2 17 := by decide +kernel
private theorem sSub_2_18 : sN_2 18 = sE_2 18 := by decide +kernel
private theorem sSub_2_19 : sN_2 19 = sE_2 19 := by decide +kernel
private theorem sSub_2_20 : sN_2 20 = sE_2 20 := by decide +kernel
private theorem sSub_2_21 : sN_2 21 = sE_2 21 := by decide +kernel
private theorem sSub_2_22 : sN_2 22 = sE_2 22 := by decide +kernel
private theorem sSub_2_23 : sN_2 23 = sE_2 23 := by decide +kernel
private theorem sSub_2_24 : sN_2 24 = sE_2 24 := by decide +kernel
private theorem sSub_2_25 : sN_2 25 = sE_2 25 := by decide +kernel
private theorem sSub_2_26 : sN_2 26 = sE_2 26 := by decide +kernel
private theorem sSub_2_27 : sN_2 27 = sE_2 27 := by decide +kernel
private theorem sSub_2_28 : sN_2 28 = sE_2 28 := by decide +kernel
private theorem sSub_2_29 : sN_2 29 = sE_2 29 := by decide +kernel
private theorem sSub_2_30 : sN_2 30 = sE_2 30 := by decide +kernel
private theorem sSub_2_31 : sN_2 31 = sE_2 31 := by decide +kernel

private theorem bank2_eq_checked :
    bank2_14_32 = PairBank.build sLeaf_2 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_2 6 5 32 bank2_14_32 rfl (by decide +kernel)
    ⟨sSub_2_0, sSub_2_1, sSub_2_2, sSub_2_3, sSub_2_4, sSub_2_5, sSub_2_6, sSub_2_7,
     sSub_2_8, sSub_2_9, sSub_2_10, sSub_2_11, sSub_2_12, sSub_2_13, sSub_2_14, sSub_2_15,
     sSub_2_16, sSub_2_17, sSub_2_18, sSub_2_19, sSub_2_20, sSub_2_21, sSub_2_22, sSub_2_23,
     sSub_2_24, sSub_2_25, sSub_2_26, sSub_2_27, sSub_2_28, sSub_2_29, sSub_2_30, sSub_2_31,
     trivial⟩

theorem wf_ok_2 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 2 bank2_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 2 < 11) rfl checkRankInv9_ok
    wf_ok_3 cBank_2_eq cMeta_ok_2 bank2_noSentinel10 bank2_eq_checked).1

theorem step_block_2 :
    checkRange 0 2002 (checkStepAt 14 32 9 rad14_32 quota14_32
      stateBankCell sharedEBank panelOnes panelMask 2 bank2_14_32 bank3_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 2 < 11) rfl checkRankInv9_ok
    wf_ok_3 cBank_2_eq cMeta_ok_2 bank2_noSentinel10 bank2_eq_checked).2

private abbrev cLeaf_1 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 32 9 15 1 stateBankCell sharedEBank panelOnes panelMask bank2_14_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_1 : PairBank := eval% PairBank.build cLeaf_1 13 0 1

private abbrev cN_1 (i : ℕ) : PairBank := cBank_1.nav 6 i
private abbrev cE_1 (i : ℕ) : PairBank := PairBank.build cLeaf_1 7 i 64

private theorem cSub_eq_1_0 : cN_1 0 = cE_1 0 := by decide +kernel
private theorem cSub_eq_1_1 : cN_1 1 = cE_1 1 := by decide +kernel
private theorem cSub_eq_1_2 : cN_1 2 = cE_1 2 := by decide +kernel
private theorem cSub_eq_1_3 : cN_1 3 = cE_1 3 := by decide +kernel
private theorem cSub_eq_1_4 : cN_1 4 = cE_1 4 := by decide +kernel
private theorem cSub_eq_1_5 : cN_1 5 = cE_1 5 := by decide +kernel
private theorem cSub_eq_1_6 : cN_1 6 = cE_1 6 := by decide +kernel
private theorem cSub_eq_1_7 : cN_1 7 = cE_1 7 := by decide +kernel
private theorem cSub_eq_1_8 : cN_1 8 = cE_1 8 := by decide +kernel
private theorem cSub_eq_1_9 : cN_1 9 = cE_1 9 := by decide +kernel
private theorem cSub_eq_1_10 : cN_1 10 = cE_1 10 := by decide +kernel
private theorem cSub_eq_1_11 : cN_1 11 = cE_1 11 := by decide +kernel
private theorem cSub_eq_1_12 : cN_1 12 = cE_1 12 := by decide +kernel
private theorem cSub_eq_1_13 : cN_1 13 = cE_1 13 := by decide +kernel
private theorem cSub_eq_1_14 : cN_1 14 = cE_1 14 := by decide +kernel
private theorem cSub_eq_1_15 : cN_1 15 = cE_1 15 := by decide +kernel
private theorem cSub_eq_1_16 : cN_1 16 = cE_1 16 := by decide +kernel
private theorem cSub_eq_1_17 : cN_1 17 = cE_1 17 := by decide +kernel
private theorem cSub_eq_1_18 : cN_1 18 = cE_1 18 := by decide +kernel
private theorem cSub_eq_1_19 : cN_1 19 = cE_1 19 := by decide +kernel
private theorem cSub_eq_1_20 : cN_1 20 = cE_1 20 := by decide +kernel
private theorem cSub_eq_1_21 : cN_1 21 = cE_1 21 := by decide +kernel
private theorem cSub_eq_1_22 : cN_1 22 = cE_1 22 := by decide +kernel
private theorem cSub_eq_1_23 : cN_1 23 = cE_1 23 := by decide +kernel
private theorem cSub_eq_1_24 : cN_1 24 = cE_1 24 := by decide +kernel
private theorem cSub_eq_1_25 : cN_1 25 = cE_1 25 := by decide +kernel
private theorem cSub_eq_1_26 : cN_1 26 = cE_1 26 := by decide +kernel
private theorem cSub_eq_1_27 : cN_1 27 = cE_1 27 := by decide +kernel
private theorem cSub_eq_1_28 : cN_1 28 = cE_1 28 := by decide +kernel
private theorem cSub_eq_1_29 : cN_1 29 = cE_1 29 := by decide +kernel
private theorem cSub_eq_1_30 : cN_1 30 = cE_1 30 := by decide +kernel
private theorem cSub_eq_1_31 : cN_1 31 = cE_1 31 := by decide +kernel
private theorem cSub_eq_1_32 : cN_1 32 = cE_1 32 := by decide +kernel
private theorem cSub_eq_1_33 : cN_1 33 = cE_1 33 := by decide +kernel
private theorem cSub_eq_1_34 : cN_1 34 = cE_1 34 := by decide +kernel
private theorem cSub_eq_1_35 : cN_1 35 = cE_1 35 := by decide +kernel
private theorem cSub_eq_1_36 : cN_1 36 = cE_1 36 := by decide +kernel
private theorem cSub_eq_1_37 : cN_1 37 = cE_1 37 := by decide +kernel
private theorem cSub_eq_1_38 : cN_1 38 = cE_1 38 := by decide +kernel
private theorem cSub_eq_1_39 : cN_1 39 = cE_1 39 := by decide +kernel
private theorem cSub_eq_1_40 : cN_1 40 = cE_1 40 := by decide +kernel
private theorem cSub_eq_1_41 : cN_1 41 = cE_1 41 := by decide +kernel
private theorem cSub_eq_1_42 : cN_1 42 = cE_1 42 := by decide +kernel
private theorem cSub_eq_1_43 : cN_1 43 = cE_1 43 := by decide +kernel
private theorem cSub_eq_1_44 : cN_1 44 = cE_1 44 := by decide +kernel
private theorem cSub_eq_1_45 : cN_1 45 = cE_1 45 := by decide +kernel
private theorem cSub_eq_1_46 : cN_1 46 = cE_1 46 := by decide +kernel
private theorem cSub_eq_1_47 : cN_1 47 = cE_1 47 := by decide +kernel
private theorem cSub_eq_1_48 : cN_1 48 = cE_1 48 := by decide +kernel
private theorem cSub_eq_1_49 : cN_1 49 = cE_1 49 := by decide +kernel
private theorem cSub_eq_1_50 : cN_1 50 = cE_1 50 := by decide +kernel
private theorem cSub_eq_1_51 : cN_1 51 = cE_1 51 := by decide +kernel
private theorem cSub_eq_1_52 : cN_1 52 = cE_1 52 := by decide +kernel
private theorem cSub_eq_1_53 : cN_1 53 = cE_1 53 := by decide +kernel
private theorem cSub_eq_1_54 : cN_1 54 = cE_1 54 := by decide +kernel
private theorem cSub_eq_1_55 : cN_1 55 = cE_1 55 := by decide +kernel
private theorem cSub_eq_1_56 : cN_1 56 = cE_1 56 := by decide +kernel
private theorem cSub_eq_1_57 : cN_1 57 = cE_1 57 := by decide +kernel
private theorem cSub_eq_1_58 : cN_1 58 = cE_1 58 := by decide +kernel
private theorem cSub_eq_1_59 : cN_1 59 = cE_1 59 := by decide +kernel
private theorem cSub_eq_1_60 : cN_1 60 = cE_1 60 := by decide +kernel
private theorem cSub_eq_1_61 : cN_1 61 = cE_1 61 := by decide +kernel
private theorem cSub_eq_1_62 : cN_1 62 = cE_1 62 := by decide +kernel
private theorem cSub_eq_1_63 : cN_1 63 = cE_1 63 := by decide +kernel

private theorem cBank_1_eq :
    cBank_1 = buildContractBank 14 32 9 15 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_14_32 :=
  (PairBank.eq_build_of_navOK cLeaf_1 7 6 64 cBank_1 rfl (by decide +kernel)
    ⟨cSub_eq_1_0, cSub_eq_1_1, cSub_eq_1_2, cSub_eq_1_3, cSub_eq_1_4, cSub_eq_1_5, cSub_eq_1_6, cSub_eq_1_7,
     cSub_eq_1_8, cSub_eq_1_9, cSub_eq_1_10, cSub_eq_1_11, cSub_eq_1_12, cSub_eq_1_13, cSub_eq_1_14, cSub_eq_1_15,
     cSub_eq_1_16, cSub_eq_1_17, cSub_eq_1_18, cSub_eq_1_19, cSub_eq_1_20, cSub_eq_1_21, cSub_eq_1_22, cSub_eq_1_23,
     cSub_eq_1_24, cSub_eq_1_25, cSub_eq_1_26, cSub_eq_1_27, cSub_eq_1_28, cSub_eq_1_29, cSub_eq_1_30, cSub_eq_1_31,
     cSub_eq_1_32, cSub_eq_1_33, cSub_eq_1_34, cSub_eq_1_35, cSub_eq_1_36, cSub_eq_1_37, cSub_eq_1_38, cSub_eq_1_39,
     cSub_eq_1_40, cSub_eq_1_41, cSub_eq_1_42, cSub_eq_1_43, cSub_eq_1_44, cSub_eq_1_45, cSub_eq_1_46, cSub_eq_1_47,
     cSub_eq_1_48, cSub_eq_1_49, cSub_eq_1_50, cSub_eq_1_51, cSub_eq_1_52, cSub_eq_1_53, cSub_eq_1_54, cSub_eq_1_55,
     cSub_eq_1_56, cSub_eq_1_57, cSub_eq_1_58, cSub_eq_1_59, cSub_eq_1_60, cSub_eq_1_61, cSub_eq_1_62, cSub_eq_1_63,
     trivial⟩).trans
    (buildContractBankFast_eq 14 32 9 15 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_14_32)

private theorem cMeta_ok_1 :
    checkRange 0 6006 (checkContractMeta 14 32 9 1 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank1_noSentinel10 : bank1_14_32.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_1 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 32 9 15 rad14_32 quota14_32 stateBankCell 1 cBank_1

private abbrev sN_1 (i : ℕ) : PairBank := bank1_14_32.nav 5 i
private abbrev sE_1 (i : ℕ) : PairBank := PairBank.build sLeaf_1 6 i 32

private theorem sSub_1_0 : sN_1 0 = sE_1 0 := by decide +kernel
private theorem sSub_1_1 : sN_1 1 = sE_1 1 := by decide +kernel
private theorem sSub_1_2 : sN_1 2 = sE_1 2 := by decide +kernel
private theorem sSub_1_3 : sN_1 3 = sE_1 3 := by decide +kernel
private theorem sSub_1_4 : sN_1 4 = sE_1 4 := by decide +kernel
private theorem sSub_1_5 : sN_1 5 = sE_1 5 := by decide +kernel
private theorem sSub_1_6 : sN_1 6 = sE_1 6 := by decide +kernel
private theorem sSub_1_7 : sN_1 7 = sE_1 7 := by decide +kernel
private theorem sSub_1_8 : sN_1 8 = sE_1 8 := by decide +kernel
private theorem sSub_1_9 : sN_1 9 = sE_1 9 := by decide +kernel
private theorem sSub_1_10 : sN_1 10 = sE_1 10 := by decide +kernel
private theorem sSub_1_11 : sN_1 11 = sE_1 11 := by decide +kernel
private theorem sSub_1_12 : sN_1 12 = sE_1 12 := by decide +kernel
private theorem sSub_1_13 : sN_1 13 = sE_1 13 := by decide +kernel
private theorem sSub_1_14 : sN_1 14 = sE_1 14 := by decide +kernel
private theorem sSub_1_15 : sN_1 15 = sE_1 15 := by decide +kernel
private theorem sSub_1_16 : sN_1 16 = sE_1 16 := by decide +kernel
private theorem sSub_1_17 : sN_1 17 = sE_1 17 := by decide +kernel
private theorem sSub_1_18 : sN_1 18 = sE_1 18 := by decide +kernel
private theorem sSub_1_19 : sN_1 19 = sE_1 19 := by decide +kernel
private theorem sSub_1_20 : sN_1 20 = sE_1 20 := by decide +kernel
private theorem sSub_1_21 : sN_1 21 = sE_1 21 := by decide +kernel
private theorem sSub_1_22 : sN_1 22 = sE_1 22 := by decide +kernel
private theorem sSub_1_23 : sN_1 23 = sE_1 23 := by decide +kernel
private theorem sSub_1_24 : sN_1 24 = sE_1 24 := by decide +kernel
private theorem sSub_1_25 : sN_1 25 = sE_1 25 := by decide +kernel
private theorem sSub_1_26 : sN_1 26 = sE_1 26 := by decide +kernel
private theorem sSub_1_27 : sN_1 27 = sE_1 27 := by decide +kernel
private theorem sSub_1_28 : sN_1 28 = sE_1 28 := by decide +kernel
private theorem sSub_1_29 : sN_1 29 = sE_1 29 := by decide +kernel
private theorem sSub_1_30 : sN_1 30 = sE_1 30 := by decide +kernel
private theorem sSub_1_31 : sN_1 31 = sE_1 31 := by decide +kernel

private theorem bank1_eq_checked :
    bank1_14_32 = PairBank.build sLeaf_1 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_1 6 5 32 bank1_14_32 rfl (by decide +kernel)
    ⟨sSub_1_0, sSub_1_1, sSub_1_2, sSub_1_3, sSub_1_4, sSub_1_5, sSub_1_6, sSub_1_7,
     sSub_1_8, sSub_1_9, sSub_1_10, sSub_1_11, sSub_1_12, sSub_1_13, sSub_1_14, sSub_1_15,
     sSub_1_16, sSub_1_17, sSub_1_18, sSub_1_19, sSub_1_20, sSub_1_21, sSub_1_22, sSub_1_23,
     sSub_1_24, sSub_1_25, sSub_1_26, sSub_1_27, sSub_1_28, sSub_1_29, sSub_1_30, sSub_1_31,
     trivial⟩

theorem wf_ok_1 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 1 bank1_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 1 < 11) rfl checkRankInv9_ok
    wf_ok_2 cBank_1_eq cMeta_ok_1 bank1_noSentinel10 bank1_eq_checked).1

theorem step_block_1 :
    checkRange 0 2002 (checkStepAt 14 32 9 rad14_32 quota14_32
      stateBankCell sharedEBank panelOnes panelMask 1 bank1_14_32 bank2_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 1 < 11) rfl checkRankInv9_ok
    wf_ok_2 cBank_1_eq cMeta_ok_1 bank1_noSentinel10 bank1_eq_checked).2

private abbrev cLeaf_0 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 32 9 15 0 stateBankCell sharedEBank panelOnes panelMask bank1_14_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_0 : PairBank := eval% PairBank.build cLeaf_0 13 0 1

private abbrev cN_0 (i : ℕ) : PairBank := cBank_0.nav 6 i
private abbrev cE_0 (i : ℕ) : PairBank := PairBank.build cLeaf_0 7 i 64

private theorem cSub_eq_0_0 : cN_0 0 = cE_0 0 := by decide +kernel
private theorem cSub_eq_0_1 : cN_0 1 = cE_0 1 := by decide +kernel
private theorem cSub_eq_0_2 : cN_0 2 = cE_0 2 := by decide +kernel
private theorem cSub_eq_0_3 : cN_0 3 = cE_0 3 := by decide +kernel
private theorem cSub_eq_0_4 : cN_0 4 = cE_0 4 := by decide +kernel
private theorem cSub_eq_0_5 : cN_0 5 = cE_0 5 := by decide +kernel
private theorem cSub_eq_0_6 : cN_0 6 = cE_0 6 := by decide +kernel
private theorem cSub_eq_0_7 : cN_0 7 = cE_0 7 := by decide +kernel
private theorem cSub_eq_0_8 : cN_0 8 = cE_0 8 := by decide +kernel
private theorem cSub_eq_0_9 : cN_0 9 = cE_0 9 := by decide +kernel
private theorem cSub_eq_0_10 : cN_0 10 = cE_0 10 := by decide +kernel
private theorem cSub_eq_0_11 : cN_0 11 = cE_0 11 := by decide +kernel
private theorem cSub_eq_0_12 : cN_0 12 = cE_0 12 := by decide +kernel
private theorem cSub_eq_0_13 : cN_0 13 = cE_0 13 := by decide +kernel
private theorem cSub_eq_0_14 : cN_0 14 = cE_0 14 := by decide +kernel
private theorem cSub_eq_0_15 : cN_0 15 = cE_0 15 := by decide +kernel
private theorem cSub_eq_0_16 : cN_0 16 = cE_0 16 := by decide +kernel
private theorem cSub_eq_0_17 : cN_0 17 = cE_0 17 := by decide +kernel
private theorem cSub_eq_0_18 : cN_0 18 = cE_0 18 := by decide +kernel
private theorem cSub_eq_0_19 : cN_0 19 = cE_0 19 := by decide +kernel
private theorem cSub_eq_0_20 : cN_0 20 = cE_0 20 := by decide +kernel
private theorem cSub_eq_0_21 : cN_0 21 = cE_0 21 := by decide +kernel
private theorem cSub_eq_0_22 : cN_0 22 = cE_0 22 := by decide +kernel
private theorem cSub_eq_0_23 : cN_0 23 = cE_0 23 := by decide +kernel
private theorem cSub_eq_0_24 : cN_0 24 = cE_0 24 := by decide +kernel
private theorem cSub_eq_0_25 : cN_0 25 = cE_0 25 := by decide +kernel
private theorem cSub_eq_0_26 : cN_0 26 = cE_0 26 := by decide +kernel
private theorem cSub_eq_0_27 : cN_0 27 = cE_0 27 := by decide +kernel
private theorem cSub_eq_0_28 : cN_0 28 = cE_0 28 := by decide +kernel
private theorem cSub_eq_0_29 : cN_0 29 = cE_0 29 := by decide +kernel
private theorem cSub_eq_0_30 : cN_0 30 = cE_0 30 := by decide +kernel
private theorem cSub_eq_0_31 : cN_0 31 = cE_0 31 := by decide +kernel
private theorem cSub_eq_0_32 : cN_0 32 = cE_0 32 := by decide +kernel
private theorem cSub_eq_0_33 : cN_0 33 = cE_0 33 := by decide +kernel
private theorem cSub_eq_0_34 : cN_0 34 = cE_0 34 := by decide +kernel
private theorem cSub_eq_0_35 : cN_0 35 = cE_0 35 := by decide +kernel
private theorem cSub_eq_0_36 : cN_0 36 = cE_0 36 := by decide +kernel
private theorem cSub_eq_0_37 : cN_0 37 = cE_0 37 := by decide +kernel
private theorem cSub_eq_0_38 : cN_0 38 = cE_0 38 := by decide +kernel
private theorem cSub_eq_0_39 : cN_0 39 = cE_0 39 := by decide +kernel
private theorem cSub_eq_0_40 : cN_0 40 = cE_0 40 := by decide +kernel
private theorem cSub_eq_0_41 : cN_0 41 = cE_0 41 := by decide +kernel
private theorem cSub_eq_0_42 : cN_0 42 = cE_0 42 := by decide +kernel
private theorem cSub_eq_0_43 : cN_0 43 = cE_0 43 := by decide +kernel
private theorem cSub_eq_0_44 : cN_0 44 = cE_0 44 := by decide +kernel
private theorem cSub_eq_0_45 : cN_0 45 = cE_0 45 := by decide +kernel
private theorem cSub_eq_0_46 : cN_0 46 = cE_0 46 := by decide +kernel
private theorem cSub_eq_0_47 : cN_0 47 = cE_0 47 := by decide +kernel
private theorem cSub_eq_0_48 : cN_0 48 = cE_0 48 := by decide +kernel
private theorem cSub_eq_0_49 : cN_0 49 = cE_0 49 := by decide +kernel
private theorem cSub_eq_0_50 : cN_0 50 = cE_0 50 := by decide +kernel
private theorem cSub_eq_0_51 : cN_0 51 = cE_0 51 := by decide +kernel
private theorem cSub_eq_0_52 : cN_0 52 = cE_0 52 := by decide +kernel
private theorem cSub_eq_0_53 : cN_0 53 = cE_0 53 := by decide +kernel
private theorem cSub_eq_0_54 : cN_0 54 = cE_0 54 := by decide +kernel
private theorem cSub_eq_0_55 : cN_0 55 = cE_0 55 := by decide +kernel
private theorem cSub_eq_0_56 : cN_0 56 = cE_0 56 := by decide +kernel
private theorem cSub_eq_0_57 : cN_0 57 = cE_0 57 := by decide +kernel
private theorem cSub_eq_0_58 : cN_0 58 = cE_0 58 := by decide +kernel
private theorem cSub_eq_0_59 : cN_0 59 = cE_0 59 := by decide +kernel
private theorem cSub_eq_0_60 : cN_0 60 = cE_0 60 := by decide +kernel
private theorem cSub_eq_0_61 : cN_0 61 = cE_0 61 := by decide +kernel
private theorem cSub_eq_0_62 : cN_0 62 = cE_0 62 := by decide +kernel
private theorem cSub_eq_0_63 : cN_0 63 = cE_0 63 := by decide +kernel

private theorem cBank_0_eq :
    cBank_0 = buildContractBank 14 32 9 15 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_14_32 :=
  (PairBank.eq_build_of_navOK cLeaf_0 7 6 64 cBank_0 rfl (by decide +kernel)
    ⟨cSub_eq_0_0, cSub_eq_0_1, cSub_eq_0_2, cSub_eq_0_3, cSub_eq_0_4, cSub_eq_0_5, cSub_eq_0_6, cSub_eq_0_7,
     cSub_eq_0_8, cSub_eq_0_9, cSub_eq_0_10, cSub_eq_0_11, cSub_eq_0_12, cSub_eq_0_13, cSub_eq_0_14, cSub_eq_0_15,
     cSub_eq_0_16, cSub_eq_0_17, cSub_eq_0_18, cSub_eq_0_19, cSub_eq_0_20, cSub_eq_0_21, cSub_eq_0_22, cSub_eq_0_23,
     cSub_eq_0_24, cSub_eq_0_25, cSub_eq_0_26, cSub_eq_0_27, cSub_eq_0_28, cSub_eq_0_29, cSub_eq_0_30, cSub_eq_0_31,
     cSub_eq_0_32, cSub_eq_0_33, cSub_eq_0_34, cSub_eq_0_35, cSub_eq_0_36, cSub_eq_0_37, cSub_eq_0_38, cSub_eq_0_39,
     cSub_eq_0_40, cSub_eq_0_41, cSub_eq_0_42, cSub_eq_0_43, cSub_eq_0_44, cSub_eq_0_45, cSub_eq_0_46, cSub_eq_0_47,
     cSub_eq_0_48, cSub_eq_0_49, cSub_eq_0_50, cSub_eq_0_51, cSub_eq_0_52, cSub_eq_0_53, cSub_eq_0_54, cSub_eq_0_55,
     cSub_eq_0_56, cSub_eq_0_57, cSub_eq_0_58, cSub_eq_0_59, cSub_eq_0_60, cSub_eq_0_61, cSub_eq_0_62, cSub_eq_0_63,
     trivial⟩).trans
    (buildContractBankFast_eq 14 32 9 15 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_14_32)

private theorem cMeta_ok_0 :
    checkRange 0 6006 (checkContractMeta 14 32 9 0 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank0_noSentinel10 : bank0_14_32.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_0 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 32 9 15 rad14_32 quota14_32 stateBankCell 0 cBank_0

private abbrev sN_0 (i : ℕ) : PairBank := bank0_14_32.nav 5 i
private abbrev sE_0 (i : ℕ) : PairBank := PairBank.build sLeaf_0 6 i 32

private theorem sSub_0_0 : sN_0 0 = sE_0 0 := by decide +kernel
private theorem sSub_0_1 : sN_0 1 = sE_0 1 := by decide +kernel
private theorem sSub_0_2 : sN_0 2 = sE_0 2 := by decide +kernel
private theorem sSub_0_3 : sN_0 3 = sE_0 3 := by decide +kernel
private theorem sSub_0_4 : sN_0 4 = sE_0 4 := by decide +kernel
private theorem sSub_0_5 : sN_0 5 = sE_0 5 := by decide +kernel
private theorem sSub_0_6 : sN_0 6 = sE_0 6 := by decide +kernel
private theorem sSub_0_7 : sN_0 7 = sE_0 7 := by decide +kernel
private theorem sSub_0_8 : sN_0 8 = sE_0 8 := by decide +kernel
private theorem sSub_0_9 : sN_0 9 = sE_0 9 := by decide +kernel
private theorem sSub_0_10 : sN_0 10 = sE_0 10 := by decide +kernel
private theorem sSub_0_11 : sN_0 11 = sE_0 11 := by decide +kernel
private theorem sSub_0_12 : sN_0 12 = sE_0 12 := by decide +kernel
private theorem sSub_0_13 : sN_0 13 = sE_0 13 := by decide +kernel
private theorem sSub_0_14 : sN_0 14 = sE_0 14 := by decide +kernel
private theorem sSub_0_15 : sN_0 15 = sE_0 15 := by decide +kernel
private theorem sSub_0_16 : sN_0 16 = sE_0 16 := by decide +kernel
private theorem sSub_0_17 : sN_0 17 = sE_0 17 := by decide +kernel
private theorem sSub_0_18 : sN_0 18 = sE_0 18 := by decide +kernel
private theorem sSub_0_19 : sN_0 19 = sE_0 19 := by decide +kernel
private theorem sSub_0_20 : sN_0 20 = sE_0 20 := by decide +kernel
private theorem sSub_0_21 : sN_0 21 = sE_0 21 := by decide +kernel
private theorem sSub_0_22 : sN_0 22 = sE_0 22 := by decide +kernel
private theorem sSub_0_23 : sN_0 23 = sE_0 23 := by decide +kernel
private theorem sSub_0_24 : sN_0 24 = sE_0 24 := by decide +kernel
private theorem sSub_0_25 : sN_0 25 = sE_0 25 := by decide +kernel
private theorem sSub_0_26 : sN_0 26 = sE_0 26 := by decide +kernel
private theorem sSub_0_27 : sN_0 27 = sE_0 27 := by decide +kernel
private theorem sSub_0_28 : sN_0 28 = sE_0 28 := by decide +kernel
private theorem sSub_0_29 : sN_0 29 = sE_0 29 := by decide +kernel
private theorem sSub_0_30 : sN_0 30 = sE_0 30 := by decide +kernel
private theorem sSub_0_31 : sN_0 31 = sE_0 31 := by decide +kernel

private theorem bank0_eq_checked :
    bank0_14_32 = PairBank.build sLeaf_0 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_0 6 5 32 bank0_14_32 rfl (by decide +kernel)
    ⟨sSub_0_0, sSub_0_1, sSub_0_2, sSub_0_3, sSub_0_4, sSub_0_5, sSub_0_6, sSub_0_7,
     sSub_0_8, sSub_0_9, sSub_0_10, sSub_0_11, sSub_0_12, sSub_0_13, sSub_0_14, sSub_0_15,
     sSub_0_16, sSub_0_17, sSub_0_18, sSub_0_19, sSub_0_20, sSub_0_21, sSub_0_22, sSub_0_23,
     sSub_0_24, sSub_0_25, sSub_0_26, sSub_0_27, sSub_0_28, sSub_0_29, sSub_0_30, sSub_0_31,
     trivial⟩

theorem wf_ok_0 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 0 bank0_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 0 < 11) rfl checkRankInv9_ok
    wf_ok_1 cBank_0_eq cMeta_ok_0 bank0_noSentinel10 bank0_eq_checked).1

theorem step_block_0 :
    checkRange 0 2002 (checkStepAt 14 32 9 rad14_32 quota14_32
      stateBankCell sharedEBank panelOnes panelMask 0 bank0_14_32 bank1_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 0 < 11) rfl checkRankInv9_ok
    wf_ok_1 cBank_0_eq cMeta_ok_0 bank0_noSentinel10 bank0_eq_checked).2

#print axioms wf_ok_0
#print axioms wf_ok_1
#print axioms wf_ok_2
#print axioms step_block_0
#print axioms step_block_1
#print axioms step_block_2
end Uniform2754.ChainDetailed.Product.Cell14_32
