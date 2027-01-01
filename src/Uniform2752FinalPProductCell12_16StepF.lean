import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductGBankQ12Guard
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_10 : ℕ → ℕ × ℕ :=
  contractLeafFast 12 16 9 15 10 stateBankCell sharedEBank panelOnes panelMask bank11_12_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_10 : PairBank := eval% PairBank.build cLeaf_10 13 0 1

private abbrev cN_10 (i : ℕ) : PairBank := cBank_10.nav 6 i
private abbrev cE_10 (i : ℕ) : PairBank := PairBank.build cLeaf_10 7 i 64

private theorem cSub_eq_10_0 : cN_10 0 = cE_10 0 := by decide +kernel
private theorem cSub_eq_10_1 : cN_10 1 = cE_10 1 := by decide +kernel
private theorem cSub_eq_10_2 : cN_10 2 = cE_10 2 := by decide +kernel
private theorem cSub_eq_10_3 : cN_10 3 = cE_10 3 := by decide +kernel
private theorem cSub_eq_10_4 : cN_10 4 = cE_10 4 := by decide +kernel
private theorem cSub_eq_10_5 : cN_10 5 = cE_10 5 := by decide +kernel
private theorem cSub_eq_10_6 : cN_10 6 = cE_10 6 := by decide +kernel
private theorem cSub_eq_10_7 : cN_10 7 = cE_10 7 := by decide +kernel
private theorem cSub_eq_10_8 : cN_10 8 = cE_10 8 := by decide +kernel
private theorem cSub_eq_10_9 : cN_10 9 = cE_10 9 := by decide +kernel
private theorem cSub_eq_10_10 : cN_10 10 = cE_10 10 := by decide +kernel
private theorem cSub_eq_10_11 : cN_10 11 = cE_10 11 := by decide +kernel
private theorem cSub_eq_10_12 : cN_10 12 = cE_10 12 := by decide +kernel
private theorem cSub_eq_10_13 : cN_10 13 = cE_10 13 := by decide +kernel
private theorem cSub_eq_10_14 : cN_10 14 = cE_10 14 := by decide +kernel
private theorem cSub_eq_10_15 : cN_10 15 = cE_10 15 := by decide +kernel
private theorem cSub_eq_10_16 : cN_10 16 = cE_10 16 := by decide +kernel
private theorem cSub_eq_10_17 : cN_10 17 = cE_10 17 := by decide +kernel
private theorem cSub_eq_10_18 : cN_10 18 = cE_10 18 := by decide +kernel
private theorem cSub_eq_10_19 : cN_10 19 = cE_10 19 := by decide +kernel
private theorem cSub_eq_10_20 : cN_10 20 = cE_10 20 := by decide +kernel
private theorem cSub_eq_10_21 : cN_10 21 = cE_10 21 := by decide +kernel
private theorem cSub_eq_10_22 : cN_10 22 = cE_10 22 := by decide +kernel
private theorem cSub_eq_10_23 : cN_10 23 = cE_10 23 := by decide +kernel
private theorem cSub_eq_10_24 : cN_10 24 = cE_10 24 := by decide +kernel
private theorem cSub_eq_10_25 : cN_10 25 = cE_10 25 := by decide +kernel
private theorem cSub_eq_10_26 : cN_10 26 = cE_10 26 := by decide +kernel
private theorem cSub_eq_10_27 : cN_10 27 = cE_10 27 := by decide +kernel
private theorem cSub_eq_10_28 : cN_10 28 = cE_10 28 := by decide +kernel
private theorem cSub_eq_10_29 : cN_10 29 = cE_10 29 := by decide +kernel
private theorem cSub_eq_10_30 : cN_10 30 = cE_10 30 := by decide +kernel
private theorem cSub_eq_10_31 : cN_10 31 = cE_10 31 := by decide +kernel
private theorem cSub_eq_10_32 : cN_10 32 = cE_10 32 := by decide +kernel
private theorem cSub_eq_10_33 : cN_10 33 = cE_10 33 := by decide +kernel
private theorem cSub_eq_10_34 : cN_10 34 = cE_10 34 := by decide +kernel
private theorem cSub_eq_10_35 : cN_10 35 = cE_10 35 := by decide +kernel
private theorem cSub_eq_10_36 : cN_10 36 = cE_10 36 := by decide +kernel
private theorem cSub_eq_10_37 : cN_10 37 = cE_10 37 := by decide +kernel
private theorem cSub_eq_10_38 : cN_10 38 = cE_10 38 := by decide +kernel
private theorem cSub_eq_10_39 : cN_10 39 = cE_10 39 := by decide +kernel
private theorem cSub_eq_10_40 : cN_10 40 = cE_10 40 := by decide +kernel
private theorem cSub_eq_10_41 : cN_10 41 = cE_10 41 := by decide +kernel
private theorem cSub_eq_10_42 : cN_10 42 = cE_10 42 := by decide +kernel
private theorem cSub_eq_10_43 : cN_10 43 = cE_10 43 := by decide +kernel
private theorem cSub_eq_10_44 : cN_10 44 = cE_10 44 := by decide +kernel
private theorem cSub_eq_10_45 : cN_10 45 = cE_10 45 := by decide +kernel
private theorem cSub_eq_10_46 : cN_10 46 = cE_10 46 := by decide +kernel
private theorem cSub_eq_10_47 : cN_10 47 = cE_10 47 := by decide +kernel
private theorem cSub_eq_10_48 : cN_10 48 = cE_10 48 := by decide +kernel
private theorem cSub_eq_10_49 : cN_10 49 = cE_10 49 := by decide +kernel
private theorem cSub_eq_10_50 : cN_10 50 = cE_10 50 := by decide +kernel
private theorem cSub_eq_10_51 : cN_10 51 = cE_10 51 := by decide +kernel
private theorem cSub_eq_10_52 : cN_10 52 = cE_10 52 := by decide +kernel
private theorem cSub_eq_10_53 : cN_10 53 = cE_10 53 := by decide +kernel
private theorem cSub_eq_10_54 : cN_10 54 = cE_10 54 := by decide +kernel
private theorem cSub_eq_10_55 : cN_10 55 = cE_10 55 := by decide +kernel
private theorem cSub_eq_10_56 : cN_10 56 = cE_10 56 := by decide +kernel
private theorem cSub_eq_10_57 : cN_10 57 = cE_10 57 := by decide +kernel
private theorem cSub_eq_10_58 : cN_10 58 = cE_10 58 := by decide +kernel
private theorem cSub_eq_10_59 : cN_10 59 = cE_10 59 := by decide +kernel
private theorem cSub_eq_10_60 : cN_10 60 = cE_10 60 := by decide +kernel
private theorem cSub_eq_10_61 : cN_10 61 = cE_10 61 := by decide +kernel
private theorem cSub_eq_10_62 : cN_10 62 = cE_10 62 := by decide +kernel
private theorem cSub_eq_10_63 : cN_10 63 = cE_10 63 := by decide +kernel

private theorem cBank_10_eq :
    cBank_10 = buildContractBank 12 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_12_16 :=
  (PairBank.eq_build_of_navOK cLeaf_10 7 6 64 cBank_10 rfl (by decide +kernel)
    ⟨cSub_eq_10_0, cSub_eq_10_1, cSub_eq_10_2, cSub_eq_10_3, cSub_eq_10_4, cSub_eq_10_5, cSub_eq_10_6, cSub_eq_10_7,
     cSub_eq_10_8, cSub_eq_10_9, cSub_eq_10_10, cSub_eq_10_11, cSub_eq_10_12, cSub_eq_10_13, cSub_eq_10_14, cSub_eq_10_15,
     cSub_eq_10_16, cSub_eq_10_17, cSub_eq_10_18, cSub_eq_10_19, cSub_eq_10_20, cSub_eq_10_21, cSub_eq_10_22, cSub_eq_10_23,
     cSub_eq_10_24, cSub_eq_10_25, cSub_eq_10_26, cSub_eq_10_27, cSub_eq_10_28, cSub_eq_10_29, cSub_eq_10_30, cSub_eq_10_31,
     cSub_eq_10_32, cSub_eq_10_33, cSub_eq_10_34, cSub_eq_10_35, cSub_eq_10_36, cSub_eq_10_37, cSub_eq_10_38, cSub_eq_10_39,
     cSub_eq_10_40, cSub_eq_10_41, cSub_eq_10_42, cSub_eq_10_43, cSub_eq_10_44, cSub_eq_10_45, cSub_eq_10_46, cSub_eq_10_47,
     cSub_eq_10_48, cSub_eq_10_49, cSub_eq_10_50, cSub_eq_10_51, cSub_eq_10_52, cSub_eq_10_53, cSub_eq_10_54, cSub_eq_10_55,
     cSub_eq_10_56, cSub_eq_10_57, cSub_eq_10_58, cSub_eq_10_59, cSub_eq_10_60, cSub_eq_10_61, cSub_eq_10_62, cSub_eq_10_63,
     trivial⟩).trans
    (buildContractBankFast_eq 12 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_12_16)

private theorem cMeta_ok_10 :
    checkRange 0 6006 (checkContractMeta 12 16 9 10 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank10_noSentinel10 : bank10_12_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_10 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 12 16 9 15 rad12_16 quota12_16 stateBankCell 10 cBank_10

private abbrev sN_10 (i : ℕ) : PairBank := bank10_12_16.nav 5 i
private abbrev sE_10 (i : ℕ) : PairBank := PairBank.build sLeaf_10 6 i 32

private theorem sSub_10_0 : sN_10 0 = sE_10 0 := by decide +kernel
private theorem sSub_10_1 : sN_10 1 = sE_10 1 := by decide +kernel
private theorem sSub_10_2 : sN_10 2 = sE_10 2 := by decide +kernel
private theorem sSub_10_3 : sN_10 3 = sE_10 3 := by decide +kernel
private theorem sSub_10_4 : sN_10 4 = sE_10 4 := by decide +kernel
private theorem sSub_10_5 : sN_10 5 = sE_10 5 := by decide +kernel
private theorem sSub_10_6 : sN_10 6 = sE_10 6 := by decide +kernel
private theorem sSub_10_7 : sN_10 7 = sE_10 7 := by decide +kernel
private theorem sSub_10_8 : sN_10 8 = sE_10 8 := by decide +kernel
private theorem sSub_10_9 : sN_10 9 = sE_10 9 := by decide +kernel
private theorem sSub_10_10 : sN_10 10 = sE_10 10 := by decide +kernel
private theorem sSub_10_11 : sN_10 11 = sE_10 11 := by decide +kernel
private theorem sSub_10_12 : sN_10 12 = sE_10 12 := by decide +kernel
private theorem sSub_10_13 : sN_10 13 = sE_10 13 := by decide +kernel
private theorem sSub_10_14 : sN_10 14 = sE_10 14 := by decide +kernel
private theorem sSub_10_15 : sN_10 15 = sE_10 15 := by decide +kernel
private theorem sSub_10_16 : sN_10 16 = sE_10 16 := by decide +kernel
private theorem sSub_10_17 : sN_10 17 = sE_10 17 := by decide +kernel
private theorem sSub_10_18 : sN_10 18 = sE_10 18 := by decide +kernel
private theorem sSub_10_19 : sN_10 19 = sE_10 19 := by decide +kernel
private theorem sSub_10_20 : sN_10 20 = sE_10 20 := by decide +kernel
private theorem sSub_10_21 : sN_10 21 = sE_10 21 := by decide +kernel
private theorem sSub_10_22 : sN_10 22 = sE_10 22 := by decide +kernel
private theorem sSub_10_23 : sN_10 23 = sE_10 23 := by decide +kernel
private theorem sSub_10_24 : sN_10 24 = sE_10 24 := by decide +kernel
private theorem sSub_10_25 : sN_10 25 = sE_10 25 := by decide +kernel
private theorem sSub_10_26 : sN_10 26 = sE_10 26 := by decide +kernel
private theorem sSub_10_27 : sN_10 27 = sE_10 27 := by decide +kernel
private theorem sSub_10_28 : sN_10 28 = sE_10 28 := by decide +kernel
private theorem sSub_10_29 : sN_10 29 = sE_10 29 := by decide +kernel
private theorem sSub_10_30 : sN_10 30 = sE_10 30 := by decide +kernel
private theorem sSub_10_31 : sN_10 31 = sE_10 31 := by decide +kernel

private theorem bank10_eq_checked :
    bank10_12_16 = PairBank.build sLeaf_10 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_10 6 5 32 bank10_12_16 rfl (by decide +kernel)
    ⟨sSub_10_0, sSub_10_1, sSub_10_2, sSub_10_3, sSub_10_4, sSub_10_5, sSub_10_6, sSub_10_7,
     sSub_10_8, sSub_10_9, sSub_10_10, sSub_10_11, sSub_10_12, sSub_10_13, sSub_10_14, sSub_10_15,
     sSub_10_16, sSub_10_17, sSub_10_18, sSub_10_19, sSub_10_20, sSub_10_21, sSub_10_22, sSub_10_23,
     sSub_10_24, sSub_10_25, sSub_10_26, sSub_10_27, sSub_10_28, sSub_10_29, sSub_10_30, sSub_10_31,
     trivial⟩

theorem wf_ok_10 :
    checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 10 bank10_12_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 10 < 11) rfl checkRankInv9_ok
    GBankQ12Guard.wf_ok_11 cBank_10_eq cMeta_ok_10 bank10_noSentinel10 bank10_eq_checked).1

theorem step_block_10 :
    checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16
      stateBankCell sharedEBank panelOnes panelMask 10 bank10_12_16 bank11_12_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 10 < 11) rfl checkRankInv9_ok
    GBankQ12Guard.wf_ok_11 cBank_10_eq cMeta_ok_10 bank10_noSentinel10 bank10_eq_checked).2

#print axioms wf_ok_10
#print axioms step_block_10
end Uniform2754.ChainDetailed.Product.Cell12_16
