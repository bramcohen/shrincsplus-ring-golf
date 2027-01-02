import Uniform2752FinalPProductCell14_16Defs
import Uniform2752FinalPProductCell14_16StepE1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_7 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 16 9 15 7 stateBankCell sharedEBank panelOnes panelMask bank8_14_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 13 0 1

private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 7 i 64

private theorem cR_7_0 : PairBank.navEqRange cBank_7 6 cE_7 0 8 = true := by decide +kernel
private theorem cR_7_8 : PairBank.navEqRange cBank_7 6 cE_7 8 8 = true := by decide +kernel
private theorem cR_7_16 : PairBank.navEqRange cBank_7 6 cE_7 16 8 = true := by decide +kernel
private theorem cR_7_24 : PairBank.navEqRange cBank_7 6 cE_7 24 8 = true := by decide +kernel
private theorem cR_7_32 : PairBank.navEqRange cBank_7 6 cE_7 32 8 = true := by decide +kernel
private theorem cR_7_40 : PairBank.navEqRange cBank_7 6 cE_7 40 8 = true := by decide +kernel
private theorem cR_7_48 : PairBank.navEqRange cBank_7 6 cE_7 48 8 = true := by decide +kernel
private theorem cR_7_56 : PairBank.navEqRange cBank_7 6 cE_7 56 8 = true := by decide +kernel

private theorem cBank_7_eq :
    cBank_7 = buildContractBank 14 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_14_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_7 7 6 64 cBank_7 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_7_0 cR_7_8 cR_7_16 cR_7_24 cR_7_32 cR_7_40 cR_7_48 cR_7_56)).trans
    (buildContractBankFast_eq 14 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_14_16)

private theorem cMeta_ok_7 :
    checkRange 0 6006 (checkContractMeta 14 16 9 7 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank7_noSentinel10 : bank7_14_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_7 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 16 9 15 rad14_16 quota14_16 stateBankCell 7 cBank_7

private abbrev sE_7 (i : ℕ) : PairBank := PairBank.build sLeaf_7 6 i 32

private theorem sR_7_0 : PairBank.navEqRange bank7_14_16 5 sE_7 0 8 = true := by decide +kernel
private theorem sR_7_8 : PairBank.navEqRange bank7_14_16 5 sE_7 8 8 = true := by decide +kernel
private theorem sR_7_16 : PairBank.navEqRange bank7_14_16 5 sE_7 16 8 = true := by decide +kernel
private theorem sR_7_24 : PairBank.navEqRange bank7_14_16 5 sE_7 24 8 = true := by decide +kernel

private theorem bank7_eq_checked :
    bank7_14_16 = PairBank.build sLeaf_7 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_7 6 5 32 bank7_14_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_7_0 sR_7_8 sR_7_16 sR_7_24)

theorem wf_ok_7 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 7 bank7_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 7 < 11) rfl checkRankInv9_ok
    wf_ok_8 cBank_7_eq cMeta_ok_7 bank7_noSentinel10 bank7_eq_checked).1

theorem step_block_7 :
    checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
      stateBankCell sharedEBank panelOnes panelMask 7 bank7_14_16 bank8_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 7 < 11) rfl checkRankInv9_ok
    wf_ok_8 cBank_7_eq cMeta_ok_7 bank7_noSentinel10 bank7_eq_checked).2

#print axioms wf_ok_7
#print axioms step_block_7
end Uniform2754.ChainDetailed.Product.Cell14_16
