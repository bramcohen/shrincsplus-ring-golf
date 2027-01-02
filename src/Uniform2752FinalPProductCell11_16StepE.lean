import Uniform2752FinalPProductCell11_16Defs
import Uniform2752FinalPProductCell11_16StepF
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell11_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_9 : ℕ → ℕ × ℕ :=
  contractLeafFast 11 16 9 15 9 stateBankCell sharedEBank panelOnes panelMask bank10_11_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_9 : PairBank := eval% PairBank.build cLeaf_9 13 0 1

private abbrev cE_9 (i : ℕ) : PairBank := PairBank.build cLeaf_9 7 i 64

private theorem cR_9_0 : PairBank.navEqRange cBank_9 6 cE_9 0 8 = true := by decide +kernel
private theorem cR_9_8 : PairBank.navEqRange cBank_9 6 cE_9 8 8 = true := by decide +kernel
private theorem cR_9_16 : PairBank.navEqRange cBank_9 6 cE_9 16 8 = true := by decide +kernel
private theorem cR_9_24 : PairBank.navEqRange cBank_9 6 cE_9 24 8 = true := by decide +kernel
private theorem cR_9_32 : PairBank.navEqRange cBank_9 6 cE_9 32 8 = true := by decide +kernel
private theorem cR_9_40 : PairBank.navEqRange cBank_9 6 cE_9 40 8 = true := by decide +kernel
private theorem cR_9_48 : PairBank.navEqRange cBank_9 6 cE_9 48 8 = true := by decide +kernel
private theorem cR_9_56 : PairBank.navEqRange cBank_9 6 cE_9 56 8 = true := by decide +kernel

private theorem cBank_9_eq :
    cBank_9 = buildContractBank 11 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_11_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_9 7 6 64 cBank_9 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_9_0 cR_9_8 cR_9_16 cR_9_24 cR_9_32 cR_9_40 cR_9_48 cR_9_56)).trans
    (buildContractBankFast_eq 11 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_11_16)

private theorem cMeta_ok_9 :
    checkRange 0 6006 (checkContractMeta 11 16 9 9 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank9_noSentinel10 : bank9_11_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_9 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 11 16 9 15 rad11_16 quota11_16 stateBankCell 9 cBank_9

private abbrev sE_9 (i : ℕ) : PairBank := PairBank.build sLeaf_9 6 i 32

private theorem sR_9_0 : PairBank.navEqRange bank9_11_16 5 sE_9 0 8 = true := by decide +kernel
private theorem sR_9_8 : PairBank.navEqRange bank9_11_16 5 sE_9 8 8 = true := by decide +kernel
private theorem sR_9_16 : PairBank.navEqRange bank9_11_16 5 sE_9 16 8 = true := by decide +kernel
private theorem sR_9_24 : PairBank.navEqRange bank9_11_16 5 sE_9 24 8 = true := by decide +kernel

private theorem bank9_eq_checked :
    bank9_11_16 = PairBank.build sLeaf_9 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_9 6 5 32 bank9_11_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_9_0 sR_9_8 sR_9_16 sR_9_24)

theorem wf_ok_9 :
    checkRange 0 2002 (checkWellFormedAt 11 stateBankCell 9 bank9_11_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 9 < 11) rfl checkRankInv9_ok
    wf_ok_10 cBank_9_eq cMeta_ok_9 bank9_noSentinel10 bank9_eq_checked).1

theorem step_block_9 :
    checkRange 0 2002 (checkStepAt 11 16 9 rad11_16 quota11_16
      stateBankCell sharedEBank panelOnes panelMask 9 bank9_11_16 bank10_11_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 9 < 11) rfl checkRankInv9_ok
    wf_ok_10 cBank_9_eq cMeta_ok_9 bank9_noSentinel10 bank9_eq_checked).2

#print axioms wf_ok_9
#print axioms step_block_9
end Uniform2754.ChainDetailed.Product.Cell11_16
