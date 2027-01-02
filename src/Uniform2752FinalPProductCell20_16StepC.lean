import Uniform2752FinalPProductCell20_16Defs
import Uniform2752FinalPProductCell20_16StepD1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell20_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_5 : ℕ → ℕ × ℕ :=
  contractLeafFast 20 16 9 15 5 stateBankCell sharedEBank panelOnes panelMask bank6_20_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 13 0 1

private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 7 i 64

private theorem cR_5_0 : PairBank.navEqRange cBank_5 6 cE_5 0 8 = true := by decide +kernel
private theorem cR_5_8 : PairBank.navEqRange cBank_5 6 cE_5 8 8 = true := by decide +kernel
private theorem cR_5_16 : PairBank.navEqRange cBank_5 6 cE_5 16 8 = true := by decide +kernel
private theorem cR_5_24 : PairBank.navEqRange cBank_5 6 cE_5 24 8 = true := by decide +kernel
private theorem cR_5_32 : PairBank.navEqRange cBank_5 6 cE_5 32 8 = true := by decide +kernel
private theorem cR_5_40 : PairBank.navEqRange cBank_5 6 cE_5 40 8 = true := by decide +kernel
private theorem cR_5_48 : PairBank.navEqRange cBank_5 6 cE_5 48 8 = true := by decide +kernel
private theorem cR_5_56 : PairBank.navEqRange cBank_5 6 cE_5 56 8 = true := by decide +kernel

private theorem cBank_5_eq :
    cBank_5 = buildContractBank 20 16 9 15 5 stateBankCell sharedEBank
      panelOnes panelMask bank6_20_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_5 7 6 64 cBank_5 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_5_0 cR_5_8 cR_5_16 cR_5_24 cR_5_32 cR_5_40 cR_5_48 cR_5_56)).trans
    (buildContractBankFast_eq 20 16 9 15 5 stateBankCell sharedEBank
      panelOnes panelMask bank6_20_16)

private theorem cMeta_ok_5 :
    checkRange 0 6006 (checkContractMeta 20 16 9 5 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank5_noSentinel10 : bank5_20_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_5 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 20 16 9 15 rad20_16 quota20_16 stateBankCell 5 cBank_5

private abbrev sE_5 (i : ℕ) : PairBank := PairBank.build sLeaf_5 6 i 32

private theorem sR_5_0 : PairBank.navEqRange bank5_20_16 5 sE_5 0 8 = true := by decide +kernel
private theorem sR_5_8 : PairBank.navEqRange bank5_20_16 5 sE_5 8 8 = true := by decide +kernel
private theorem sR_5_16 : PairBank.navEqRange bank5_20_16 5 sE_5 16 8 = true := by decide +kernel
private theorem sR_5_24 : PairBank.navEqRange bank5_20_16 5 sE_5 24 8 = true := by decide +kernel

private theorem bank5_eq_checked :
    bank5_20_16 = PairBank.build sLeaf_5 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_5 6 5 32 bank5_20_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_5_0 sR_5_8 sR_5_16 sR_5_24)

theorem wf_ok_5 :
    checkRange 0 2002 (checkWellFormedAt 20 stateBankCell 5 bank5_20_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 5 < 11) rfl checkRankInv9_ok
    wf_ok_6 cBank_5_eq cMeta_ok_5 bank5_noSentinel10 bank5_eq_checked).1

theorem step_block_5 :
    checkRange 0 2002 (checkStepAt 20 16 9 rad20_16 quota20_16
      stateBankCell sharedEBank panelOnes panelMask 5 bank5_20_16 bank6_20_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 5 < 11) rfl checkRankInv9_ok
    wf_ok_6 cBank_5_eq cMeta_ok_5 bank5_noSentinel10 bank5_eq_checked).2

#print axioms wf_ok_5
#print axioms step_block_5
end Uniform2754.ChainDetailed.Product.Cell20_16
