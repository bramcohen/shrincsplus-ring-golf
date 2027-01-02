import Uniform2752FinalPProductCell19_16Defs
import Uniform2752FinalPProductCell19_16StepC
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell19_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_4 : ℕ → ℕ × ℕ :=
  contractLeafFast 19 16 9 15 4 stateBankCell sharedEBank panelOnes panelMask bank5_19_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 13 0 1

private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 7 i 64

private theorem cR_4_0 : PairBank.navEqRange cBank_4 6 cE_4 0 8 = true := by decide +kernel
private theorem cR_4_8 : PairBank.navEqRange cBank_4 6 cE_4 8 8 = true := by decide +kernel
private theorem cR_4_16 : PairBank.navEqRange cBank_4 6 cE_4 16 8 = true := by decide +kernel
private theorem cR_4_24 : PairBank.navEqRange cBank_4 6 cE_4 24 8 = true := by decide +kernel
private theorem cR_4_32 : PairBank.navEqRange cBank_4 6 cE_4 32 8 = true := by decide +kernel
private theorem cR_4_40 : PairBank.navEqRange cBank_4 6 cE_4 40 8 = true := by decide +kernel
private theorem cR_4_48 : PairBank.navEqRange cBank_4 6 cE_4 48 8 = true := by decide +kernel
private theorem cR_4_56 : PairBank.navEqRange cBank_4 6 cE_4 56 8 = true := by decide +kernel

theorem cBank_4_eq :
    cBank_4 = buildContractBank 19 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_19_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_4 7 6 64 cBank_4 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_4_0 cR_4_8 cR_4_16 cR_4_24 cR_4_32 cR_4_40 cR_4_48 cR_4_56)).trans
    (buildContractBankFast_eq 19 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_19_16)

theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta 19 16 9 4 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank4_noSentinel10 : bank4_19_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_4 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 19 16 9 15 rad19_16 quota19_16 stateBankCell 4 cBank_4

private abbrev sE_4 (i : ℕ) : PairBank := PairBank.build sLeaf_4 6 i 32

private theorem sR_4_0 : PairBank.navEqRange bank4_19_16 5 sE_4 0 8 = true := by decide +kernel
private theorem sR_4_8 : PairBank.navEqRange bank4_19_16 5 sE_4 8 8 = true := by decide +kernel
private theorem sR_4_16 : PairBank.navEqRange bank4_19_16 5 sE_4 16 8 = true := by decide +kernel
private theorem sR_4_24 : PairBank.navEqRange bank4_19_16 5 sE_4 24 8 = true := by decide +kernel

private theorem bank4_eq_checked :
    bank4_19_16 = PairBank.build sLeaf_4 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_4 6 5 32 bank4_19_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_4_0 sR_4_8 sR_4_16 sR_4_24)

theorem wf_ok_4 :
    checkRange 0 2002 (checkWellFormedAt 19 stateBankCell 4 bank4_19_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).1

theorem step_block_4 :
    checkRange 0 2002 (checkStepAt 19 16 9 rad19_16 quota19_16
      stateBankCell sharedEBank panelOnes panelMask 4 bank4_19_16 bank5_19_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).2

#print axioms cBank_4_eq
#print axioms cMeta_ok_4
#print axioms wf_ok_4
#print axioms step_block_4
end Uniform2754.ChainDetailed.Product.Cell19_16
