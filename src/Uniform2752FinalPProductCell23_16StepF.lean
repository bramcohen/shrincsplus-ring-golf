import Uniform2752FinalPProductCell23_16Defs
import Uniform2752FinalPProductGBankQ23Guard
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell23_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_10 : ℕ → ℕ × ℕ :=
  contractLeafFast 23 16 9 15 10 stateBankCell sharedEBank panelOnes panelMask bank11_23_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_10 : PairBank := eval% PairBank.build cLeaf_10 13 0 1

private abbrev cE_10 (i : ℕ) : PairBank := PairBank.build cLeaf_10 7 i 64

private theorem cR_10_0 : PairBank.navEqRange cBank_10 6 cE_10 0 8 = true := by decide +kernel
private theorem cR_10_8 : PairBank.navEqRange cBank_10 6 cE_10 8 8 = true := by decide +kernel
private theorem cR_10_16 : PairBank.navEqRange cBank_10 6 cE_10 16 8 = true := by decide +kernel
private theorem cR_10_24 : PairBank.navEqRange cBank_10 6 cE_10 24 8 = true := by decide +kernel
private theorem cR_10_32 : PairBank.navEqRange cBank_10 6 cE_10 32 8 = true := by decide +kernel
private theorem cR_10_40 : PairBank.navEqRange cBank_10 6 cE_10 40 8 = true := by decide +kernel
private theorem cR_10_48 : PairBank.navEqRange cBank_10 6 cE_10 48 8 = true := by decide +kernel
private theorem cR_10_56 : PairBank.navEqRange cBank_10 6 cE_10 56 8 = true := by decide +kernel

private theorem cBank_10_eq :
    cBank_10 = buildContractBank 23 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_23_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_10 7 6 64 cBank_10 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_10_0 cR_10_8 cR_10_16 cR_10_24 cR_10_32 cR_10_40 cR_10_48 cR_10_56)).trans
    (buildContractBankFast_eq 23 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_23_16)

private theorem cMeta_ok_10 :
    checkRange 0 6006 (checkContractMeta 23 16 9 10 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank10_noSentinel10 : bank10_23_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_10 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 23 16 9 15 rad23_16 quota23_16 stateBankCell 10 cBank_10

private abbrev sE_10 (i : ℕ) : PairBank := PairBank.build sLeaf_10 6 i 32

private theorem sR_10_0 : PairBank.navEqRange bank10_23_16 5 sE_10 0 8 = true := by decide +kernel
private theorem sR_10_8 : PairBank.navEqRange bank10_23_16 5 sE_10 8 8 = true := by decide +kernel
private theorem sR_10_16 : PairBank.navEqRange bank10_23_16 5 sE_10 16 8 = true := by decide +kernel
private theorem sR_10_24 : PairBank.navEqRange bank10_23_16 5 sE_10 24 8 = true := by decide +kernel

private theorem bank10_eq_checked :
    bank10_23_16 = PairBank.build sLeaf_10 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_10 6 5 32 bank10_23_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_10_0 sR_10_8 sR_10_16 sR_10_24)

theorem wf_ok_10 :
    checkRange 0 2002 (checkWellFormedAt 23 stateBankCell 10 bank10_23_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 10 < 11) rfl checkRankInv9_ok
    GBankQ23Guard.wf_ok_11 cBank_10_eq cMeta_ok_10 bank10_noSentinel10 bank10_eq_checked).1

theorem step_block_10 :
    checkRange 0 2002 (checkStepAt 23 16 9 rad23_16 quota23_16
      stateBankCell sharedEBank panelOnes panelMask 10 bank10_23_16 bank11_23_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 10 < 11) rfl checkRankInv9_ok
    GBankQ23Guard.wf_ok_11 cBank_10_eq cMeta_ok_10 bank10_noSentinel10 bank10_eq_checked).2

#print axioms wf_ok_10
#print axioms step_block_10
end Uniform2754.ChainDetailed.Product.Cell23_16
