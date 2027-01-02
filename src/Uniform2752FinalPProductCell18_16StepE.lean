import Uniform2752FinalPProductCell18_16Defs
import Uniform2752FinalPProductCell18_16StepF
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell18_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_9 : ℕ → ℕ × ℕ :=
  contractLeafFast 18 16 9 15 9 stateBankCell sharedEBank panelOnes panelMask bank10_18_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_9 : PairBank := eval% PairBank.build cLeaf_9 13 0 1

private abbrev cE_9 (i : ℕ) : PairBank := PairBank.build cLeaf_9 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_9 6 cE_9 i 8 = true
private theorem cR_9_0 : N0 0 := by decide +kernel
private theorem cR_9_8 : N0 8 := by decide +kernel
private theorem cR_9_16 : N0 16 := by decide +kernel
private theorem cR_9_24 : N0 24 := by decide +kernel
private theorem cR_9_32 : N0 32 := by decide +kernel
private theorem cR_9_40 : N0 40 := by decide +kernel
private theorem cR_9_48 : N0 48 := by decide +kernel
private theorem cR_9_56 : N0 56 := by decide +kernel

private theorem cBank_9_eq :
    cBank_9 = buildContractBank 18 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_18_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_9 7 6 64 cBank_9 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_9_0 cR_9_8 cR_9_16 cR_9_24 cR_9_32 cR_9_40 cR_9_48 cR_9_56)).trans
    (buildContractBankFast_eq 18 16 9 15 9 stateBankCell sharedEBank
      panelOnes panelMask bank10_18_16)

private theorem cMeta_ok_9 :
    checkRange 0 6006 (checkContractMeta 18 16 9 9 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank9_noSentinel10 : bank9_18_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_9 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 18 16 9 15 rad18_16 quota18_16 stateBankCell 9 cBank_9

private abbrev sE_9 (i : ℕ) : PairBank := PairBank.build sLeaf_9 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank9_18_16 5 sE_9 i 8 = true
private theorem sR_9_0 : N1 0 := by decide +kernel
private theorem sR_9_8 : N1 8 := by decide +kernel
private theorem sR_9_16 : N1 16 := by decide +kernel
private theorem sR_9_24 : N1 24 := by decide +kernel

private theorem bank9_eq_checked :
    bank9_18_16 = PairBank.build sLeaf_9 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_9 6 5 32 bank9_18_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_9_0 sR_9_8 sR_9_16 sR_9_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 9 < 11) rfl checkRankInv9_ok
    wf_ok_10 cBank_9_eq cMeta_ok_9 bank9_noSentinel10 bank9_eq_checked)
theorem wf_ok_9 :
    checkRange 0 2002 (checkWellFormedAt 18 stateBankCell 9 bank9_18_16) = true :=
  pW0.1

theorem step_block_9 :
    checkRange 0 2002 (checkStepAt 18 16 9 rad18_16 quota18_16
      stateBankCell sharedEBank panelOnes panelMask 9 bank9_18_16 bank10_18_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell18_16
