import Uniform2752FinalPProductCell23_16Defs
import Uniform2752FinalPProductCell23_16StepE1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell23_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_7 : ℕ → ℕ × ℕ :=
  contractLeafFast 23 16 9 15 7 stateBankCell sharedEBank panelOnes panelMask bank8_23_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_7 : PairBank := eval% PairBank.build cLeaf_7 13 0 1

private abbrev cE_7 (i : ℕ) : PairBank := PairBank.build cLeaf_7 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_7 6 cE_7 i 8 = true
private theorem cR_7_0 : N0 0 := by decide +kernel
private theorem cR_7_8 : N0 8 := by decide +kernel
private theorem cR_7_16 : N0 16 := by decide +kernel
private theorem cR_7_24 : N0 24 := by decide +kernel
private theorem cR_7_32 : N0 32 := by decide +kernel
private theorem cR_7_40 : N0 40 := by decide +kernel
private theorem cR_7_48 : N0 48 := by decide +kernel
private theorem cR_7_56 : N0 56 := by decide +kernel

private theorem cBank_7_eq :
    cBank_7 = buildContractBank 23 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_23_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_7 7 6 64 cBank_7 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_7_0 cR_7_8 cR_7_16 cR_7_24 cR_7_32 cR_7_40 cR_7_48 cR_7_56)).trans
    (buildContractBankFast_eq 23 16 9 15 7 stateBankCell sharedEBank
      panelOnes panelMask bank8_23_16)

private theorem cMeta_ok_7 :
    checkRange 0 6006 (checkContractMeta 23 16 9 7 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank7_noSentinel10 : bank7_23_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_7 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 23 16 9 15 rad23_16 quota23_16 stateBankCell 7 cBank_7

private abbrev sE_7 (i : ℕ) : PairBank := PairBank.build sLeaf_7 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank7_23_16 5 sE_7 i 8 = true
private theorem sR_7_0 : N1 0 := by decide +kernel
private theorem sR_7_8 : N1 8 := by decide +kernel
private theorem sR_7_16 : N1 16 := by decide +kernel
private theorem sR_7_24 : N1 24 := by decide +kernel

private theorem bank7_eq_checked :
    bank7_23_16 = PairBank.build sLeaf_7 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_7 6 5 32 bank7_23_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_7_0 sR_7_8 sR_7_16 sR_7_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 7 < 11) rfl checkRankInv9_ok
    wf_ok_8 cBank_7_eq cMeta_ok_7 bank7_noSentinel10 bank7_eq_checked)
theorem wf_ok_7 :
    checkRange 0 2002 (checkWellFormedAt 23 stateBankCell 7 bank7_23_16) = true :=
  pW0.1

theorem step_block_7 :
    checkRange 0 2002 (checkStepAt 23 16 9 rad23_16 quota23_16
      stateBankCell sharedEBank panelOnes panelMask 7 bank7_23_16 bank8_23_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell23_16
