import Uniform2752FinalPProductCell16_16Defs
import Uniform2752FinalPProductCell16_16StepD
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell16_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_6 : ℕ → ℕ × ℕ :=
  contractLeafFast 16 16 9 15 6 stateBankCell sharedEBank panelOnes panelMask bank7_16_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_6 : PairBank := eval% PairBank.build cLeaf_6 13 0 1

private abbrev cE_6 (i : ℕ) : PairBank := PairBank.build cLeaf_6 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_6 6 cE_6 i 8 = true
private theorem cR_6_0 : N0 0 := by decide +kernel
private theorem cR_6_8 : N0 8 := by decide +kernel
private theorem cR_6_16 : N0 16 := by decide +kernel
private theorem cR_6_24 : N0 24 := by decide +kernel
private theorem cR_6_32 : N0 32 := by decide +kernel
private theorem cR_6_40 : N0 40 := by decide +kernel
private theorem cR_6_48 : N0 48 := by decide +kernel
private theorem cR_6_56 : N0 56 := by decide +kernel

private theorem cBank_6_eq :
    cBank_6 = buildContractBank 16 16 9 15 6 stateBankCell sharedEBank
      panelOnes panelMask bank7_16_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_6 7 6 64 cBank_6 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_6_0 cR_6_8 cR_6_16 cR_6_24 cR_6_32 cR_6_40 cR_6_48 cR_6_56)).trans
    (buildContractBankFast_eq 16 16 9 15 6 stateBankCell sharedEBank
      panelOnes panelMask bank7_16_16)

private theorem cMeta_ok_6 :
    checkRange 0 6006 (checkContractMeta 16 16 9 6 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank6_noSentinel10 : bank6_16_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_6 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 16 16 9 15 rad16_16 quota16_16 stateBankCell 6 cBank_6

private abbrev sE_6 (i : ℕ) : PairBank := PairBank.build sLeaf_6 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank6_16_16 5 sE_6 i 8 = true
private theorem sR_6_0 : N1 0 := by decide +kernel
private theorem sR_6_8 : N1 8 := by decide +kernel
private theorem sR_6_16 : N1 16 := by decide +kernel
private theorem sR_6_24 : N1 24 := by decide +kernel

private theorem bank6_eq_checked :
    bank6_16_16 = PairBank.build sLeaf_6 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_6 6 5 32 bank6_16_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_6_0 sR_6_8 sR_6_16 sR_6_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 6 < 11) rfl checkRankInv9_ok
    wf_ok_7 cBank_6_eq cMeta_ok_6 bank6_noSentinel10 bank6_eq_checked)
theorem wf_ok_6 :
    checkRange 0 2002 (checkWellFormedAt 16 stateBankCell 6 bank6_16_16) = true :=
  pW0.1

theorem step_block_6 :
    checkRange 0 2002 (checkStepAt 16 16 9 rad16_16 quota16_16
      stateBankCell sharedEBank panelOnes panelMask 6 bank6_16_16 bank7_16_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell16_16
