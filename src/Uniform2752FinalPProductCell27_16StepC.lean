import Uniform2752FinalPProductCell27_16Defs
import Uniform2752FinalPProductCell27_16StepD1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell27_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_5 : ℕ → ℕ × ℕ :=
  contractLeafFast 27 16 9 15 5 stateBankCell sharedEBank panelOnes panelMask bank6_27_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 13 0 1

private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_5 6 cE_5 i 8 = true
private theorem cR_5_0 : N0 0 := by decide +kernel
private theorem cR_5_8 : N0 8 := by decide +kernel
private theorem cR_5_16 : N0 16 := by decide +kernel
private theorem cR_5_24 : N0 24 := by decide +kernel
private theorem cR_5_32 : N0 32 := by decide +kernel
private theorem cR_5_40 : N0 40 := by decide +kernel
private theorem cR_5_48 : N0 48 := by decide +kernel
private theorem cR_5_56 : N0 56 := by decide +kernel

private theorem cBank_5_eq :
    cBank_5 = buildContractBank 27 16 9 15 5 stateBankCell sharedEBank
      panelOnes panelMask bank6_27_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_5 7 6 64 cBank_5 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_5_0 cR_5_8 cR_5_16 cR_5_24 cR_5_32 cR_5_40 cR_5_48 cR_5_56)).trans
    (buildContractBankFast_eq 27 16 9 15 5 stateBankCell sharedEBank
      panelOnes panelMask bank6_27_16)

private theorem cMeta_ok_5 :
    checkRange 0 6006 (checkContractMeta 27 16 9 5 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank5_noSentinel10 : bank5_27_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_5 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 27 16 9 15 rad27_16 quota27_16 stateBankCell 5 cBank_5

private abbrev sE_5 (i : ℕ) : PairBank := PairBank.build sLeaf_5 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank5_27_16 5 sE_5 i 8 = true
private theorem sR_5_0 : N1 0 := by decide +kernel
private theorem sR_5_8 : N1 8 := by decide +kernel
private theorem sR_5_16 : N1 16 := by decide +kernel
private theorem sR_5_24 : N1 24 := by decide +kernel

private theorem bank5_eq_checked :
    bank5_27_16 = PairBank.build sLeaf_5 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_5 6 5 32 bank5_27_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_5_0 sR_5_8 sR_5_16 sR_5_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 5 < 11) rfl checkRankInv9_ok
    wf_ok_6 cBank_5_eq cMeta_ok_5 bank5_noSentinel10 bank5_eq_checked)
theorem wf_ok_5 :
    checkRange 0 2002 (checkWellFormedAt 27 stateBankCell 5 bank5_27_16) = true :=
  pW0.1

theorem step_block_5 :
    checkRange 0 2002 (checkStepAt 27 16 9 rad27_16 quota27_16
      stateBankCell sharedEBank panelOnes panelMask 5 bank5_27_16 bank6_27_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell27_16
