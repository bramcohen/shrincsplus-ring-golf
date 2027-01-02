import Uniform2752FinalPProductCell14_16Defs
import Uniform2752FinalPProductCell14_16StepC
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_4 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 16 9 15 4 stateBankCell sharedEBank panelOnes panelMask bank5_14_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_4 : PairBank := eval% PairBank.build cLeaf_4 13 0 1

private abbrev cE_4 (i : ℕ) : PairBank := PairBank.build cLeaf_4 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_4 6 cE_4 i 8 = true
private theorem cR_4_0 : N0 0 := by decide +kernel
private theorem cR_4_8 : N0 8 := by decide +kernel
private theorem cR_4_16 : N0 16 := by decide +kernel
private theorem cR_4_24 : N0 24 := by decide +kernel
private theorem cR_4_32 : N0 32 := by decide +kernel
private theorem cR_4_40 : N0 40 := by decide +kernel
private theorem cR_4_48 : N0 48 := by decide +kernel
private theorem cR_4_56 : N0 56 := by decide +kernel

theorem cBank_4_eq :
    cBank_4 = buildContractBank 14 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_14_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_4 7 6 64 cBank_4 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_4_0 cR_4_8 cR_4_16 cR_4_24 cR_4_32 cR_4_40 cR_4_48 cR_4_56)).trans
    (buildContractBankFast_eq 14 16 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_14_16)

theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta 14 16 9 4 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank4_noSentinel10 : bank4_14_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_4 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 16 9 15 rad14_16 quota14_16 stateBankCell 4 cBank_4

private abbrev sE_4 (i : ℕ) : PairBank := PairBank.build sLeaf_4 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank4_14_16 5 sE_4 i 8 = true
private theorem sR_4_0 : N1 0 := by decide +kernel
private theorem sR_4_8 : N1 8 := by decide +kernel
private theorem sR_4_16 : N1 16 := by decide +kernel
private theorem sR_4_24 : N1 24 := by decide +kernel

private theorem bank4_eq_checked :
    bank4_14_16 = PairBank.build sLeaf_4 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_4 6 5 32 bank4_14_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_4_0 sR_4_8 sR_4_16 sR_4_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked)
theorem wf_ok_4 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 4 bank4_14_16) = true :=
  pW0.1

theorem step_block_4 :
    checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
      stateBankCell sharedEBank panelOnes panelMask 4 bank4_14_16 bank5_14_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell14_16
