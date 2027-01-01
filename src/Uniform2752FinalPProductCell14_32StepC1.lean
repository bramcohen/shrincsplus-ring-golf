import Uniform2752FinalPProductCell14_32Defs
import Uniform2752FinalPProductCell14_16StepC1
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_32

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private theorem cBank_4_eq :
    Cell14_16.cBank_4 = buildContractBank 14 32 9 15 4 stateBankCell sharedEBank
      panelOnes panelMask bank5_14_32 :=
  Cell14_16.cBank_4_eq.trans
    (buildContractBank_congr_j4 14 9 15 15 stateBankCell sharedEBank
      panelOnes panelMask Cell14_16.bank5_14_16)

private theorem cMeta_ok_4 :
    checkRange 0 6006 (checkContractMeta 14 32 9 4 stateBankCell sharedEBank) = true := by
  rw [← checkContractMeta_congr_j4 14 9 stateBankCell sharedEBank]
  exact Cell14_16.cMeta_ok_4

private theorem bank4_noSentinel10 : bank4_14_32.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_4 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 32 9 15 rad14_32 quota14_32 stateBankCell 4 Cell14_16.cBank_4

private abbrev sE_4 (i : ℕ) : PairBank := PairBank.build sLeaf_4 6 i 32

private theorem sR_4_0 : PairBank.navEqRange bank4_14_32 5 sE_4 0 8 = true := by decide +kernel
private theorem sR_4_8 : PairBank.navEqRange bank4_14_32 5 sE_4 8 8 = true := by decide +kernel
private theorem sR_4_16 : PairBank.navEqRange bank4_14_32 5 sE_4 16 8 = true := by decide +kernel
private theorem sR_4_24 : PairBank.navEqRange bank4_14_32 5 sE_4 24 8 = true := by decide +kernel

private theorem bank4_eq_checked :
    bank4_14_32 = PairBank.build sLeaf_4 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_4 6 5 32 bank4_14_32 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_4_0 sR_4_8 sR_4_16 sR_4_24)

theorem wf_ok_4 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 4 bank4_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    Cell14_16.wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).1

theorem step_block_4 :
    checkRange 0 2002 (checkStepAt 14 32 9 rad14_32 quota14_32
      stateBankCell sharedEBank panelOnes panelMask 4 bank4_14_32 bank5_14_32) = true :=
  (checkedStepBank_wf_and_step (by decide : 4 < 11) rfl checkRankInv9_ok
    Cell14_16.wf_ok_5 cBank_4_eq cMeta_ok_4 bank4_noSentinel10 bank4_eq_checked).2

#print axioms wf_ok_4
#print axioms step_block_4
end Uniform2754.ChainDetailed.Product.Cell14_32
