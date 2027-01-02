import Uniform2752FinalPProductCell14_16Defs
import Uniform2752FinalPProductCell14_16StepB2
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell14_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_2 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 16 9 15 2 stateBankCell sharedEBank panelOnes panelMask bank3_14_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_2 : PairBank := eval% PairBank.build cLeaf_2 13 0 1

private abbrev cE_2 (i : ℕ) : PairBank := PairBank.build cLeaf_2 7 i 64

private theorem cR_2_0 : PairBank.navEqRange cBank_2 6 cE_2 0 8 = true := by decide +kernel
private theorem cR_2_8 : PairBank.navEqRange cBank_2 6 cE_2 8 8 = true := by decide +kernel
private theorem cR_2_16 : PairBank.navEqRange cBank_2 6 cE_2 16 8 = true := by decide +kernel
private theorem cR_2_24 : PairBank.navEqRange cBank_2 6 cE_2 24 8 = true := by decide +kernel
private theorem cR_2_32 : PairBank.navEqRange cBank_2 6 cE_2 32 8 = true := by decide +kernel
private theorem cR_2_40 : PairBank.navEqRange cBank_2 6 cE_2 40 8 = true := by decide +kernel
private theorem cR_2_48 : PairBank.navEqRange cBank_2 6 cE_2 48 8 = true := by decide +kernel
private theorem cR_2_56 : PairBank.navEqRange cBank_2 6 cE_2 56 8 = true := by decide +kernel

private theorem cBank_2_eq :
    cBank_2 = buildContractBank 14 16 9 15 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_14_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_2 7 6 64 cBank_2 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_2_0 cR_2_8 cR_2_16 cR_2_24 cR_2_32 cR_2_40 cR_2_48 cR_2_56)).trans
    (buildContractBankFast_eq 14 16 9 15 2 stateBankCell sharedEBank
      panelOnes panelMask bank3_14_16)

private theorem cMeta_ok_2 :
    checkRange 0 6006 (checkContractMeta 14 16 9 2 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank2_noSentinel10 : bank2_14_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_2 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 16 9 15 rad14_16 quota14_16 stateBankCell 2 cBank_2

private abbrev sE_2 (i : ℕ) : PairBank := PairBank.build sLeaf_2 6 i 32

private theorem sR_2_0 : PairBank.navEqRange bank2_14_16 5 sE_2 0 8 = true := by decide +kernel
private theorem sR_2_8 : PairBank.navEqRange bank2_14_16 5 sE_2 8 8 = true := by decide +kernel
private theorem sR_2_16 : PairBank.navEqRange bank2_14_16 5 sE_2 16 8 = true := by decide +kernel
private theorem sR_2_24 : PairBank.navEqRange bank2_14_16 5 sE_2 24 8 = true := by decide +kernel

private theorem bank2_eq_checked :
    bank2_14_16 = PairBank.build sLeaf_2 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_2 6 5 32 bank2_14_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_2_0 sR_2_8 sR_2_16 sR_2_24)

theorem wf_ok_2 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 2 bank2_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 2 < 11) rfl checkRankInv9_ok
    wf_ok_3 cBank_2_eq cMeta_ok_2 bank2_noSentinel10 bank2_eq_checked).1

theorem step_block_2 :
    checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
      stateBankCell sharedEBank panelOnes panelMask 2 bank2_14_16 bank3_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 2 < 11) rfl checkRankInv9_ok
    wf_ok_3 cBank_2_eq cMeta_ok_2 bank2_noSentinel10 bank2_eq_checked).2

private abbrev cLeaf_1 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 16 9 15 1 stateBankCell sharedEBank panelOnes panelMask bank2_14_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_1 : PairBank := eval% PairBank.build cLeaf_1 13 0 1

private abbrev cE_1 (i : ℕ) : PairBank := PairBank.build cLeaf_1 7 i 64

private theorem cR_1_0 : PairBank.navEqRange cBank_1 6 cE_1 0 8 = true := by decide +kernel
private theorem cR_1_8 : PairBank.navEqRange cBank_1 6 cE_1 8 8 = true := by decide +kernel
private theorem cR_1_16 : PairBank.navEqRange cBank_1 6 cE_1 16 8 = true := by decide +kernel
private theorem cR_1_24 : PairBank.navEqRange cBank_1 6 cE_1 24 8 = true := by decide +kernel
private theorem cR_1_32 : PairBank.navEqRange cBank_1 6 cE_1 32 8 = true := by decide +kernel
private theorem cR_1_40 : PairBank.navEqRange cBank_1 6 cE_1 40 8 = true := by decide +kernel
private theorem cR_1_48 : PairBank.navEqRange cBank_1 6 cE_1 48 8 = true := by decide +kernel
private theorem cR_1_56 : PairBank.navEqRange cBank_1 6 cE_1 56 8 = true := by decide +kernel

private theorem cBank_1_eq :
    cBank_1 = buildContractBank 14 16 9 15 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_14_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_1 7 6 64 cBank_1 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_1_0 cR_1_8 cR_1_16 cR_1_24 cR_1_32 cR_1_40 cR_1_48 cR_1_56)).trans
    (buildContractBankFast_eq 14 16 9 15 1 stateBankCell sharedEBank
      panelOnes panelMask bank2_14_16)

private theorem cMeta_ok_1 :
    checkRange 0 6006 (checkContractMeta 14 16 9 1 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank1_noSentinel10 : bank1_14_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_1 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 16 9 15 rad14_16 quota14_16 stateBankCell 1 cBank_1

private abbrev sE_1 (i : ℕ) : PairBank := PairBank.build sLeaf_1 6 i 32

private theorem sR_1_0 : PairBank.navEqRange bank1_14_16 5 sE_1 0 8 = true := by decide +kernel
private theorem sR_1_8 : PairBank.navEqRange bank1_14_16 5 sE_1 8 8 = true := by decide +kernel
private theorem sR_1_16 : PairBank.navEqRange bank1_14_16 5 sE_1 16 8 = true := by decide +kernel
private theorem sR_1_24 : PairBank.navEqRange bank1_14_16 5 sE_1 24 8 = true := by decide +kernel

private theorem bank1_eq_checked :
    bank1_14_16 = PairBank.build sLeaf_1 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_1 6 5 32 bank1_14_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_1_0 sR_1_8 sR_1_16 sR_1_24)

theorem wf_ok_1 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 1 bank1_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 1 < 11) rfl checkRankInv9_ok
    wf_ok_2 cBank_1_eq cMeta_ok_1 bank1_noSentinel10 bank1_eq_checked).1

theorem step_block_1 :
    checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
      stateBankCell sharedEBank panelOnes panelMask 1 bank1_14_16 bank2_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 1 < 11) rfl checkRankInv9_ok
    wf_ok_2 cBank_1_eq cMeta_ok_1 bank1_noSentinel10 bank1_eq_checked).2

private abbrev cLeaf_0 : ℕ → ℕ × ℕ :=
  contractLeafFast 14 16 9 15 0 stateBankCell sharedEBank panelOnes panelMask bank1_14_16

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def cBank_0 : PairBank := eval% PairBank.build cLeaf_0 13 0 1

private abbrev cE_0 (i : ℕ) : PairBank := PairBank.build cLeaf_0 7 i 64

private theorem cR_0_0 : PairBank.navEqRange cBank_0 6 cE_0 0 8 = true := by decide +kernel
private theorem cR_0_8 : PairBank.navEqRange cBank_0 6 cE_0 8 8 = true := by decide +kernel
private theorem cR_0_16 : PairBank.navEqRange cBank_0 6 cE_0 16 8 = true := by decide +kernel
private theorem cR_0_24 : PairBank.navEqRange cBank_0 6 cE_0 24 8 = true := by decide +kernel
private theorem cR_0_32 : PairBank.navEqRange cBank_0 6 cE_0 32 8 = true := by decide +kernel
private theorem cR_0_40 : PairBank.navEqRange cBank_0 6 cE_0 40 8 = true := by decide +kernel
private theorem cR_0_48 : PairBank.navEqRange cBank_0 6 cE_0 48 8 = true := by decide +kernel
private theorem cR_0_56 : PairBank.navEqRange cBank_0 6 cE_0 56 8 = true := by decide +kernel

private theorem cBank_0_eq :
    cBank_0 = buildContractBank 14 16 9 15 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_14_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_0 7 6 64 cBank_0 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_0_0 cR_0_8 cR_0_16 cR_0_24 cR_0_32 cR_0_40 cR_0_48 cR_0_56)).trans
    (buildContractBankFast_eq 14 16 9 15 0 stateBankCell sharedEBank
      panelOnes panelMask bank1_14_16)

private theorem cMeta_ok_0 :
    checkRange 0 6006 (checkContractMeta 14 16 9 0 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank0_noSentinel10 : bank0_14_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_0 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 14 16 9 15 rad14_16 quota14_16 stateBankCell 0 cBank_0

private abbrev sE_0 (i : ℕ) : PairBank := PairBank.build sLeaf_0 6 i 32

private theorem sR_0_0 : PairBank.navEqRange bank0_14_16 5 sE_0 0 8 = true := by decide +kernel
private theorem sR_0_8 : PairBank.navEqRange bank0_14_16 5 sE_0 8 8 = true := by decide +kernel
private theorem sR_0_16 : PairBank.navEqRange bank0_14_16 5 sE_0 16 8 = true := by decide +kernel
private theorem sR_0_24 : PairBank.navEqRange bank0_14_16 5 sE_0 24 8 = true := by decide +kernel

private theorem bank0_eq_checked :
    bank0_14_16 = PairBank.build sLeaf_0 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_0 6 5 32 bank0_14_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_0_0 sR_0_8 sR_0_16 sR_0_24)

theorem wf_ok_0 :
    checkRange 0 2002 (checkWellFormedAt 14 stateBankCell 0 bank0_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 0 < 11) rfl checkRankInv9_ok
    wf_ok_1 cBank_0_eq cMeta_ok_0 bank0_noSentinel10 bank0_eq_checked).1

theorem step_block_0 :
    checkRange 0 2002 (checkStepAt 14 16 9 rad14_16 quota14_16
      stateBankCell sharedEBank panelOnes panelMask 0 bank0_14_16 bank1_14_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 0 < 11) rfl checkRankInv9_ok
    wf_ok_1 cBank_0_eq cMeta_ok_0 bank0_noSentinel10 bank0_eq_checked).2

#print axioms wf_ok_0
#print axioms wf_ok_1
#print axioms wf_ok_2
#print axioms step_block_0
#print axioms step_block_1
#print axioms step_block_2
end Uniform2754.ChainDetailed.Product.Cell14_16
