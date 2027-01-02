import Uniform2752FinalPProductCell17_16Defs
import Uniform2752FinalPProductGBankQ17Guard
import Uniform2752FinalPProductC1cProto

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell17_16

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev cLeaf_10 : ℕ → ℕ × ℕ :=
  contractLeafFast 17 16 9 15 10 stateBankCell sharedEBank panelOnes panelMask bank11_17_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_10 : PairBank := eval% PairBank.build cLeaf_10 13 0 1

private abbrev cE_10 (i : ℕ) : PairBank := PairBank.build cLeaf_10 7 i 64

private abbrev N0 (i : ℕ) := PairBank.navEqRange cBank_10 6 cE_10 i 8 = true
private theorem cR_10_0 : N0 0 := by decide +kernel
private theorem cR_10_8 : N0 8 := by decide +kernel
private theorem cR_10_16 : N0 16 := by decide +kernel
private theorem cR_10_24 : N0 24 := by decide +kernel
private theorem cR_10_32 : N0 32 := by decide +kernel
private theorem cR_10_40 : N0 40 := by decide +kernel
private theorem cR_10_48 : N0 48 := by decide +kernel
private theorem cR_10_56 : N0 56 := by decide +kernel

private theorem cBank_10_eq :
    cBank_10 = buildContractBank 17 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_17_16 :=
  (PairBank.eq_build_of_navEqRange cLeaf_10 7 6 64 cBank_10 rfl (by decide +kernel)
    (PairBank.navEqRange_join8 0 8 cR_10_0 cR_10_8 cR_10_16 cR_10_24 cR_10_32 cR_10_40 cR_10_48 cR_10_56)).trans
    (buildContractBankFast_eq 17 16 9 15 10 stateBankCell sharedEBank
      panelOnes panelMask bank11_17_16)

private theorem cMeta_ok_10 :
    checkRange 0 6006 (checkContractMeta 17 16 9 10 stateBankCell sharedEBank) = true := by
  decide +kernel

private theorem bank10_noSentinel10 : bank10_17_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_10 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 17 16 9 15 rad17_16 quota17_16 stateBankCell 10 cBank_10

private abbrev sE_10 (i : ℕ) : PairBank := PairBank.build sLeaf_10 6 i 32

private abbrev N1 (i : ℕ) := PairBank.navEqRange bank10_17_16 5 sE_10 i 8 = true
private theorem sR_10_0 : N1 0 := by decide +kernel
private theorem sR_10_8 : N1 8 := by decide +kernel
private theorem sR_10_16 : N1 16 := by decide +kernel
private theorem sR_10_24 : N1 24 := by decide +kernel

private theorem bank10_eq_checked :
    bank10_17_16 = PairBank.build sLeaf_10 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navEqRange sLeaf_10 6 5 32 bank10_17_16 rfl (by decide +kernel)
    (PairBank.navEqRange_join4 0 8 sR_10_0 sR_10_8 sR_10_16 sR_10_24)

private def pW0 := (checkedStepBank_wf_and_step (by decide : 10 < 11) rfl checkRankInv9_ok
    GBankQ17Guard.wf_ok_11 cBank_10_eq cMeta_ok_10 bank10_noSentinel10 bank10_eq_checked)
theorem wf_ok_10 :
    checkRange 0 2002 (checkWellFormedAt 17 stateBankCell 10 bank10_17_16) = true :=
  pW0.1

theorem step_block_10 :
    checkRange 0 2002 (checkStepAt 17 16 9 rad17_16 quota17_16
      stateBankCell sharedEBank panelOnes panelMask 10 bank10_17_16 bank11_17_16) = true :=
  pW0.2

end Uniform2754.ChainDetailed.Product.Cell17_16
