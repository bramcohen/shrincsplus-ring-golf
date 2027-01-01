import Uniform2752FinalPProductC1cProto
import Uniform2752FinalPProductCell12Wf6SeedProto
import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCell12_32Defs

/-!
Statement and proofs; built by the lead before landing.

Statement first. Linux VM benchmark prototype for `ProductRedesign2752` (`C1c.2` + `C1a` +
`fastRank` at block `j = 5` on load `q = 12`), proving **all four** obligations
`wf_ok_5_12_16`, `step_block_5_12_16`, `wf_ok_5_12_32`, and `step_block_5_12_32` in one module
(replacing `Cell12_16StepC`, `Cell12_32StepC`, and the `wf_ok_5` slices of both `Cell12_16StepG`
and `Cell12_32StepG`).
Namespace `Uniform2754.ChainDetailed.Product.Cell12C1cProto`.
Status of pieces: all theorems in this module are status (a) kernel checks (zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12C1cProto

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-- `fastRank`-backed contract leaf function of block `5` at `(12, 16)`. -/
private abbrev cLeaf_5 : ℕ → ℕ × ℕ :=
  contractLeafFast 12 16 9 15 5 stateByRank9 sharedEBank panelOnes panelMask Cell12_16.bank6_12_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private def cBank_5 : PairBank := eval% PairBank.build cLeaf_5 13 0 1

private abbrev cN_5 (i : ℕ) : PairBank := cBank_5.nav 6 i
private abbrev cE_5 (i : ℕ) : PairBank := PairBank.build cLeaf_5 7 i 64

private theorem cSub_eq_5_0 : cN_5 0 = cE_5 0 := by decide +kernel
private theorem cSub_eq_5_1 : cN_5 1 = cE_5 1 := by decide +kernel
private theorem cSub_eq_5_2 : cN_5 2 = cE_5 2 := by decide +kernel
private theorem cSub_eq_5_3 : cN_5 3 = cE_5 3 := by decide +kernel
private theorem cSub_eq_5_4 : cN_5 4 = cE_5 4 := by decide +kernel
private theorem cSub_eq_5_5 : cN_5 5 = cE_5 5 := by decide +kernel
private theorem cSub_eq_5_6 : cN_5 6 = cE_5 6 := by decide +kernel
private theorem cSub_eq_5_7 : cN_5 7 = cE_5 7 := by decide +kernel
private theorem cSub_eq_5_8 : cN_5 8 = cE_5 8 := by decide +kernel
private theorem cSub_eq_5_9 : cN_5 9 = cE_5 9 := by decide +kernel
private theorem cSub_eq_5_10 : cN_5 10 = cE_5 10 := by decide +kernel
private theorem cSub_eq_5_11 : cN_5 11 = cE_5 11 := by decide +kernel
private theorem cSub_eq_5_12 : cN_5 12 = cE_5 12 := by decide +kernel
private theorem cSub_eq_5_13 : cN_5 13 = cE_5 13 := by decide +kernel
private theorem cSub_eq_5_14 : cN_5 14 = cE_5 14 := by decide +kernel
private theorem cSub_eq_5_15 : cN_5 15 = cE_5 15 := by decide +kernel
private theorem cSub_eq_5_16 : cN_5 16 = cE_5 16 := by decide +kernel
private theorem cSub_eq_5_17 : cN_5 17 = cE_5 17 := by decide +kernel
private theorem cSub_eq_5_18 : cN_5 18 = cE_5 18 := by decide +kernel
private theorem cSub_eq_5_19 : cN_5 19 = cE_5 19 := by decide +kernel
private theorem cSub_eq_5_20 : cN_5 20 = cE_5 20 := by decide +kernel
private theorem cSub_eq_5_21 : cN_5 21 = cE_5 21 := by decide +kernel
private theorem cSub_eq_5_22 : cN_5 22 = cE_5 22 := by decide +kernel
private theorem cSub_eq_5_23 : cN_5 23 = cE_5 23 := by decide +kernel
private theorem cSub_eq_5_24 : cN_5 24 = cE_5 24 := by decide +kernel
private theorem cSub_eq_5_25 : cN_5 25 = cE_5 25 := by decide +kernel
private theorem cSub_eq_5_26 : cN_5 26 = cE_5 26 := by decide +kernel
private theorem cSub_eq_5_27 : cN_5 27 = cE_5 27 := by decide +kernel
private theorem cSub_eq_5_28 : cN_5 28 = cE_5 28 := by decide +kernel
private theorem cSub_eq_5_29 : cN_5 29 = cE_5 29 := by decide +kernel
private theorem cSub_eq_5_30 : cN_5 30 = cE_5 30 := by decide +kernel
private theorem cSub_eq_5_31 : cN_5 31 = cE_5 31 := by decide +kernel
private theorem cSub_eq_5_32 : cN_5 32 = cE_5 32 := by decide +kernel
private theorem cSub_eq_5_33 : cN_5 33 = cE_5 33 := by decide +kernel
private theorem cSub_eq_5_34 : cN_5 34 = cE_5 34 := by decide +kernel
private theorem cSub_eq_5_35 : cN_5 35 = cE_5 35 := by decide +kernel
private theorem cSub_eq_5_36 : cN_5 36 = cE_5 36 := by decide +kernel
private theorem cSub_eq_5_37 : cN_5 37 = cE_5 37 := by decide +kernel
private theorem cSub_eq_5_38 : cN_5 38 = cE_5 38 := by decide +kernel
private theorem cSub_eq_5_39 : cN_5 39 = cE_5 39 := by decide +kernel
private theorem cSub_eq_5_40 : cN_5 40 = cE_5 40 := by decide +kernel
private theorem cSub_eq_5_41 : cN_5 41 = cE_5 41 := by decide +kernel
private theorem cSub_eq_5_42 : cN_5 42 = cE_5 42 := by decide +kernel
private theorem cSub_eq_5_43 : cN_5 43 = cE_5 43 := by decide +kernel
private theorem cSub_eq_5_44 : cN_5 44 = cE_5 44 := by decide +kernel
private theorem cSub_eq_5_45 : cN_5 45 = cE_5 45 := by decide +kernel
private theorem cSub_eq_5_46 : cN_5 46 = cE_5 46 := by decide +kernel
private theorem cSub_eq_5_47 : cN_5 47 = cE_5 47 := by decide +kernel
private theorem cSub_eq_5_48 : cN_5 48 = cE_5 48 := by decide +kernel
private theorem cSub_eq_5_49 : cN_5 49 = cE_5 49 := by decide +kernel
private theorem cSub_eq_5_50 : cN_5 50 = cE_5 50 := by decide +kernel
private theorem cSub_eq_5_51 : cN_5 51 = cE_5 51 := by decide +kernel
private theorem cSub_eq_5_52 : cN_5 52 = cE_5 52 := by decide +kernel
private theorem cSub_eq_5_53 : cN_5 53 = cE_5 53 := by decide +kernel
private theorem cSub_eq_5_54 : cN_5 54 = cE_5 54 := by decide +kernel
private theorem cSub_eq_5_55 : cN_5 55 = cE_5 55 := by decide +kernel
private theorem cSub_eq_5_56 : cN_5 56 = cE_5 56 := by decide +kernel
private theorem cSub_eq_5_57 : cN_5 57 = cE_5 57 := by decide +kernel
private theorem cSub_eq_5_58 : cN_5 58 = cE_5 58 := by decide +kernel
private theorem cSub_eq_5_59 : cN_5 59 = cE_5 59 := by decide +kernel
private theorem cSub_eq_5_60 : cN_5 60 = cE_5 60 := by decide +kernel
private theorem cSub_eq_5_61 : cN_5 61 = cE_5 61 := by decide +kernel
private theorem cSub_eq_5_62 : cN_5 62 = cE_5 62 := by decide +kernel
private theorem cSub_eq_5_63 : cN_5 63 = cE_5 63 := by decide +kernel

private theorem cBank_5_eq :
    cBank_5 = buildContractBank 12 16 9 15 5 stateByRank9 sharedEBank
      panelOnes panelMask Cell12_16.bank6_12_16 :=
  (PairBank.eq_build_of_navOK cLeaf_5 7 6 64 cBank_5 rfl (by decide +kernel)
    ⟨cSub_eq_5_0, cSub_eq_5_1, cSub_eq_5_2, cSub_eq_5_3, cSub_eq_5_4, cSub_eq_5_5, cSub_eq_5_6, cSub_eq_5_7,
     cSub_eq_5_8, cSub_eq_5_9, cSub_eq_5_10, cSub_eq_5_11, cSub_eq_5_12, cSub_eq_5_13, cSub_eq_5_14, cSub_eq_5_15,
     cSub_eq_5_16, cSub_eq_5_17, cSub_eq_5_18, cSub_eq_5_19, cSub_eq_5_20, cSub_eq_5_21, cSub_eq_5_22, cSub_eq_5_23,
     cSub_eq_5_24, cSub_eq_5_25, cSub_eq_5_26, cSub_eq_5_27, cSub_eq_5_28, cSub_eq_5_29, cSub_eq_5_30, cSub_eq_5_31,
     cSub_eq_5_32, cSub_eq_5_33, cSub_eq_5_34, cSub_eq_5_35, cSub_eq_5_36, cSub_eq_5_37, cSub_eq_5_38, cSub_eq_5_39,
     cSub_eq_5_40, cSub_eq_5_41, cSub_eq_5_42, cSub_eq_5_43, cSub_eq_5_44, cSub_eq_5_45, cSub_eq_5_46, cSub_eq_5_47,
     cSub_eq_5_48, cSub_eq_5_49, cSub_eq_5_50, cSub_eq_5_51, cSub_eq_5_52, cSub_eq_5_53, cSub_eq_5_54, cSub_eq_5_55,
     cSub_eq_5_56, cSub_eq_5_57, cSub_eq_5_58, cSub_eq_5_59, cSub_eq_5_60, cSub_eq_5_61, cSub_eq_5_62, cSub_eq_5_63,
     trivial⟩).trans
    (buildContractBankFast_eq 12 16 9 15 5 stateByRank9 sharedEBank
      panelOnes panelMask Cell12_16.bank6_12_16)

private theorem cMeta_ok_5 :
    checkRange 0 6006 (checkContractMeta 12 16 9 5 stateByRank9 sharedEBank) = true := by
  decide +kernel

private theorem bank5_noSentinel10 : Cell12_16.bank5_12_16.noSentinel10 = true := by
  decide +kernel

private abbrev sLeaf_5 : ℕ → ℕ × ℕ :=
  checkedStepLeaf 12 16 9 15 Cell12_16.rad12_16 Cell12_16.quota12_16 stateByRank9 5 cBank_5

private abbrev sN_5 (i : ℕ) : PairBank := Cell12_16.bank5_12_16.nav 5 i
private abbrev sE_5 (i : ℕ) : PairBank := PairBank.build sLeaf_5 6 i 32

private theorem sSub_5_0 : sN_5 0 = sE_5 0 := by decide +kernel
private theorem sSub_5_1 : sN_5 1 = sE_5 1 := by decide +kernel
private theorem sSub_5_2 : sN_5 2 = sE_5 2 := by decide +kernel
private theorem sSub_5_3 : sN_5 3 = sE_5 3 := by decide +kernel
private theorem sSub_5_4 : sN_5 4 = sE_5 4 := by decide +kernel
private theorem sSub_5_5 : sN_5 5 = sE_5 5 := by decide +kernel
private theorem sSub_5_6 : sN_5 6 = sE_5 6 := by decide +kernel
private theorem sSub_5_7 : sN_5 7 = sE_5 7 := by decide +kernel
private theorem sSub_5_8 : sN_5 8 = sE_5 8 := by decide +kernel
private theorem sSub_5_9 : sN_5 9 = sE_5 9 := by decide +kernel
private theorem sSub_5_10 : sN_5 10 = sE_5 10 := by decide +kernel
private theorem sSub_5_11 : sN_5 11 = sE_5 11 := by decide +kernel
private theorem sSub_5_12 : sN_5 12 = sE_5 12 := by decide +kernel
private theorem sSub_5_13 : sN_5 13 = sE_5 13 := by decide +kernel
private theorem sSub_5_14 : sN_5 14 = sE_5 14 := by decide +kernel
private theorem sSub_5_15 : sN_5 15 = sE_5 15 := by decide +kernel
private theorem sSub_5_16 : sN_5 16 = sE_5 16 := by decide +kernel
private theorem sSub_5_17 : sN_5 17 = sE_5 17 := by decide +kernel
private theorem sSub_5_18 : sN_5 18 = sE_5 18 := by decide +kernel
private theorem sSub_5_19 : sN_5 19 = sE_5 19 := by decide +kernel
private theorem sSub_5_20 : sN_5 20 = sE_5 20 := by decide +kernel
private theorem sSub_5_21 : sN_5 21 = sE_5 21 := by decide +kernel
private theorem sSub_5_22 : sN_5 22 = sE_5 22 := by decide +kernel
private theorem sSub_5_23 : sN_5 23 = sE_5 23 := by decide +kernel
private theorem sSub_5_24 : sN_5 24 = sE_5 24 := by decide +kernel
private theorem sSub_5_25 : sN_5 25 = sE_5 25 := by decide +kernel
private theorem sSub_5_26 : sN_5 26 = sE_5 26 := by decide +kernel
private theorem sSub_5_27 : sN_5 27 = sE_5 27 := by decide +kernel
private theorem sSub_5_28 : sN_5 28 = sE_5 28 := by decide +kernel
private theorem sSub_5_29 : sN_5 29 = sE_5 29 := by decide +kernel
private theorem sSub_5_30 : sN_5 30 = sE_5 30 := by decide +kernel
private theorem sSub_5_31 : sN_5 31 = sE_5 31 := by decide +kernel

private theorem bank5_12_16_eq_checked :
    Cell12_16.bank5_12_16 = PairBank.build sLeaf_5 (stateBankDepth 9) 0 1 :=
  PairBank.eq_build_of_navOK sLeaf_5 6 5 32 Cell12_16.bank5_12_16 rfl (by decide +kernel)
    ⟨sSub_5_0, sSub_5_1, sSub_5_2, sSub_5_3, sSub_5_4, sSub_5_5, sSub_5_6, sSub_5_7,
     sSub_5_8, sSub_5_9, sSub_5_10, sSub_5_11, sSub_5_12, sSub_5_13, sSub_5_14, sSub_5_15,
     sSub_5_16, sSub_5_17, sSub_5_18, sSub_5_19, sSub_5_20, sSub_5_21, sSub_5_22, sSub_5_23,
     sSub_5_24, sSub_5_25, sSub_5_26, sSub_5_27, sSub_5_28, sSub_5_29, sSub_5_30, sSub_5_31,
     trivial⟩

theorem wf_ok_5_12_16 :
    checkRange 0 2002 (checkWellFormedAt 12 Cell12_16.stateBankCell 5 Cell12_16.bank5_12_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 5 < 11) rfl checkRankInv9_ok
    Cell12Wf6SeedProto.wf_ok_6_12_16 cBank_5_eq cMeta_ok_5
    bank5_noSentinel10 bank5_12_16_eq_checked).1

theorem step_block_5_12_16 :
    checkRange 0 2002 (checkStepAt 12 16 9 Cell12_16.rad12_16 Cell12_16.quota12_16
      Cell12_16.stateBankCell sharedEBank panelOnes panelMask 5
      Cell12_16.bank5_12_16 Cell12_16.bank6_12_16) = true :=
  (checkedStepBank_wf_and_step (by decide : 5 < 11) rfl checkRankInv9_ok
    Cell12Wf6SeedProto.wf_ok_6_12_16 cBank_5_eq cMeta_ok_5
    bank5_noSentinel10 bank5_12_16_eq_checked).2

private theorem rad5_16_eq_32 :
    checkRadEqAtBlock 12 Cell12_16.rad12_16 Cell12_32.rad12_32 5 = true := by
  decide +kernel

private theorem bank5_16_eq_32 : Cell12_16.bank5_12_16 = Cell12_32.bank5_12_32 := by
  decide +kernel

private theorem bank6_16_eq_32 : Cell12_16.bank6_12_16 = Cell12_32.bank6_12_32 := by
  decide +kernel

theorem wf_ok_5_12_32 :
    checkRange 0 2002 (checkWellFormedAt 12 Cell12_32.stateBankCell 5 Cell12_32.bank5_12_32) = true := by
  rw [← bank5_16_eq_32]
  exact wf_ok_5_12_16

theorem step_block_5_12_32 :
    checkRange 0 2002 (checkStepAt 12 32 9 Cell12_32.rad12_32 Cell12_32.quota12_32
      Cell12_32.stateBankCell sharedEBank panelOnes panelMask 5
      Cell12_32.bank5_12_32 Cell12_32.bank6_12_32) = true :=
  checkStepAt_congr_rad_quota (by decide : 5 ≤ 5) rad5_16_eq_32
    bank5_16_eq_32 bank6_16_eq_32 step_block_5_12_16

#print axioms wf_ok_5_12_16
#print axioms step_block_5_12_16
#print axioms wf_ok_5_12_32
#print axioms step_block_5_12_32

end Uniform2754.ChainDetailed.Product.Cell12C1cProto
