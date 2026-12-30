import ShrinkSix2752
import Uniform2752FinalPProductCell6_16Defs
import Uniform2752FinalPProductCell6_16GBankA
import Uniform2752FinalPProductCell6_16GBankB
import Uniform2752FinalPProductCell6_16EBankA1
import Uniform2752FinalPProductCell6_16EBankA2
import Uniform2752FinalPProductCell6_16EBankA3
import Uniform2752FinalPProductCell6_16EBankA4
import Uniform2752FinalPProductCell6_16EBankB1
import Uniform2752FinalPProductCell6_16EBankB2
import Uniform2752FinalPProductCell6_16EBankB3
import Uniform2752FinalPProductCell6_16EBankB4

/-! Shrink2752.md, The cap-six step without a sentinel bound. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell6_16.Closed

set_option Elab.async false

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-! ### Zero-`rw` Bank Equality Assembly from Slice Modules -/

private theorem natBank_bit_eq {l₁ l₂ r₁ r₂ : NatBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :
    NatBank.bit l₁ r₁ = NatBank.bit l₂ r₂ := by
  cases hl; cases hr; rfl

private theorem edgeBank_bit_eq {l₁ l₂ r₁ r₂ : EdgeBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :
    EdgeBank.bit l₁ r₁ = EdgeBank.bit l₂ r₂ := by
  cases hl; cases hr; rfl

private theorem natBank_unfold5 (f : ℕ → ℕ) :
    NatBank.build f 11 0 1 = (.bit (.bit (.bit (.bit (.bit (NatBank.build f 6 0 32) (NatBank.build f 6 16 32)) (.bit (NatBank.build f 6 8 32) (NatBank.build f 6 24 32))) (.bit (.bit (NatBank.build f 6 4 32) (NatBank.build f 6 20 32)) (.bit (NatBank.build f 6 12 32) (NatBank.build f 6 28 32)))) (.bit (.bit (.bit (NatBank.build f 6 2 32) (NatBank.build f 6 18 32)) (.bit (NatBank.build f 6 10 32) (NatBank.build f 6 26 32))) (.bit (.bit (NatBank.build f 6 6 32) (NatBank.build f 6 22 32)) (.bit (NatBank.build f 6 14 32) (NatBank.build f 6 30 32))))) (.bit (.bit (.bit (.bit (NatBank.build f 6 1 32) (NatBank.build f 6 17 32)) (.bit (NatBank.build f 6 9 32) (NatBank.build f 6 25 32))) (.bit (.bit (NatBank.build f 6 5 32) (NatBank.build f 6 21 32)) (.bit (NatBank.build f 6 13 32) (NatBank.build f 6 29 32)))) (.bit (.bit (.bit (NatBank.build f 6 3 32) (NatBank.build f 6 19 32)) (.bit (NatBank.build f 6 11 32) (NatBank.build f 6 27 32))) (.bit (.bit (NatBank.build f 6 7 32) (NatBank.build f 6 23 32)) (.bit (NatBank.build f 6 15 32) (NatBank.build f 6 31 32)))))) := rfl

theorem gBank6_16_eq : gBank6_16 = buildGuardFeeBank6 :=
  Eq.trans (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_0 gSub_eq_16) (natBank_bit_eq gSub_eq_8 gSub_eq_24)) (natBank_bit_eq (natBank_bit_eq gSub_eq_4 gSub_eq_20) (natBank_bit_eq gSub_eq_12 gSub_eq_28))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_2 gSub_eq_18) (natBank_bit_eq gSub_eq_10 gSub_eq_26)) (natBank_bit_eq (natBank_bit_eq gSub_eq_6 gSub_eq_22) (natBank_bit_eq gSub_eq_14 gSub_eq_30)))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_1 gSub_eq_17) (natBank_bit_eq gSub_eq_9 gSub_eq_25)) (natBank_bit_eq (natBank_bit_eq gSub_eq_5 gSub_eq_21) (natBank_bit_eq gSub_eq_13 gSub_eq_29))) (natBank_bit_eq (natBank_bit_eq (natBank_bit_eq gSub_eq_3 gSub_eq_19) (natBank_bit_eq gSub_eq_11 gSub_eq_27)) (natBank_bit_eq (natBank_bit_eq gSub_eq_7 gSub_eq_23) (natBank_bit_eq gSub_eq_15 gSub_eq_31))))) (natBank_unfold5 guardFeeLeaf6).symm

private theorem edgeBank_unfold6 (f : ℕ → List CompactEdge) :
    EdgeBank.build f 9 0 1 = (.bit (.bit (.bit (.bit (.bit (.bit (EdgeBank.build f 3 0 64) (EdgeBank.build f 3 32 64)) (.bit (EdgeBank.build f 3 16 64) (EdgeBank.build f 3 48 64))) (.bit (.bit (EdgeBank.build f 3 8 64) (EdgeBank.build f 3 40 64)) (.bit (EdgeBank.build f 3 24 64) (EdgeBank.build f 3 56 64)))) (.bit (.bit (.bit (EdgeBank.build f 3 4 64) (EdgeBank.build f 3 36 64)) (.bit (EdgeBank.build f 3 20 64) (EdgeBank.build f 3 52 64))) (.bit (.bit (EdgeBank.build f 3 12 64) (EdgeBank.build f 3 44 64)) (.bit (EdgeBank.build f 3 28 64) (EdgeBank.build f 3 60 64))))) (.bit (.bit (.bit (.bit (EdgeBank.build f 3 2 64) (EdgeBank.build f 3 34 64)) (.bit (EdgeBank.build f 3 18 64) (EdgeBank.build f 3 50 64))) (.bit (.bit (EdgeBank.build f 3 10 64) (EdgeBank.build f 3 42 64)) (.bit (EdgeBank.build f 3 26 64) (EdgeBank.build f 3 58 64)))) (.bit (.bit (.bit (EdgeBank.build f 3 6 64) (EdgeBank.build f 3 38 64)) (.bit (EdgeBank.build f 3 22 64) (EdgeBank.build f 3 54 64))) (.bit (.bit (EdgeBank.build f 3 14 64) (EdgeBank.build f 3 46 64)) (.bit (EdgeBank.build f 3 30 64) (EdgeBank.build f 3 62 64)))))) (.bit (.bit (.bit (.bit (.bit (EdgeBank.build f 3 1 64) (EdgeBank.build f 3 33 64)) (.bit (EdgeBank.build f 3 17 64) (EdgeBank.build f 3 49 64))) (.bit (.bit (EdgeBank.build f 3 9 64) (EdgeBank.build f 3 41 64)) (.bit (EdgeBank.build f 3 25 64) (EdgeBank.build f 3 57 64)))) (.bit (.bit (.bit (EdgeBank.build f 3 5 64) (EdgeBank.build f 3 37 64)) (.bit (EdgeBank.build f 3 21 64) (EdgeBank.build f 3 53 64))) (.bit (.bit (EdgeBank.build f 3 13 64) (EdgeBank.build f 3 45 64)) (.bit (EdgeBank.build f 3 29 64) (EdgeBank.build f 3 61 64))))) (.bit (.bit (.bit (.bit (EdgeBank.build f 3 3 64) (EdgeBank.build f 3 35 64)) (.bit (EdgeBank.build f 3 19 64) (EdgeBank.build f 3 51 64))) (.bit (.bit (EdgeBank.build f 3 11 64) (EdgeBank.build f 3 43 64)) (.bit (EdgeBank.build f 3 27 64) (EdgeBank.build f 3 59 64)))) (.bit (.bit (.bit (EdgeBank.build f 3 7 64) (EdgeBank.build f 3 39 64)) (.bit (EdgeBank.build f 3 23 64) (EdgeBank.build f 3 55 64))) (.bit (.bit (EdgeBank.build f 3 15 64) (EdgeBank.build f 3 47 64)) (.bit (EdgeBank.build f 3 31 64) (EdgeBank.build f 3 63 64))))))) := rfl

theorem eBank6_16_eq : eBank6_16 = buildRankGroupBank6_16 :=
  Eq.trans (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_0 eSub_eq_32) (edgeBank_bit_eq eSub_eq_16 eSub_eq_48)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_8 eSub_eq_40) (edgeBank_bit_eq eSub_eq_24 eSub_eq_56))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_4 eSub_eq_36) (edgeBank_bit_eq eSub_eq_20 eSub_eq_52)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_12 eSub_eq_44) (edgeBank_bit_eq eSub_eq_28 eSub_eq_60)))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_2 eSub_eq_34) (edgeBank_bit_eq eSub_eq_18 eSub_eq_50)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_10 eSub_eq_42) (edgeBank_bit_eq eSub_eq_26 eSub_eq_58))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_6 eSub_eq_38) (edgeBank_bit_eq eSub_eq_22 eSub_eq_54)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_14 eSub_eq_46) (edgeBank_bit_eq eSub_eq_30 eSub_eq_62))))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_1 eSub_eq_33) (edgeBank_bit_eq eSub_eq_17 eSub_eq_49)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_9 eSub_eq_41) (edgeBank_bit_eq eSub_eq_25 eSub_eq_57))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_5 eSub_eq_37) (edgeBank_bit_eq eSub_eq_21 eSub_eq_53)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_13 eSub_eq_45) (edgeBank_bit_eq eSub_eq_29 eSub_eq_61)))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_3 eSub_eq_35) (edgeBank_bit_eq eSub_eq_19 eSub_eq_51)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_11 eSub_eq_43) (edgeBank_bit_eq eSub_eq_27 eSub_eq_59))) (edgeBank_bit_eq (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_7 eSub_eq_39) (edgeBank_bit_eq eSub_eq_23 eSub_eq_55)) (edgeBank_bit_eq (edgeBank_bit_eq eSub_eq_15 eSub_eq_47) (edgeBank_bit_eq eSub_eq_31 eSub_eq_63)))))) (edgeBank_unfold6 rankGroupLeaf6_16).symm

/-! ### Split Per-Block and Per-Slice `decide +kernel` Checks -/

theorem checkRankInv6_ok : checkRankInv6 = true := by decide +kernel

private theorem wf_ok_0_0 : checkRange 0 231 (checkWellFormedAt 0 bank0_6_16) = true :=
  Fast.well 0 bank0_6_16 0 231 (by decide +kernel)
private theorem wf_ok_0_1 : checkRange 231 462 (checkWellFormedAt 0 bank0_6_16) = true :=
  Fast.well 0 bank0_6_16 231 462 (by decide +kernel)
private theorem wf_ok_0 : checkRange 0 462 (checkWellFormedAt 0 bank0_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_0_0 wf_ok_0_1
private theorem wf_ok_1_0 : checkRange 0 231 (checkWellFormedAt 1 bank1_6_16) = true :=
  Fast.well 1 bank1_6_16 0 231 (by decide +kernel)
private theorem wf_ok_1_1 : checkRange 231 462 (checkWellFormedAt 1 bank1_6_16) = true :=
  Fast.well 1 bank1_6_16 231 462 (by decide +kernel)
private theorem wf_ok_1 : checkRange 0 462 (checkWellFormedAt 1 bank1_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_1_0 wf_ok_1_1
private theorem wf_ok_2_0 : checkRange 0 231 (checkWellFormedAt 2 bank2_6_16) = true :=
  Fast.well 2 bank2_6_16 0 231 (by decide +kernel)
private theorem wf_ok_2_1 : checkRange 231 462 (checkWellFormedAt 2 bank2_6_16) = true :=
  Fast.well 2 bank2_6_16 231 462 (by decide +kernel)
private theorem wf_ok_2 : checkRange 0 462 (checkWellFormedAt 2 bank2_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_2_0 wf_ok_2_1
private theorem wf_ok_3_0 : checkRange 0 231 (checkWellFormedAt 3 bank3_6_16) = true :=
  Fast.well 3 bank3_6_16 0 231 (by decide +kernel)
private theorem wf_ok_3_1 : checkRange 231 462 (checkWellFormedAt 3 bank3_6_16) = true :=
  Fast.well 3 bank3_6_16 231 462 (by decide +kernel)
private theorem wf_ok_3 : checkRange 0 462 (checkWellFormedAt 3 bank3_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_3_0 wf_ok_3_1
private theorem wf_ok_4_0 : checkRange 0 231 (checkWellFormedAt 4 bank4_6_16) = true :=
  Fast.well 4 bank4_6_16 0 231 (by decide +kernel)
private theorem wf_ok_4_1 : checkRange 231 462 (checkWellFormedAt 4 bank4_6_16) = true :=
  Fast.well 4 bank4_6_16 231 462 (by decide +kernel)
private theorem wf_ok_4 : checkRange 0 462 (checkWellFormedAt 4 bank4_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_4_0 wf_ok_4_1
private theorem wf_ok_5_0 : checkRange 0 231 (checkWellFormedAt 5 bank5_6_16) = true :=
  Fast.well 5 bank5_6_16 0 231 (by decide +kernel)
private theorem wf_ok_5_1 : checkRange 231 462 (checkWellFormedAt 5 bank5_6_16) = true :=
  Fast.well 5 bank5_6_16 231 462 (by decide +kernel)
private theorem wf_ok_5 : checkRange 0 462 (checkWellFormedAt 5 bank5_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_5_0 wf_ok_5_1
private theorem wf_ok_6_0 : checkRange 0 231 (checkWellFormedAt 6 bank6_6_16) = true :=
  Fast.well 6 bank6_6_16 0 231 (by decide +kernel)
private theorem wf_ok_6_1 : checkRange 231 462 (checkWellFormedAt 6 bank6_6_16) = true :=
  Fast.well 6 bank6_6_16 231 462 (by decide +kernel)
private theorem wf_ok_6 : checkRange 0 462 (checkWellFormedAt 6 bank6_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_6_0 wf_ok_6_1
private theorem wf_ok_7_0 : checkRange 0 231 (checkWellFormedAt 7 bank7_6_16) = true :=
  Fast.well 7 bank7_6_16 0 231 (by decide +kernel)
private theorem wf_ok_7_1 : checkRange 231 462 (checkWellFormedAt 7 bank7_6_16) = true :=
  Fast.well 7 bank7_6_16 231 462 (by decide +kernel)
private theorem wf_ok_7 : checkRange 0 462 (checkWellFormedAt 7 bank7_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_7_0 wf_ok_7_1
private theorem wf_ok_8_0 : checkRange 0 231 (checkWellFormedAt 8 bank8_6_16) = true :=
  Fast.well 8 bank8_6_16 0 231 (by decide +kernel)
private theorem wf_ok_8_1 : checkRange 231 462 (checkWellFormedAt 8 bank8_6_16) = true :=
  Fast.well 8 bank8_6_16 231 462 (by decide +kernel)
private theorem wf_ok_8 : checkRange 0 462 (checkWellFormedAt 8 bank8_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_8_0 wf_ok_8_1
private theorem wf_ok_9_0 : checkRange 0 231 (checkWellFormedAt 9 bank9_6_16) = true :=
  Fast.well 9 bank9_6_16 0 231 (by decide +kernel)
private theorem wf_ok_9_1 : checkRange 231 462 (checkWellFormedAt 9 bank9_6_16) = true :=
  Fast.well 9 bank9_6_16 231 462 (by decide +kernel)
private theorem wf_ok_9 : checkRange 0 462 (checkWellFormedAt 9 bank9_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_9_0 wf_ok_9_1
private theorem wf_ok_10_0 : checkRange 0 231 (checkWellFormedAt 10 bank10_6_16) = true :=
  Fast.well 10 bank10_6_16 0 231 (by decide +kernel)
private theorem wf_ok_10_1 : checkRange 231 462 (checkWellFormedAt 10 bank10_6_16) = true :=
  Fast.well 10 bank10_6_16 231 462 (by decide +kernel)
private theorem wf_ok_10 : checkRange 0 462 (checkWellFormedAt 10 bank10_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_10_0 wf_ok_10_1
private theorem wf_ok_11_0 : checkRange 0 231 (checkWellFormedAt 11 bank11_6_16) = true :=
  Fast.well 11 bank11_6_16 0 231 (by decide +kernel)
private theorem wf_ok_11_1 : checkRange 231 462 (checkWellFormedAt 11 bank11_6_16) = true :=
  Fast.well 11 bank11_6_16 231 462 (by decide +kernel)
private theorem wf_ok_11 : checkRange 0 462 (checkWellFormedAt 11 bank11_6_16) = true :=
  checkRange_join (by decide) (by decide) wf_ok_11_0 wf_ok_11_1

theorem wf_ok_all (j : ℕ) (hj : j ≤ 11) :
    checkRange 0 462 (checkWellFormedAt j (bankAt6_16 j)) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact wf_ok_0
  · exact wf_ok_1
  · exact wf_ok_2
  · exact wf_ok_3
  · exact wf_ok_4
  · exact wf_ok_5
  · exact wf_ok_6
  · exact wf_ok_7
  · exact wf_ok_8
  · exact wf_ok_9
  · exact wf_ok_10
  · exact wf_ok_11
  · omega

private theorem step_ok_0_0 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 0 bank0_6_16 bank1_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_0 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 0 bank0_6_16 bank1_6_16) = true :=
  step_ok_0_0

private theorem step_ok_1_0 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 1 bank1_6_16 bank2_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_1 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 1 bank1_6_16 bank2_6_16) = true :=
  step_ok_1_0

private theorem step_ok_2_0 : checkRange 0 240 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_1 : checkRange 240 281 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_2 : checkRange 281 345 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_3 : checkRange 345 375 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_4 : checkRange 375 415 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_5 : checkRange 415 449 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_2_6 : checkRange 449 462 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_2 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 2 bank2_6_16 bank3_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_2_0 (checkRange_join (by decide) (by decide) step_ok_2_1 (checkRange_join (by decide) (by decide) step_ok_2_2 (checkRange_join (by decide) (by decide) step_ok_2_3 (checkRange_join (by decide) (by decide) step_ok_2_4 (checkRange_join (by decide) (by decide) step_ok_2_5 step_ok_2_6))))))

private theorem step_ok_3_0 : checkRange 0 217 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_1 : checkRange 217 221 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_2 : checkRange 221 224 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_3 : checkRange 224 227 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_4 : checkRange 227 233 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_5 : checkRange 233 240 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_6 : checkRange 240 248 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_7 : checkRange 248 270 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_8 : checkRange 270 276 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_9 : checkRange 276 286 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_10 : checkRange 286 310 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_11 : checkRange 310 340 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_12 : checkRange 340 344 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_13 : checkRange 344 347 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_14 : checkRange 347 352 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_15 : checkRange 352 360 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_16 : checkRange 360 376 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_17 : checkRange 376 392 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_18 : checkRange 392 410 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_19 : checkRange 410 414 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_20 : checkRange 414 427 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_21 : checkRange 427 444 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_3_22 : checkRange 444 462 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_3 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 3 bank3_6_16 bank4_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_3_0 (checkRange_join (by decide) (by decide) step_ok_3_1 (checkRange_join (by decide) (by decide) step_ok_3_2 (checkRange_join (by decide) (by decide) step_ok_3_3 (checkRange_join (by decide) (by decide) step_ok_3_4 (checkRange_join (by decide) (by decide) step_ok_3_5 (checkRange_join (by decide) (by decide) step_ok_3_6 (checkRange_join (by decide) (by decide) step_ok_3_7 (checkRange_join (by decide) (by decide) step_ok_3_8 (checkRange_join (by decide) (by decide) step_ok_3_9 (checkRange_join (by decide) (by decide) step_ok_3_10 (checkRange_join (by decide) (by decide) step_ok_3_11 (checkRange_join (by decide) (by decide) step_ok_3_12 (checkRange_join (by decide) (by decide) step_ok_3_13 (checkRange_join (by decide) (by decide) step_ok_3_14 (checkRange_join (by decide) (by decide) step_ok_3_15 (checkRange_join (by decide) (by decide) step_ok_3_16 (checkRange_join (by decide) (by decide) step_ok_3_17 (checkRange_join (by decide) (by decide) step_ok_3_18 (checkRange_join (by decide) (by decide) step_ok_3_19 (checkRange_join (by decide) (by decide) step_ok_3_20 (checkRange_join (by decide) (by decide) step_ok_3_21 step_ok_3_22))))))))))))))))))))))

private theorem step_ok_4_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_4_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_4 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 4 bank4_6_16 bank5_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_4_0 (checkRange_join (by decide) (by decide) step_ok_4_1 (checkRange_join (by decide) (by decide) step_ok_4_2 (checkRange_join (by decide) (by decide) step_ok_4_3 (checkRange_join (by decide) (by decide) step_ok_4_4 (checkRange_join (by decide) (by decide) step_ok_4_5 (checkRange_join (by decide) (by decide) step_ok_4_6 (checkRange_join (by decide) (by decide) step_ok_4_7 (checkRange_join (by decide) (by decide) step_ok_4_8 (checkRange_join (by decide) (by decide) step_ok_4_9 (checkRange_join (by decide) (by decide) step_ok_4_10 (checkRange_join (by decide) (by decide) step_ok_4_11 step_ok_4_12))))))))))))

private theorem step_ok_5_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_5_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_5 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 5 bank5_6_16 bank6_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_5_0 (checkRange_join (by decide) (by decide) step_ok_5_1 (checkRange_join (by decide) (by decide) step_ok_5_2 (checkRange_join (by decide) (by decide) step_ok_5_3 (checkRange_join (by decide) (by decide) step_ok_5_4 (checkRange_join (by decide) (by decide) step_ok_5_5 (checkRange_join (by decide) (by decide) step_ok_5_6 (checkRange_join (by decide) (by decide) step_ok_5_7 (checkRange_join (by decide) (by decide) step_ok_5_8 (checkRange_join (by decide) (by decide) step_ok_5_9 (checkRange_join (by decide) (by decide) step_ok_5_10 (checkRange_join (by decide) (by decide) step_ok_5_11 step_ok_5_12))))))))))))

private theorem step_ok_6_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_6_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_6 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 6 bank6_6_16 bank7_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_6_0 (checkRange_join (by decide) (by decide) step_ok_6_1 (checkRange_join (by decide) (by decide) step_ok_6_2 (checkRange_join (by decide) (by decide) step_ok_6_3 (checkRange_join (by decide) (by decide) step_ok_6_4 (checkRange_join (by decide) (by decide) step_ok_6_5 (checkRange_join (by decide) (by decide) step_ok_6_6 (checkRange_join (by decide) (by decide) step_ok_6_7 (checkRange_join (by decide) (by decide) step_ok_6_8 (checkRange_join (by decide) (by decide) step_ok_6_9 (checkRange_join (by decide) (by decide) step_ok_6_10 (checkRange_join (by decide) (by decide) step_ok_6_11 step_ok_6_12))))))))))))

private theorem step_ok_7_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_7_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_7 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 7 bank7_6_16 bank8_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_7_0 (checkRange_join (by decide) (by decide) step_ok_7_1 (checkRange_join (by decide) (by decide) step_ok_7_2 (checkRange_join (by decide) (by decide) step_ok_7_3 (checkRange_join (by decide) (by decide) step_ok_7_4 (checkRange_join (by decide) (by decide) step_ok_7_5 (checkRange_join (by decide) (by decide) step_ok_7_6 (checkRange_join (by decide) (by decide) step_ok_7_7 (checkRange_join (by decide) (by decide) step_ok_7_8 (checkRange_join (by decide) (by decide) step_ok_7_9 (checkRange_join (by decide) (by decide) step_ok_7_10 (checkRange_join (by decide) (by decide) step_ok_7_11 step_ok_7_12))))))))))))

private theorem step_ok_8_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_8_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_8 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 8 bank8_6_16 bank9_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_8_0 (checkRange_join (by decide) (by decide) step_ok_8_1 (checkRange_join (by decide) (by decide) step_ok_8_2 (checkRange_join (by decide) (by decide) step_ok_8_3 (checkRange_join (by decide) (by decide) step_ok_8_4 (checkRange_join (by decide) (by decide) step_ok_8_5 (checkRange_join (by decide) (by decide) step_ok_8_6 (checkRange_join (by decide) (by decide) step_ok_8_7 (checkRange_join (by decide) (by decide) step_ok_8_8 (checkRange_join (by decide) (by decide) step_ok_8_9 (checkRange_join (by decide) (by decide) step_ok_8_10 (checkRange_join (by decide) (by decide) step_ok_8_11 step_ok_8_12))))))))))))

private theorem step_ok_9_0 : checkRange 0 225 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_1 : checkRange 225 236 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_2 : checkRange 236 252 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_3 : checkRange 252 278 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_4 : checkRange 278 308 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_5 : checkRange 308 345 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_6 : checkRange 345 351 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_7 : checkRange 351 374 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_8 : checkRange 374 396 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_9 : checkRange 396 414 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_10 : checkRange 414 431 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_11 : checkRange 431 454 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_9_12 : checkRange 454 462 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_9 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 9 bank9_6_16 bank10_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_9_0 (checkRange_join (by decide) (by decide) step_ok_9_1 (checkRange_join (by decide) (by decide) step_ok_9_2 (checkRange_join (by decide) (by decide) step_ok_9_3 (checkRange_join (by decide) (by decide) step_ok_9_4 (checkRange_join (by decide) (by decide) step_ok_9_5 (checkRange_join (by decide) (by decide) step_ok_9_6 (checkRange_join (by decide) (by decide) step_ok_9_7 (checkRange_join (by decide) (by decide) step_ok_9_8 (checkRange_join (by decide) (by decide) step_ok_9_9 (checkRange_join (by decide) (by decide) step_ok_9_10 (checkRange_join (by decide) (by decide) step_ok_9_11 step_ok_9_12))))))))))))

private theorem step_ok_10_0 : checkRange 0 227 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_1 : checkRange 227 242 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_2 : checkRange 242 271 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_3 : checkRange 271 290 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_4 : checkRange 290 341 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_5 : checkRange 341 349 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_6 : checkRange 349 366 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_7 : checkRange 366 394 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_8 : checkRange 394 415 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_9 : checkRange 415 440 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_10 : checkRange 440 461 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_ok_10_11 : checkRange 461 462 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true := by
  rw [← Fast.quickStep_eq]
  decide +kernel
private theorem step_block_10 : checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask 10 bank10_6_16 bank11_6_16) = true :=
  (checkRange_join (by decide) (by decide) step_ok_10_0 (checkRange_join (by decide) (by decide) step_ok_10_1 (checkRange_join (by decide) (by decide) step_ok_10_2 (checkRange_join (by decide) (by decide) step_ok_10_3 (checkRange_join (by decide) (by decide) step_ok_10_4 (checkRange_join (by decide) (by decide) step_ok_10_5 (checkRange_join (by decide) (by decide) step_ok_10_6 (checkRange_join (by decide) (by decide) step_ok_10_7 (checkRange_join (by decide) (by decide) step_ok_10_8 (checkRange_join (by decide) (by decide) step_ok_10_9 (checkRange_join (by decide) (by decide) step_ok_10_10 step_ok_10_11)))))))))))

theorem step_ok_all (j : ℕ) (hj : j < 11) :
    checkRange 0 462 (checkStepAt eBank6_16 panelOnes panelMask j
      (bankAt6_16 j) (bankAt6_16 (j + 1))) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact step_block_0
  · exact step_block_1
  · exact step_block_2
  · exact step_block_3
  · exact step_block_4
  · exact step_block_5
  · exact step_block_6
  · exact step_block_7
  · exact step_block_8
  · exact step_block_9
  · exact step_block_10
  · omega

private theorem guard_ok_0 : checkRange 0 116 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel
private theorem guard_ok_1 : checkRange 116 232 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel
private theorem guard_ok_2 : checkRange 232 348 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel
private theorem guard_ok_3 : checkRange 348 462 (checkGuardAt gBank6_16 bank11_6_16) = true := by decide +kernel

theorem guard_ok : checkRange 0 462 (checkGuardAt gBank6_16 bank11_6_16) = true :=
  (checkRange_join (by decide) (by decide) guard_ok_0 (checkRange_join (by decide) (by decide) guard_ok_1 (checkRange_join (by decide) (by decide) guard_ok_2 guard_ok_3)))

/-! ### Symbolic Bridge from Split Kernel Checks to `Receipt 6 V6_16 O6_16 G6_16` and `CellTableC 0 5` -/
open scoped Classical
noncomputable section

theorem mem_genStates6 {s : Mix.State} (hc : Mix.count s ≤ 6) : s ∈ genStates6 := by
  rcases s with ⟨k, x, y, h, w⟩
  simp only [Mix.count] at hc
  change k + x + y + h + w ≤ 6 at hc
  simp only [genStates6, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, by omega, x, by omega, y, by omega, h, by omega, w, by omega, rfl⟩

theorem rank_state_inv {s : Mix.State} (hc : Mix.count s ≤ 6) :
    Mix.rank 6 s < 462 ∧ stateByRank6.get (Mix.rank 6 s) = s := by
  have h := checkRankInv6_ok
  unfold checkRankInv6 at h
  rw [List.all_eq_true] at h
  have hs := h s (mem_genStates6 hc)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using hs

theorem v6_16_eq_lane {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported 6 j s)
    {r : ℕ} (hr : r ≤ 48) :
    V6_16 j s r = (readBankLane (bankAt6_16 j) s r : ℚ) := by
  unfold V6_16 vNat6_16
  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs
  simp [hj, hsb, hr]

theorem bank_wellFormed {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported 6 j s) :
    ((bankAt6_16 j).get (Mix.rank 6 s)).1 < R144 ∧
    (∀ r < 48, readBankLane (bankAt6_16 j) s (r + 1) ≤
      readBankLane (bankAt6_16 j) s r) ∧
    (∀ k < 72, _root_.Alias29.Radix.unpack R144
      ((bankAt6_16 j).get (Mix.rank 6 s)).2 k =
      readBankLane (bankAt6_16 j) s (if k < 4 then 0 else min 48 (k - 3))) := by
  obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))
  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs
  have h := checkRange_zero (wf_ok_all j hj) hrlt
  unfold checkWellFormedAt at h
  dsimp only at h
  rw [hsinv, if_pos hsb] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro k hk
  rw [← fieldAt_eq 144]
  exact h.2 k hk

theorem readBankLane_le_zero (b : PairBank) (s : Mix.State)
    (hanti : ∀ r < 48, readBankLane b s (r + 1) ≤ readBankLane b s r) :
    ∀ r ≤ 48, readBankLane b s r ≤ (b.get (Mix.rank 6 s)).1 := by
  have h0 : readBankLane b s 0 = (b.get (Mix.rank 6 s)).1 := by simp [readBankLane, pairLane]
  intro r hr
  rw [← h0]
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (hanti r (by omega)).trans (ih (by omega))

theorem rep144_eq_encode (n : ℕ) :
    rep144 n = _root_.Alias29.Radix.encode R144 n (fun _ => 1) := by
  have e : (R144 - 1) * _root_.Alias29.Radix.encode R144 n (fun _ => 1) + 1 = R144 ^ n := by
    induction n with
    | zero => simp [_root_.Alias29.Radix.encode]
    | succ n ih =>
        unfold _root_.Alias29.Radix.encode at *
        rw [sum_range_succ, mul_add, one_mul, pow_succ, add_right_comm, ih]
        have h1 : 1 ≤ R144 := by unfold R144; decide
        calc R144 ^ n + (R144 - 1) * R144 ^ n
            = ((R144 - 1) + 1) * R144 ^ n := by ring
          _ = R144 * R144 ^ n := by rw [Nat.sub_add_cancel h1]
          _ = R144 ^ n * R144 := by ring
  unfold rep144
  have hpos : 0 < R144 - 1 := by unfold R144; decide
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hpos]

theorem unpack_mul_panelOnes (x i : ℕ) (hx : x < R144) (hi : i < 48) :
    _root_.Alias29.Radix.unpack R144 (x * panelOnes) i = x := by
  unfold panelOnes
  rw [rep144_eq_encode]
  have he : x * _root_.Alias29.Radix.encode R144 48 (fun _ => 1) =
      _root_.Alias29.Radix.encode R144 48 (fun _ => x) := by
    unfold _root_.Alias29.Radix.encode
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact _root_.Alias29.Radix.extract R144 (by unfold R144; decide) 48
    (fun _ => x) (fun _ _ => hx) i hi

theorem panelMask_eq_mod (x : ℕ) : x &&& panelMask = x % (R144 ^ 48) := by
  unfold panelMask
  have hp : 2 ^ (144 * 48) = R144 ^ 48 := by unfold R144; rw [← pow_mul]
  rw [Nat.and_two_pow_sub_one_eq_mod, hp]

theorem unpack_shift_mask (pad offset i : ℕ) (hi : i < 48) :
    _root_.Alias29.Radix.unpack R144 ((pad >>> (144 * offset)) &&& panelMask) i =
      _root_.Alias29.Radix.unpack R144 pad (offset + i) := by
  rw [panelMask_eq_mod, _root_.Alias29.Radix.clipEntry R144 _ 48 i hi]
  exact _root_.Alias29.Radix.shiftEntry 144 pad i offset

theorem pad_idx_eq_cl (offset i : ℕ) :
    (if offset + i < 4 then 0 else min 48 (offset + i - 3)) =
      cl (i + 1) ((offset : ℤ) - 4) := by
  unfold cl
  rw [if_neg (Nat.succ_ne_zero i)]
  by_cases h : offset + i < 4
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem unpack_add_bounded {t₁ p₁ t₂ p₂ : ℕ} {f₁ f₂ : ℕ → ℕ}
    (h₁ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₁ i = f₁ i ∧ f₁ i ≤ t₁)
    (h₂ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₂ i = f₂ i ∧ f₂ i ≤ t₂)
    (hlt : t₁ + t₂ < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (p₁ + p₂) i = f₁ i + f₂ i ∧
      f₁ i + f₂ i ≤ t₁ + t₂ := by
  intro i hi
  refine ⟨?_, Nat.add_le_add (h₁ i hi).2 (h₂ i hi).2⟩
  rw [_root_.Alias29.Radix.addAt R144 p₁ p₂ i]
  · rw [(h₁ i hi).1, (h₂ i hi).1]
  · intro j hj
    have hj48 : j < 48 := lt_of_le_of_lt hj hi
    rw [(h₁ j hj48).1, (h₂ j hj48).1]
    exact lt_of_le_of_lt (Nat.add_le_add (h₁ j hj48).2 (h₂ j hj48).2) hlt

theorem unpack_scale_bounded (c : ℕ) {t p : ℕ} {f : ℕ → ℕ}
    (h : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p i = f i ∧ f i ≤ t)
    (hlt : c * t < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (c * p) i = c * f i ∧
      c * f i ≤ c * t := by
  intro i hi
  refine ⟨?_, Nat.mul_le_mul_left c (h i hi).2⟩
  rw [_root_.Alias29.Radix.scaleAt R144 c p i]
  · rw [(h i hi).1]
  · intro j hj
    have hj48 : j < 48 := lt_of_le_of_lt hj hi
    rw [(h j hj48).1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (h j hj48).2) hlt

theorem unpack_const_bounded (c : ℕ) (hlt : c < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (c * panelOnes) i = c ∧ c ≤ c :=
  fun i hi => ⟨unpack_mul_panelOnes c i hlt hi, le_rfl⟩

theorem sum_edgeShiftSum (shifts : List (ℕ × ℕ))
    (h : ∀ p ∈ shifts, p.1 < 20) (g : ℕ → ℕ) :
    (∑ ν ∈ range 20, edgeShiftSum shifts ν * g ν) =
      (shifts.map fun p => p.2 * g p.1).sum := by
  induction shifts with
  | nil => simp [edgeShiftSum]
  | cons p rest ih =>
      have hs : p.1 ∈ range 20 := mem_range.mpr (h p (List.mem_cons.mpr (Or.inl rfl)))
      have hrest : ∀ q ∈ rest, q.1 < 20 := fun q hq => h q (List.mem_cons.mpr (Or.inr hq))
      simp only [edgeShiftSum, add_mul, sum_add_distrib, ite_mul, zero_mul,
        ih hrest, List.map_cons, List.sum_cons]
      congr 1
      rw [← sum_erase_add _ _ hs]
      have hz : ∑ x ∈ (range 20).erase p.1, (if p.1 = x then p.2 * g x else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hne : p.1 ≠ x := (mem_erase.mp hx).1.symm
        rw [if_neg hne]
      rw [hz, zero_add, if_pos rfl]

def shiftsLaneSum (b : PairBank) (ns : Mix.State) (r shift : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
      p.2 * readBankLane b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) +
        shiftsLaneSum b ns r shift rest

theorem shiftsLaneSum_eq_map (b : PairBank) (ns : Mix.State) (r shift : ℕ)
    (shifts : List (ℕ × ℕ)) :
    shiftsLaneSum b ns r shift shifts =
      (shifts.map fun p => p.2 * readBankLane b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ)))).sum := by
  induction shifts with
  | nil => rfl
  | cons p rest ih => simp only [shiftsLaneSum, List.map_cons, List.sum_cons, ih]

theorem shiftsLaneSum_zero (b : PairBank) (ns : Mix.State) (shift : ℕ)
    (shifts : List (ℕ × ℕ)) :
    shiftsLaneSum b ns 0 shift shifts =
      (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2
        panelMask shift shifts).1 := by
  have h0 : readBankLane b ns 0 = (b.get (Mix.rank 6 ns)).1 := by simp [readBankLane, pairLane]
  induction shifts with
  | nil => rfl
  | cons p rest ih => simp only [shiftsLaneSum, shiftsAcc, cl_zero, h0, ih]

theorem shiftsAcc_unpack (b : PairBank) (ns : Mix.State)
    (hanti : ∀ r ≤ 48, readBankLane b ns r ≤ (b.get (Mix.rank 6 ns)).1)
    (hpad : ∀ k < 72, _root_.Alias29.Radix.unpack R144 (b.get (Mix.rank 6 ns)).2 k =
      readBankLane b ns (if k < 4 then 0 else min 48 (k - 3)))
    (shift : ℕ) (hshift : shift ≤ 4) (shifts : List (ℕ × ℕ))
    (hidx : ∀ p ∈ shifts, p.1 < 20)
    (htop : (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2
      panelMask shift shifts).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2
          panelMask shift shifts).2 i =
        shiftsLaneSum b ns (i + 1) shift shifts ∧
      shiftsLaneSum b ns (i + 1) shift shifts ≤
        (shiftsAcc (b.get (Mix.rank 6 ns)).1 (b.get (Mix.rank 6 ns)).2
          panelMask shift shifts).1 := by
  induction shifts with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [shiftsAcc, shiftsLaneSum]
  | cons p rest ih =>
      simp only [shiftsAcc, shiftsLaneSum] at htop ⊢
      have hp20 : p.1 < 20 := hidx p (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ q ∈ rest, q.1 < 20 := fun q hq => hidx q (List.mem_cons.mpr (Or.inr hq))
      have hhead :
          ∀ i < 48,
            _root_.Alias29.Radix.unpack R144
              (((b.get (Mix.rank 6 ns)).2 >>> (144 * (p.1 + shift))) &&& panelMask) i =
              readBankLane b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ∧
            readBankLane b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ≤
              (b.get (Mix.rank 6 ns)).1 := by
        intro i hi
        refine ⟨?_, hanti _ (cl_le _ _)⟩
        rw [unpack_shift_mask _ (p.1 + shift) i hi, hpad (p.1 + shift + i) (by omega),
          pad_idx_eq_cl (p.1 + shift) i]
        have hz : (((p.1 + shift : ℕ) : ℤ) - 4) = ((p.1 : ℤ) + 1) - 5 + (shift : ℤ) := by
          push_cast; ring
        rw [hz]
      exact unpack_add_bounded
        (unpack_scale_bounded p.2 hhead (by omega))
        (ih hrest (by omega)) htop

def edgesLaneSum (b : PairBank) (s : Mix.State) (m older r shift : ℕ) :
    List CompactEdge → ℕ
  | [] => 0
  | e :: rest =>
      let ns := nextState6 s m older e
      (e.flatW * readBankLane b ns 0 + shiftsLaneSum b ns r shift e.shifts) +
        edgesLaneSum b s m older r shift rest

theorem edgesLaneSum_zero (b : PairBank) (s : Mix.State) (m older shift : ℕ)
    (es : List CompactEdge) :
    edgesLaneSum b s m older 0 shift es =
      (edgesAcc b panelOnes panelMask s.k s.x s.y m older shift es).1 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      have h0 : readBankLane b (nextState6 s m older e) 0 =
          (b.get (Mix.rank 6 (nextState6 s m older e))).1 := by simp [readBankLane, pairLane]
      have hns : nextStateKXY s.k s.x s.y m older e = nextState6 s m older e := rfl
      simp only [edgesLaneSum, edgesAcc, canonNat_eq, hns, h0, shiftsLaneSum_zero, ih]

theorem edgesAcc_unpack {j : ℕ} (hj : j < 11) (s : Mix.State) (m older shift : ℕ)
    (hshift : shift ≤ 4) (es : List CompactEdge)
    (hes : ∀ e ∈ es, Supported 6 (j + 1) (nextState6 s m older e) ∧
      ∀ p ∈ e.shifts, p.1 < 20)
    (htop : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
      s.k s.x s.y m older shift es).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
          s.k s.x s.y m older shift es).2 i =
        edgesLaneSum (bankAt6_16 (j + 1)) s m older (i + 1) shift es ∧
      edgesLaneSum (bankAt6_16 (j + 1)) s m older (i + 1) shift es ≤
        (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
          s.k s.x s.y m older shift es).1 := by
  induction es with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [edgesAcc, edgesLaneSum]
  | cons e rest ih =>
      have hns : nextStateKXY s.k s.x s.y m older e = nextState6 s m older e := rfl
      simp only [edgesAcc, edgesLaneSum, canonNat_eq, hns] at htop ⊢
      have he := hes e (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun e' he' => hes e' (List.mem_cons.mpr (Or.inr he'))
      have wf := bank_wellFormed (by omega : j + 1 ≤ 11) he.1
      have h0 : readBankLane (bankAt6_16 (j + 1)) (nextState6 s m older e) 0 =
          ((bankAt6_16 (j + 1)).get (Mix.rank 6 (nextState6 s m older e))).1 := by
        simp [readBankLane, pairLane]
      rw [h0]
      exact unpack_add_bounded
        (unpack_add_bounded
          (unpack_const_bounded _ (by omega))
          (shiftsAcc_unpack _ _ (readBankLane_le_zero _ _ wf.2.1) wf.2.2 shift hshift e.shifts he.2 (by omega))
          (by omega))
        (ih hrest (by omega)) htop

def termsLaneSum (eBank : EdgeBank) (b : PairBank)
    (sh : ℕ) (s : Mix.State) (r : ℕ) : List RawTerm → ℕ
  | [] => 0
  | tm :: rest =>
      tm.2.2.2.2 * edgesLaneSum b s tm.1 tm.2.2.1 r tm.2.2.2.1
        (eBank.get (groupIdx6 sh tm.2.1 s.k tm.1)) +
      termsLaneSum eBank b sh s r rest

theorem termsLaneSum_zero (eBank : EdgeBank) (b : PairBank)
    (sh : ℕ) (s : Mix.State) (tms : List RawTerm) :
    termsLaneSum eBank b sh s 0 tms =
      (termsAcc eBank b panelOnes panelMask sh s tms).1 := by
  induction tms with
  | nil => rfl
  | cons tm rest ih => simp only [termsLaneSum, termsAcc, canonNat_eq, edgesLaneSum_zero, ih]

theorem termsAcc_unpack {j : ℕ} (hj : j < 11) (sh : ℕ) (s : Mix.State)
    (tms : List RawTerm)
    (htms : ∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1),
        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20)
    (htop : (termsAcc eBank6_16 (bankAt6_16 (j + 1))
      panelOnes panelMask sh s tms).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (termsAcc eBank6_16 (bankAt6_16 (j + 1))
          panelOnes panelMask sh s tms).2 i =
        termsLaneSum eBank6_16 (bankAt6_16 (j + 1)) sh s (i + 1) tms ∧
      termsLaneSum eBank6_16 (bankAt6_16 (j + 1)) sh s (i + 1) tms ≤
        (termsAcc eBank6_16 (bankAt6_16 (j + 1))
          panelOnes panelMask sh s tms).1 := by
  induction tms with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [termsAcc, termsLaneSum]
  | cons tm rest ih =>
      simp only [termsAcc, termsLaneSum, canonNat_eq] at htop ⊢
      have htm := htms tm (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun tm' h' => htms tm' (List.mem_cons.mpr (Or.inr h'))
      have hprod_lt : tm.2.2.2.2 * (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
          s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
          (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 < R144 :=
        lt_of_le_of_lt (Nat.le_add_right _ _) htop
      have hr_lt : (termsAcc eBank6_16 (bankAt6_16 (j + 1))
          panelOnes panelMask sh s rest).1 < R144 :=
        lt_of_le_of_lt (Nat.le_add_left _ _) htop
      rcases Nat.eq_zero_or_pos tm.2.2.2.2 with hz | hpos
      · simp only [hz, Nat.zero_mul, Nat.zero_add] at htop ⊢
        exact ih hrest htop
      · have hc_le : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 ≤
          tm.2.2.2.2 * (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 := by
          have hm := Nat.mul_le_mul_right
            (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
              s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
              (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1
            (show 1 ≤ tm.2.2.2.2 from hpos)
          rwa [Nat.one_mul] at hm
        have hc_lt : (edgesAcc (bankAt6_16 (j + 1)) panelOnes panelMask
            s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
            (eBank6_16.get (groupIdx6 sh tm.2.1 s.k tm.1))).1 < R144 :=
          lt_of_le_of_lt hc_le hprod_lt
        exact unpack_add_bounded
          (unpack_scale_bounded tm.2.2.2.2
            (edgesAcc_unpack hj s tm.1 tm.2.2.1 tm.2.2.2.1 htm.1 _ htm.2 hc_lt) hprod_lt)
          (ih hrest hr_lt) htop

theorem stepSum_eq_nat {j : ℕ} (hj : j < 11) {s : Mix.State}
    {r : ℕ} (hr : r ≤ 48)
    (htms : ∀ tm ∈ (rawOffers6_16 j s).2, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),
        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20) :
    stepSum V6_16 (j + 1) r (O6_16.payment j s) (O6_16.items j s) =
      (((rawOffers6_16 j s).1 +
        termsLaneSum eBank6_16 (bankAt6_16 (j + 1))
          (shapeOf6_16 j) s r (rawOffers6_16 j s).2 : ℕ) : ℚ) := by
  unfold stepSum O6_16
  dsimp only
  push_cast
  congr 1
  have hterms : ∀ tms : List RawTerm,
      (∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧
        ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),
          Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧
          ∀ p ∈ e.shifts, p.1 < 20) →
      ((tms.map (mkItem6_16 (shapeOf6_16 j) s)).map (Item.value V6_16 (j + 1) r)).sum =
        (termsLaneSum eBank6_16 (bankAt6_16 (j + 1))
          (shapeOf6_16 j) s r tms : ℚ) := by
    intro tms hsub
    induction tms with
    | nil => simp [termsLaneSum]
    | cons tm rest ih =>
        have htm := hsub tm (List.mem_cons.mpr (Or.inl rfl))
        have hrest := fun tm' h' => hsub tm' (List.mem_cons.mpr (Or.inr h'))
        simp only [List.map_cons, List.sum_cons, termsLaneSum, ih hrest,
          Nat.cast_add, Nat.cast_mul]
        congr 1
        unfold Item.value mkItem6_16 rankGroup6_16
        dsimp only
        congr 1
        have hedges : ∀ es : List CompactEdge,
            (∀ e ∈ es, Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧
              ∀ p ∈ e.shifts, p.1 < 20) →
            ((es.map fun e => (nextState6 s tm.1 tm.2.2.1 e, edgeVec e)).map
              fun p => laneMix V6_16 (j + 1) p.1 r tm.2.2.2.1 p.2).sum =
              (edgesLaneSum (bankAt6_16 (j + 1)) s tm.1 tm.2.2.1 r tm.2.2.2.1 es : ℚ) := by
          intro es hesub
          induction es with
          | nil => simp [edgesLaneSum]
          | cons e erest ihe =>
              have he := hesub e (List.mem_cons.mpr (Or.inl rfl))
              have herest := fun e' h' => hesub e' (List.mem_cons.mpr (Or.inr h'))
              simp only [List.map_cons, List.sum_cons, edgesLaneSum, ihe herest, Nat.cast_add]
              congr 1
              unfold laneMix
              rw [v6_16_eq_lane (by omega) he.1 (by omega : 0 ≤ 48)]
              have hcl : ∀ ν ∈ range 20,
                  edgeVec e (ν + 1) * V6_16 (j + 1) (nextState6 s tm.1 tm.2.2.1 e)
                    (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) =
                  ((edgeShiftSum e.shifts ν *
                    readBankLane (bankAt6_16 (j + 1)) (nextState6 s tm.1 tm.2.2.1 e)
                      (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) : ℕ) : ℚ) := by
                intro ν _
                rw [v6_16_eq_lane (by omega) he.1 (cl_le _ _)]
                simp [edgeVec]
              rw [sum_congr rfl hcl, ← Nat.cast_sum, sum_edgeShiftSum e.shifts he.2,
                ← shiftsLaneSum_eq_map]
              simp [edgeVec]
        exact hedges _ htm.2
  exact hterms _ htms

theorem step_checked {j : ℕ} (hj : j < 11) {s : Mix.State} (hs : Supported 6 j s) :
    (∀ tm ∈ (rawOffers6_16 j s).2, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank6_16.get (groupIdx6 (shapeOf6_16 j) tm.2.1 s.k tm.1),
        Supported 6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20) ∧
    (let ap := stepAcc6_16 eBank6_16 panelOnes panelMask j
      (bankAt6_16 (j + 1)) s
     ap.1 < R144 ∧ ap.1 ≤ 2 ^ 68 * readBankLane (bankAt6_16 j) s 0 ∧
     ∀ i < 48, _root_.Alias29.Radix.unpack R144 ap.2 i ≤
       2 ^ 68 * readBankLane (bankAt6_16 j) s (i + 1)) := by
  obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))
  have hsb : supportedB6 j s = true := (supportedB6_iff j s).mpr hs
  have h := checkRange_zero (step_ok_all j hj) hrlt
  unfold checkStepAt at h
  dsimp only at h
  rw [hsinv, if_pos hsb] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨?_, h.1.1.2, h.1.2, ?_⟩
  · intro tm htm
    have ht := h.1.1.1 tm htm
    refine ⟨ht.1, ?_⟩
    intro e he
    have hee := ht.2 e he
    exact ⟨(supportedB6_iff _ _).mp hee.1, hee.2⟩
  · intro i hi
    rw [← fieldAt_eq 144]
    exact h.2 i hi

/-- Complete `Receipt` instance for Product cell `(q, u) = (6, 16)`. -/
theorem receipt6_16 : Receipt 6 V6_16 O6_16 G6_16 where
  nz := by
    intro j _ s _ r _
    unfold V6_16
    exact Nat.cast_nonneg _
  anti := by
    intro j hj s hs r hr
    rw [v6_16_eq_lane hj hs (by omega), v6_16_eq_lane hj hs (by omega)]
    exact Nat.cast_le.mpr ((bank_wellFormed hj hs).2.1 r hr)
  wt := by
    intro j hj s hs it hit
    have hchk := (step_checked hj hs).1
    unfold O6_16 at hit
    dsimp only at hit
    rw [List.mem_map] at hit
    rcases hit with ⟨tm, htm, rfl⟩
    refine ⟨Nat.cast_nonneg _, ?_⟩
    intro p hp
    unfold mkItem6_16 rankGroup6_16 at hp
    dsimp only at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨e, he, rfl⟩
    exact ⟨((hchk tm htm).2 e he).1, edgeVec_nonneg e⟩
  step := by
    intro j hj s hs r hr
    obtain ⟨htms, hlt, h0, hpos⟩ := step_checked hj hs
    unfold StepHolds
    rw [stepSum_eq_nat hj hr htms, v6_16_eq_lane (by omega) hs hr]
    have hcast : (2 : ℚ) ^ 68 * (readBankLane (bankAt6_16 j) s r : ℚ) =
        ((2 ^ 68 * readBankLane (bankAt6_16 j) s r : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    apply Nat.cast_le.mpr
    cases r with
    | zero =>
        rw [termsLaneSum_zero]
        exact h0
    | succ i =>
        have hi : i < 48 := by omega
        have hlt' : (rawOffers6_16 j s).1 +
            (termsAcc eBank6_16 (bankAt6_16 (j + 1))
              panelOnes panelMask (shapeOf6_16 j) s (rawOffers6_16 j s).2).1 < R144 := hlt
        have hunp :=
          unpack_add_bounded
            (unpack_const_bounded (rawOffers6_16 j s).1 (by omega))
            (termsAcc_unpack hj (shapeOf6_16 j) s (rawOffers6_16 j s).2 htms (by omega))
            hlt' i hi
        have h1 : _root_.Alias29.Radix.unpack R144
            (stepAcc6_16 eBank6_16 panelOnes panelMask j
              (bankAt6_16 (j + 1)) s).2 i =
            (rawOffers6_16 j s).1 +
              termsLaneSum eBank6_16 (bankAt6_16 (j + 1))
                (shapeOf6_16 j) s (i + 1) (rawOffers6_16 j s).2 := hunp.1
        rw [← h1]
        exact hpos i hi
  last := by
    intro s hs r hr
    obtain ⟨hrlt, hsinv⟩ := rank_state_inv (hs.count_le.trans (by decide))
    have hsb : supportedB6 11 s = true := (supportedB6_iff 11 s).mpr hs
    have h := checkRange_zero guard_ok hrlt
    unfold checkGuardAt at h
    dsimp only at h
    rw [hsinv, if_pos hsb] at h
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have hr49 : r < 49 := by omega
    have hle := h r hr49
    unfold G6_16 guardNum6
    rw [v6_16_eq_lane (by decide) hs hr]
    have hden : (0 : ℚ) < (guardDen6 s : ℚ) := by
      unfold guardDen6
      exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    rw [div_le_iff₀ hden, ← Nat.cast_mul]
    exact Nat.cast_le.mpr hle

/-- Concrete `Reentry.CellTableC 0 5` for Product cell `(q, u) = (6, 16)` (`k = 0, i = 5`),
    parameterized by the open physical model carriers `(C, ν, Z, hZ, Cst)`. -/
def cellTable6_16Of {C : Type} [Fintype C]
    (ν : Fin 6 → Short2755.Primary.RateAudit.Law C)
    (Z : Fin 6 → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)
    (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=
  cellTable6_16OfReceipt receipt6_16 ν Z hZ Cst

/-- Concrete `Reentry.CellTableC 0 5` for Product cell `(q, u) = (6, 16)` (`k = 0, i = 5`),
    with concrete carriers `(ι := Fin 6, C := C6_16, ν := ν6_16, Z := Z6_16, hZ := hZ_6_16)`
    and open physical remaining-play cost page `Cst : Reentry.PPage`. -/
def cellTable6_16 (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=
  cellTable6_16FromReceipt receipt6_16 Cst

#print axioms wf_ok_all
#print axioms step_ok_all
#print axioms guard_ok
#print axioms gBank6_16_eq
#print axioms eBank6_16_eq
#print axioms receipt6_16
#print axioms cellTable6_16Of
#print axioms cellTable6_16
end
end Uniform2754.ChainDetailed.Product.Cell6_16.Closed
