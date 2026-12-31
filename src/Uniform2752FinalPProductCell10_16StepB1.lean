import Uniform2752FinalPProductCell10_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell10_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
abbrev cLeaf_3 : ℕ → ℕ × ℕ := contractLeaf 10 16 9 7 3 stateBankCell sharedEBank panelOnes panelMask bank4_10_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_3 : PairBank := eval% PairBank.build cLeaf_3 15 0 1
abbrev cN_3 (i : ℕ) : PairBank := cBank_3.nav 7 i
abbrev cE_3 (i : ℕ) : PairBank := PairBank.build cLeaf_3 8 i 128
theorem cSub_eq_3_0 : cN_3 0 = cE_3 0 := by decide +kernel
theorem cSub_eq_3_1 : cN_3 1 = cE_3 1 := by decide +kernel
theorem cSub_eq_3_2 : cN_3 2 = cE_3 2 := by decide +kernel
theorem cSub_eq_3_3 : cN_3 3 = cE_3 3 := by decide +kernel
theorem cSub_eq_3_4 : cN_3 4 = cE_3 4 := by decide +kernel
theorem cSub_eq_3_5 : cN_3 5 = cE_3 5 := by decide +kernel
theorem cSub_eq_3_6 : cN_3 6 = cE_3 6 := by decide +kernel
theorem cSub_eq_3_7 : cN_3 7 = cE_3 7 := by decide +kernel
theorem cSub_eq_3_8 : cN_3 8 = cE_3 8 := by decide +kernel
theorem cSub_eq_3_9 : cN_3 9 = cE_3 9 := by decide +kernel
theorem cSub_eq_3_10 : cN_3 10 = cE_3 10 := by decide +kernel
theorem cSub_eq_3_11 : cN_3 11 = cE_3 11 := by decide +kernel
theorem cSub_eq_3_12 : cN_3 12 = cE_3 12 := by decide +kernel
theorem cSub_eq_3_13 : cN_3 13 = cE_3 13 := by decide +kernel
theorem cSub_eq_3_14 : cN_3 14 = cE_3 14 := by decide +kernel
theorem cSub_eq_3_15 : cN_3 15 = cE_3 15 := by decide +kernel
theorem cSub_eq_3_16 : cN_3 16 = cE_3 16 := by decide +kernel
theorem cSub_eq_3_17 : cN_3 17 = cE_3 17 := by decide +kernel
theorem cSub_eq_3_18 : cN_3 18 = cE_3 18 := by decide +kernel
theorem cSub_eq_3_19 : cN_3 19 = cE_3 19 := by decide +kernel
theorem cSub_eq_3_20 : cN_3 20 = cE_3 20 := by decide +kernel
theorem cSub_eq_3_21 : cN_3 21 = cE_3 21 := by decide +kernel
theorem cSub_eq_3_22 : cN_3 22 = cE_3 22 := by decide +kernel
theorem cSub_eq_3_23 : cN_3 23 = cE_3 23 := by decide +kernel
theorem cSub_eq_3_24 : cN_3 24 = cE_3 24 := by decide +kernel
theorem cSub_eq_3_25 : cN_3 25 = cE_3 25 := by decide +kernel
theorem cSub_eq_3_26 : cN_3 26 = cE_3 26 := by decide +kernel
theorem cSub_eq_3_27 : cN_3 27 = cE_3 27 := by decide +kernel
theorem cSub_eq_3_28 : cN_3 28 = cE_3 28 := by decide +kernel
theorem cSub_eq_3_29 : cN_3 29 = cE_3 29 := by decide +kernel
theorem cSub_eq_3_30 : cN_3 30 = cE_3 30 := by decide +kernel
theorem cSub_eq_3_31 : cN_3 31 = cE_3 31 := by decide +kernel
#print axioms cSub_eq_3_31
end Uniform2754.ChainDetailed.Product.Cell10_16
