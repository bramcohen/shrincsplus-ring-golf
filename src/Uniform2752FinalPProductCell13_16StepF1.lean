import Uniform2752FinalPProductCell13_16Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell13_16
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
abbrev cLeaf_10 : ℕ → ℕ × ℕ := contractLeaf 13 16 9 15 10 stateBankCell sharedEBank panelOnes panelMask bank11_13_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_10 : PairBank := eval% PairBank.build cLeaf_10 13 0 1
abbrev cN_10 (i : ℕ) : PairBank := cBank_10.nav 6 i
abbrev cE_10 (i : ℕ) : PairBank := PairBank.build cLeaf_10 7 i 64
theorem cSub_eq_10_0 : cN_10 0 = cE_10 0 := by decide +kernel
theorem cSub_eq_10_1 : cN_10 1 = cE_10 1 := by decide +kernel
theorem cSub_eq_10_2 : cN_10 2 = cE_10 2 := by decide +kernel
theorem cSub_eq_10_3 : cN_10 3 = cE_10 3 := by decide +kernel
theorem cSub_eq_10_4 : cN_10 4 = cE_10 4 := by decide +kernel
theorem cSub_eq_10_5 : cN_10 5 = cE_10 5 := by decide +kernel
theorem cSub_eq_10_6 : cN_10 6 = cE_10 6 := by decide +kernel
theorem cSub_eq_10_7 : cN_10 7 = cE_10 7 := by decide +kernel
theorem cSub_eq_10_8 : cN_10 8 = cE_10 8 := by decide +kernel
theorem cSub_eq_10_9 : cN_10 9 = cE_10 9 := by decide +kernel
theorem cSub_eq_10_10 : cN_10 10 = cE_10 10 := by decide +kernel
theorem cSub_eq_10_11 : cN_10 11 = cE_10 11 := by decide +kernel
theorem cSub_eq_10_12 : cN_10 12 = cE_10 12 := by decide +kernel
theorem cSub_eq_10_13 : cN_10 13 = cE_10 13 := by decide +kernel
theorem cSub_eq_10_14 : cN_10 14 = cE_10 14 := by decide +kernel
theorem cSub_eq_10_15 : cN_10 15 = cE_10 15 := by decide +kernel
theorem cSub_eq_10_16 : cN_10 16 = cE_10 16 := by decide +kernel
theorem cSub_eq_10_17 : cN_10 17 = cE_10 17 := by decide +kernel
theorem cSub_eq_10_18 : cN_10 18 = cE_10 18 := by decide +kernel
theorem cSub_eq_10_19 : cN_10 19 = cE_10 19 := by decide +kernel
theorem cSub_eq_10_20 : cN_10 20 = cE_10 20 := by decide +kernel
theorem cSub_eq_10_21 : cN_10 21 = cE_10 21 := by decide +kernel
theorem cSub_eq_10_22 : cN_10 22 = cE_10 22 := by decide +kernel
theorem cSub_eq_10_23 : cN_10 23 = cE_10 23 := by decide +kernel
theorem cSub_eq_10_24 : cN_10 24 = cE_10 24 := by decide +kernel
theorem cSub_eq_10_25 : cN_10 25 = cE_10 25 := by decide +kernel
theorem cSub_eq_10_26 : cN_10 26 = cE_10 26 := by decide +kernel
theorem cSub_eq_10_27 : cN_10 27 = cE_10 27 := by decide +kernel
theorem cSub_eq_10_28 : cN_10 28 = cE_10 28 := by decide +kernel
theorem cSub_eq_10_29 : cN_10 29 = cE_10 29 := by decide +kernel
theorem cSub_eq_10_30 : cN_10 30 = cE_10 30 := by decide +kernel
theorem cSub_eq_10_31 : cN_10 31 = cE_10 31 := by decide +kernel
#print axioms cSub_eq_10_31
end Uniform2754.ChainDetailed.Product.Cell13_16
