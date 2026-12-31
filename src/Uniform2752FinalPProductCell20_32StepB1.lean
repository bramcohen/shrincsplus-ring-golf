import Uniform2752FinalPProductCell20_32Defs
import Uniform2752FinalPProductCellCompact
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell20_32
set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
abbrev cLeaf_3 : ℕ → ℕ × ℕ := contractLeaf 20 32 9 15 3 stateBankCell sharedEBank panelOnes panelMask bank4_20_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cBank_3 : PairBank := eval% PairBank.build cLeaf_3 15 0 1
abbrev cN_3 (i : ℕ) : PairBank := cBank_3.nav 8 i
abbrev cE_3 (i : ℕ) : PairBank := PairBank.build cLeaf_3 7 i 256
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
theorem cSub_eq_3_32 : cN_3 32 = cE_3 32 := by decide +kernel
theorem cSub_eq_3_33 : cN_3 33 = cE_3 33 := by decide +kernel
theorem cSub_eq_3_34 : cN_3 34 = cE_3 34 := by decide +kernel
theorem cSub_eq_3_35 : cN_3 35 = cE_3 35 := by decide +kernel
theorem cSub_eq_3_36 : cN_3 36 = cE_3 36 := by decide +kernel
theorem cSub_eq_3_37 : cN_3 37 = cE_3 37 := by decide +kernel
theorem cSub_eq_3_38 : cN_3 38 = cE_3 38 := by decide +kernel
theorem cSub_eq_3_39 : cN_3 39 = cE_3 39 := by decide +kernel
theorem cSub_eq_3_40 : cN_3 40 = cE_3 40 := by decide +kernel
theorem cSub_eq_3_41 : cN_3 41 = cE_3 41 := by decide +kernel
theorem cSub_eq_3_42 : cN_3 42 = cE_3 42 := by decide +kernel
theorem cSub_eq_3_43 : cN_3 43 = cE_3 43 := by decide +kernel
theorem cSub_eq_3_44 : cN_3 44 = cE_3 44 := by decide +kernel
theorem cSub_eq_3_45 : cN_3 45 = cE_3 45 := by decide +kernel
theorem cSub_eq_3_46 : cN_3 46 = cE_3 46 := by decide +kernel
theorem cSub_eq_3_47 : cN_3 47 = cE_3 47 := by decide +kernel
theorem cSub_eq_3_48 : cN_3 48 = cE_3 48 := by decide +kernel
theorem cSub_eq_3_49 : cN_3 49 = cE_3 49 := by decide +kernel
theorem cSub_eq_3_50 : cN_3 50 = cE_3 50 := by decide +kernel
theorem cSub_eq_3_51 : cN_3 51 = cE_3 51 := by decide +kernel
theorem cSub_eq_3_52 : cN_3 52 = cE_3 52 := by decide +kernel
theorem cSub_eq_3_53 : cN_3 53 = cE_3 53 := by decide +kernel
theorem cSub_eq_3_54 : cN_3 54 = cE_3 54 := by decide +kernel
theorem cSub_eq_3_55 : cN_3 55 = cE_3 55 := by decide +kernel
theorem cSub_eq_3_56 : cN_3 56 = cE_3 56 := by decide +kernel
theorem cSub_eq_3_57 : cN_3 57 = cE_3 57 := by decide +kernel
theorem cSub_eq_3_58 : cN_3 58 = cE_3 58 := by decide +kernel
theorem cSub_eq_3_59 : cN_3 59 = cE_3 59 := by decide +kernel
theorem cSub_eq_3_60 : cN_3 60 = cE_3 60 := by decide +kernel
theorem cSub_eq_3_61 : cN_3 61 = cE_3 61 := by decide +kernel
theorem cSub_eq_3_62 : cN_3 62 = cE_3 62 := by decide +kernel
theorem cSub_eq_3_63 : cN_3 63 = cE_3 63 := by decide +kernel
#print axioms cSub_eq_3_63
end Uniform2754.ChainDetailed.Product.Cell20_32
