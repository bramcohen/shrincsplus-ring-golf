import ShrinkGuardAt2752
import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductGBankQ12Defs

/-! Shrink2752.md, First guard slice. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.Shrink
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.GBankQ12
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem guardRange (q : ℕ) (states g : NatBank) (bank : PairBank) (a b : ℕ)
    (h : checkRange a b (packedGuardAt q states g bank) = true) :
    checkRange a b (checkGuardAt q states g bank) = true := by
  simp only [checkRange, List.all_eq_true] at h ⊢
  exact fun d hd => packed_sound q states g bank (a+d) (h d hd)

set_option profiler.threshold 1
set_option profiler true in
theorem guardFast :
    checkRange 0 32 (packedGuardAt 12 stateBankCell gBankQ12 bank11_12_16) = true := by
  decide +kernel

set_option profiler true in
theorem guardControl :
    checkRange 0 32 (checkGuardAt 12 stateBankCell gBankQ12 bank11_12_16) = true := by
  decide +kernel

theorem guardSlice :
    checkRange 0 32 (checkGuardAt 12 stateBankCell gBankQ12 bank11_12_16) = true :=
  guardRange _ _ _ _ _ _ guardFast

#print axioms guardRange
#print axioms guardFast
#print axioms guardControl
#print axioms guardSlice
end Uniform2754.ChainDetailed.Product.Cell12_16.Shrink
