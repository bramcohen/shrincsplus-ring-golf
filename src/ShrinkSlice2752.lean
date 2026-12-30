import ShrinkWellFormed2752
import Uniform2752FinalPProductCell12_16Defs

/-! Shrink2752.md, One installed StepG slice. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.Shrink
open Uniform2754.ChainDetailed.Product.CellCommon
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem quickRange (q : ℕ) (states : NatBank) (j : ℕ) (bank : PairBank) (a b : ℕ)
    (h : checkRange a b (quickWellFormedAt q states j bank) = true) :
    checkRange a b (checkWellFormedAt q states j bank) = true := by
  simp only [checkRange,List.all_eq_true] at h ⊢
  exact fun d hd => quickWellFormedAt_sound _ _ _ _ _ (h d hd)

set_option profiler.threshold 1
set_option profiler true in
theorem quick11 :
    checkRange 0 100 (quickWellFormedAt 12 stateBankCell 11 bank11_12_16) = true := by
  decide +kernel

set_option profiler true in
theorem control11 :
    checkRange 0 100 (checkWellFormedAt 12 stateBankCell 11 bank11_12_16) = true := by
  decide +kernel

theorem slice11 :
    checkRange 0 100 (checkWellFormedAt 12 stateBankCell 11 bank11_12_16) = true :=
  quickRange _ _ _ _ _ _ quick11

#print axioms quickRange
#print axioms quick11
#print axioms control11
#print axioms slice11
end Uniform2754.ChainDetailed.Product.Cell12_16.Shrink
