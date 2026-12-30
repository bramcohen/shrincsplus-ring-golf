import ShrinkWellFormed2752
import ShrinkGuardNine2752

/-! Shrink2752.md, Full StepG probe. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
set_option autoImplicit false

theorem unpackRange (q : ℕ) (states : NatBank) (j : ℕ) (b : PairBank) (n : ℕ)
    (h : checkRange 0 n (quickWellFormedAt q states j b) = true) :
    checkRange 0 n (checkWellFormedAt q states j b) = true :=
  checkRange_of_forall fun i hi =>
    quickWellFormedAt_sound q states j b i (checkRange_zero h hi)

#print axioms unpackRange
end Uniform2754.ChainDetailed.Product.CellCommon
