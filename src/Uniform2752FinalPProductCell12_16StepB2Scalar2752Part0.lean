import Uniform2752FinalPProductCell12_16StepB2Scalar2752Defs

/-! Shrink2752.md, A shared scalar alternative. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private theorem slice0 : checkRange 0 4 valid = true := by decide +kernel
private theorem slice4 : checkRange 4 8 valid = true := by decide +kernel
private theorem slice8 : checkRange 8 12 valid = true := by decide +kernel
private theorem slice12 : checkRange 12 16 valid = true := by decide +kernel
private theorem slice16 : checkRange 16 20 valid = true := by decide +kernel
private theorem slice20 : checkRange 20 24 valid = true := by decide +kernel
private theorem slice24 : checkRange 24 28 valid = true := by decide +kernel
private theorem slice28 : checkRange 28 32 valid = true := by decide +kernel
private theorem slice32 : checkRange 32 36 valid = true := by decide +kernel
private theorem slice36 : checkRange 36 40 valid = true := by decide +kernel
private theorem slice40 : checkRange 40 44 valid = true := by decide +kernel
private theorem slice44 : checkRange 44 48 valid = true := by decide +kernel
private theorem slice48 : checkRange 48 52 valid = true := by decide +kernel
private theorem slice52 : checkRange 52 56 valid = true := by decide +kernel
private theorem slice56 : checkRange 56 60 valid = true := by decide +kernel
private theorem slice60 : checkRange 60 64 valid = true := by decide +kernel

theorem part0 : checkRange 0 64 valid = true :=
  checkRange_of_cuts [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64] 0 (by decide)
    ⟨slice0, slice4, slice8, slice12, slice16, slice20, slice24, slice28, slice32, slice36, slice40, slice44, slice48, slice52, slice56, slice60, trivial⟩

#print axioms slice0
#print axioms slice4
#print axioms slice8
#print axioms slice12
#print axioms slice16
#print axioms slice20
#print axioms slice24
#print axioms slice28
#print axioms slice32
#print axioms slice36
#print axioms slice40
#print axioms slice44
#print axioms slice48
#print axioms slice52
#print axioms slice56
#print axioms slice60
#print axioms part0
end Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
