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

private theorem slice64 : checkRange 64 68 valid = true := by decide +kernel
private theorem slice68 : checkRange 68 72 valid = true := by decide +kernel
private theorem slice72 : checkRange 72 76 valid = true := by decide +kernel
private theorem slice76 : checkRange 76 80 valid = true := by decide +kernel
private theorem slice80 : checkRange 80 84 valid = true := by decide +kernel
private theorem slice84 : checkRange 84 88 valid = true := by decide +kernel
private theorem slice88 : checkRange 88 92 valid = true := by decide +kernel
private theorem slice92 : checkRange 92 96 valid = true := by decide +kernel
private theorem slice96 : checkRange 96 100 valid = true := by decide +kernel
private theorem slice100 : checkRange 100 104 valid = true := by decide +kernel
private theorem slice104 : checkRange 104 108 valid = true := by decide +kernel
private theorem slice108 : checkRange 108 112 valid = true := by decide +kernel
private theorem slice112 : checkRange 112 116 valid = true := by decide +kernel
private theorem slice116 : checkRange 116 120 valid = true := by decide +kernel
private theorem slice120 : checkRange 120 124 valid = true := by decide +kernel
private theorem slice124 : checkRange 124 128 valid = true := by decide +kernel

theorem part1 : checkRange 64 128 valid = true :=
  checkRange_of_cuts [68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128] 64 (by decide)
    ⟨slice64, slice68, slice72, slice76, slice80, slice84, slice88, slice92, slice96, slice100, slice104, slice108, slice112, slice116, slice120, slice124, trivial⟩

#print axioms slice64
#print axioms slice68
#print axioms slice72
#print axioms slice76
#print axioms slice80
#print axioms slice84
#print axioms slice88
#print axioms slice92
#print axioms slice96
#print axioms slice100
#print axioms slice104
#print axioms slice108
#print axioms slice112
#print axioms slice116
#print axioms slice120
#print axioms slice124
#print axioms part1
end Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
