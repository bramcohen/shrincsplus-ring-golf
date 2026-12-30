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

private theorem slice192 : checkRange 192 196 valid = true := by decide +kernel
private theorem slice196 : checkRange 196 200 valid = true := by decide +kernel
private theorem slice200 : checkRange 200 204 valid = true := by decide +kernel
private theorem slice204 : checkRange 204 208 valid = true := by decide +kernel
private theorem slice208 : checkRange 208 212 valid = true := by decide +kernel
private theorem slice212 : checkRange 212 216 valid = true := by decide +kernel
private theorem slice216 : checkRange 216 220 valid = true := by decide +kernel
private theorem slice220 : checkRange 220 224 valid = true := by decide +kernel
private theorem slice224 : checkRange 224 228 valid = true := by decide +kernel
private theorem slice228 : checkRange 228 232 valid = true := by decide +kernel
private theorem slice232 : checkRange 232 236 valid = true := by decide +kernel
private theorem slice236 : checkRange 236 240 valid = true := by decide +kernel
private theorem slice240 : checkRange 240 244 valid = true := by decide +kernel
private theorem slice244 : checkRange 244 248 valid = true := by decide +kernel
private theorem slice248 : checkRange 248 252 valid = true := by decide +kernel
private theorem slice252 : checkRange 252 256 valid = true := by decide +kernel

theorem part3 : checkRange 192 256 valid = true :=
  checkRange_of_cuts [196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244, 248, 252, 256] 192 (by decide)
    ⟨slice192, slice196, slice200, slice204, slice208, slice212, slice216, slice220, slice224, slice228, slice232, slice236, slice240, slice244, slice248, slice252, trivial⟩

#print axioms slice192
#print axioms slice196
#print axioms slice200
#print axioms slice204
#print axioms slice208
#print axioms slice212
#print axioms slice216
#print axioms slice220
#print axioms slice224
#print axioms slice228
#print axioms slice232
#print axioms slice236
#print axioms slice240
#print axioms slice244
#print axioms slice248
#print axioms slice252
#print axioms part3
end Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe
