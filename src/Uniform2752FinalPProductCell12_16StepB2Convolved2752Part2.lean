import Uniform2752FinalPProductCell12_16StepB2Convolved2752Defs

/-! Shrink2752.md, One final division. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.ConvolvedProbe
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private theorem slice128 : checkRange 128 132 valid = true := by decide +kernel
private theorem slice132 : checkRange 132 136 valid = true := by decide +kernel
private theorem slice136 : checkRange 136 140 valid = true := by decide +kernel
private theorem slice140 : checkRange 140 144 valid = true := by decide +kernel
private theorem slice144 : checkRange 144 148 valid = true := by decide +kernel
private theorem slice148 : checkRange 148 152 valid = true := by decide +kernel
private theorem slice152 : checkRange 152 156 valid = true := by decide +kernel
private theorem slice156 : checkRange 156 160 valid = true := by decide +kernel
private theorem slice160 : checkRange 160 164 valid = true := by decide +kernel
private theorem slice164 : checkRange 164 168 valid = true := by decide +kernel
private theorem slice168 : checkRange 168 172 valid = true := by decide +kernel
private theorem slice172 : checkRange 172 176 valid = true := by decide +kernel
private theorem slice176 : checkRange 176 180 valid = true := by decide +kernel
private theorem slice180 : checkRange 180 184 valid = true := by decide +kernel
private theorem slice184 : checkRange 184 188 valid = true := by decide +kernel
private theorem slice188 : checkRange 188 192 valid = true := by decide +kernel

theorem part2 : checkRange 128 192 valid = true :=
  checkRange_of_cuts [132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192] 128 (by decide)
    ⟨slice128, slice132, slice136, slice140, slice144, slice148, slice152, slice156, slice160, slice164, slice168, slice172, slice176, slice180, slice184, slice188, trivial⟩

#print axioms slice128
#print axioms slice132
#print axioms slice136
#print axioms slice140
#print axioms slice144
#print axioms slice148
#print axioms slice152
#print axioms slice156
#print axioms slice160
#print axioms slice164
#print axioms slice168
#print axioms slice172
#print axioms slice176
#print axioms slice180
#print axioms slice184
#print axioms slice188
#print axioms part2
end Uniform2754.ChainDetailed.Product.Cell12_16.ConvolvedProbe
