import Uniform2754LightSlicedFixed

/-! UNTESTED. The stage-six interior fee with no per-width data: at `b = 6` the kind is the fifth one for every
width, with width parameter `16` and block `2`. `interiorSix wk wx wy wz wty wtz` is `interiorFull 16 2 ..`. No
Mathlib, no `sorry`. -/
namespace Uniform2754.LightInteriorSix
open Uniform2754.LightSlicedFixed

def interiorSix (wk wx wy wz wty wtz : Nat) : Nat := interiorFull 16 2 wk wx wy wz wty wtz

#print axioms interiorSix
end Uniform2754.LightInteriorSix
