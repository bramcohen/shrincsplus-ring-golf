import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3130 : List ℤ := eval% Generator.hintUpper 64 1 1 3 0
theorem p3130 : page 3 1 3 0 = v3130 := by decide +kernel
def v3131 : List ℤ := eval% Generator.hintUpper 64 1 1 3 1
theorem p3131 : page 3 1 3 1 = v3131 := by decide +kernel
def v3132 : List ℤ := eval% Generator.hintUpper 64 1 1 3 2
theorem p3132 : page 3 1 3 2 = v3132 := by decide +kernel
def v3133 : List ℤ := eval% Generator.hintUpper 64 1 1 3 3
theorem p3133 : page 3 1 3 3 = v3133 := by decide +kernel
def v3134 : List ℤ := eval% Generator.hintUpper 64 1 1 3 4
theorem p3134 : page 3 1 3 4 = v3134 := by decide +kernel
def v3135 : List ℤ := eval% Generator.hintUpper 64 1 1 3 5
theorem p3135 : page 3 1 3 5 = v3135 := by decide +kernel
def v3136 : List ℤ := eval% Generator.hintUpper 64 1 1 3 6
theorem p3136 : page 3 1 3 6 = v3136 := by decide +kernel
def v3137 : List ℤ := eval% Generator.hintUpper 64 1 1 3 7
theorem p3137 : page 3 1 3 7 = v3137 := by decide +kernel
def a313 : List ℤ := eval% stack 1 [v3130,v3131,v3132,v3133,v3134,v3135,v3136,v3137]
theorem b313 : band 3 1 3 = a313 := by
  change stack 1 [page 3 1 3 0,page 3 1 3 1,page 3 1 3 2,page 3 1 3 3,page 3 1 3 4,page 3 1 3 5,page 3 1 3 6,page 3 1 3 7] = _
  rw [p3130,p3131,p3132,p3133,p3134,p3135,p3136,p3137]
  decide +kernel
#print axioms b313
end Uniform2754.Small.Digits.Upper
