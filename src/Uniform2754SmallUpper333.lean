import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3330 : List ℤ := eval% Generator.hintUpper 64 1 3 3 0
theorem p3330 : page 3 3 3 0 = v3330 := by decide +kernel
def v3331 : List ℤ := eval% Generator.hintUpper 64 1 3 3 1
theorem p3331 : page 3 3 3 1 = v3331 := by decide +kernel
def v3332 : List ℤ := eval% Generator.hintUpper 64 1 3 3 2
theorem p3332 : page 3 3 3 2 = v3332 := by decide +kernel
def v3333 : List ℤ := eval% Generator.hintUpper 64 1 3 3 3
theorem p3333 : page 3 3 3 3 = v3333 := by decide +kernel
def v3334 : List ℤ := eval% Generator.hintUpper 64 1 3 3 4
theorem p3334 : page 3 3 3 4 = v3334 := by decide +kernel
def v3335 : List ℤ := eval% Generator.hintUpper 64 1 3 3 5
theorem p3335 : page 3 3 3 5 = v3335 := by decide +kernel
def v3336 : List ℤ := eval% Generator.hintUpper 64 1 3 3 6
theorem p3336 : page 3 3 3 6 = v3336 := by decide +kernel
def v3337 : List ℤ := eval% Generator.hintUpper 64 1 3 3 7
theorem p3337 : page 3 3 3 7 = v3337 := by decide +kernel
def a333 : List ℤ := eval% stack 3 [v3330,v3331,v3332,v3333,v3334,v3335,v3336,v3337]
theorem b333 : band 3 3 3 = a333 := by
  change stack 3 [page 3 3 3 0,page 3 3 3 1,page 3 3 3 2,page 3 3 3 3,page 3 3 3 4,page 3 3 3 5,page 3 3 3 6,page 3 3 3 7] = _
  rw [p3330,p3331,p3332,p3333,p3334,p3335,p3336,p3337]
  decide +kernel
#print axioms b333
end Uniform2754.Small.Digits.Upper
