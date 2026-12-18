import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3360 : List ℤ := eval% Generator.hintUpper 64 1 3 6 0
theorem p3360 : page 3 3 6 0 = v3360 := by decide +kernel
def v3361 : List ℤ := eval% Generator.hintUpper 64 1 3 6 1
theorem p3361 : page 3 3 6 1 = v3361 := by decide +kernel
def v3362 : List ℤ := eval% Generator.hintUpper 64 1 3 6 2
theorem p3362 : page 3 3 6 2 = v3362 := by decide +kernel
def v3363 : List ℤ := eval% Generator.hintUpper 64 1 3 6 3
theorem p3363 : page 3 3 6 3 = v3363 := by decide +kernel
def v3364 : List ℤ := eval% Generator.hintUpper 64 1 3 6 4
theorem p3364 : page 3 3 6 4 = v3364 := by decide +kernel
def v3365 : List ℤ := eval% Generator.hintUpper 64 1 3 6 5
theorem p3365 : page 3 3 6 5 = v3365 := by decide +kernel
def v3366 : List ℤ := eval% Generator.hintUpper 64 1 3 6 6
theorem p3366 : page 3 3 6 6 = v3366 := by decide +kernel
def v3367 : List ℤ := eval% Generator.hintUpper 64 1 3 6 7
theorem p3367 : page 3 3 6 7 = v3367 := by decide +kernel
def a336 : List ℤ := eval% stack 3 [v3360,v3361,v3362,v3363,v3364,v3365,v3366,v3367]
theorem b336 : band 3 3 6 = a336 := by
  change stack 3 [page 3 3 6 0,page 3 3 6 1,page 3 3 6 2,page 3 3 6 3,page 3 3 6 4,page 3 3 6 5,page 3 3 6 6,page 3 3 6 7] = _
  rw [p3360,p3361,p3362,p3363,p3364,p3365,p3366,p3367]
  decide +kernel
#print axioms b336
end Uniform2754.Small.Digits.Upper
