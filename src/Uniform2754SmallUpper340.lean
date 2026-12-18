import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3400 : List ℤ := eval% Generator.hintUpper 64 1 4 0 0
theorem p3400 : page 3 4 0 0 = v3400 := by decide +kernel
def v3401 : List ℤ := eval% Generator.hintUpper 64 1 4 0 1
theorem p3401 : page 3 4 0 1 = v3401 := by decide +kernel
def v3402 : List ℤ := eval% Generator.hintUpper 64 1 4 0 2
theorem p3402 : page 3 4 0 2 = v3402 := by decide +kernel
def v3403 : List ℤ := eval% Generator.hintUpper 64 1 4 0 3
theorem p3403 : page 3 4 0 3 = v3403 := by decide +kernel
def v3404 : List ℤ := eval% Generator.hintUpper 64 1 4 0 4
theorem p3404 : page 3 4 0 4 = v3404 := by decide +kernel
def v3405 : List ℤ := eval% Generator.hintUpper 64 1 4 0 5
theorem p3405 : page 3 4 0 5 = v3405 := by decide +kernel
def v3406 : List ℤ := eval% Generator.hintUpper 64 1 4 0 6
theorem p3406 : page 3 4 0 6 = v3406 := by decide +kernel
def v3407 : List ℤ := eval% Generator.hintUpper 64 1 4 0 7
theorem p3407 : page 3 4 0 7 = v3407 := by decide +kernel
def a340 : List ℤ := eval% stack 4 [v3400,v3401,v3402,v3403,v3404,v3405,v3406,v3407]
theorem b340 : band 3 4 0 = a340 := by
  change stack 4 [page 3 4 0 0,page 3 4 0 1,page 3 4 0 2,page 3 4 0 3,page 3 4 0 4,page 3 4 0 5,page 3 4 0 6,page 3 4 0 7] = _
  rw [p3400,p3401,p3402,p3403,p3404,p3405,p3406,p3407]
  decide +kernel
#print axioms b340
end Uniform2754.Small.Digits.Upper
