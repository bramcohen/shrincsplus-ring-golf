import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3410 : List ℤ := eval% Generator.hintUpper 64 1 4 1 0
theorem p3410 : page 3 4 1 0 = v3410 := by decide +kernel
def v3411 : List ℤ := eval% Generator.hintUpper 64 1 4 1 1
theorem p3411 : page 3 4 1 1 = v3411 := by decide +kernel
def v3412 : List ℤ := eval% Generator.hintUpper 64 1 4 1 2
theorem p3412 : page 3 4 1 2 = v3412 := by decide +kernel
def v3413 : List ℤ := eval% Generator.hintUpper 64 1 4 1 3
theorem p3413 : page 3 4 1 3 = v3413 := by decide +kernel
def v3414 : List ℤ := eval% Generator.hintUpper 64 1 4 1 4
theorem p3414 : page 3 4 1 4 = v3414 := by decide +kernel
def v3415 : List ℤ := eval% Generator.hintUpper 64 1 4 1 5
theorem p3415 : page 3 4 1 5 = v3415 := by decide +kernel
def v3416 : List ℤ := eval% Generator.hintUpper 64 1 4 1 6
theorem p3416 : page 3 4 1 6 = v3416 := by decide +kernel
def v3417 : List ℤ := eval% Generator.hintUpper 64 1 4 1 7
theorem p3417 : page 3 4 1 7 = v3417 := by decide +kernel
def a341 : List ℤ := eval% stack 4 [v3410,v3411,v3412,v3413,v3414,v3415,v3416,v3417]
theorem b341 : band 3 4 1 = a341 := by
  change stack 4 [page 3 4 1 0,page 3 4 1 1,page 3 4 1 2,page 3 4 1 3,page 3 4 1 4,page 3 4 1 5,page 3 4 1 6,page 3 4 1 7] = _
  rw [p3410,p3411,p3412,p3413,p3414,p3415,p3416,p3417]
  decide +kernel
#print axioms b341
end Uniform2754.Small.Digits.Upper
