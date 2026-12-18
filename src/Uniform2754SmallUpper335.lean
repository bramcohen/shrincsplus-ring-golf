import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3350 : List ℤ := eval% Generator.hintUpper 64 1 3 5 0
theorem p3350 : page 3 3 5 0 = v3350 := by decide +kernel
def v3351 : List ℤ := eval% Generator.hintUpper 64 1 3 5 1
theorem p3351 : page 3 3 5 1 = v3351 := by decide +kernel
def v3352 : List ℤ := eval% Generator.hintUpper 64 1 3 5 2
theorem p3352 : page 3 3 5 2 = v3352 := by decide +kernel
def v3353 : List ℤ := eval% Generator.hintUpper 64 1 3 5 3
theorem p3353 : page 3 3 5 3 = v3353 := by decide +kernel
def v3354 : List ℤ := eval% Generator.hintUpper 64 1 3 5 4
theorem p3354 : page 3 3 5 4 = v3354 := by decide +kernel
def v3355 : List ℤ := eval% Generator.hintUpper 64 1 3 5 5
theorem p3355 : page 3 3 5 5 = v3355 := by decide +kernel
def v3356 : List ℤ := eval% Generator.hintUpper 64 1 3 5 6
theorem p3356 : page 3 3 5 6 = v3356 := by decide +kernel
def v3357 : List ℤ := eval% Generator.hintUpper 64 1 3 5 7
theorem p3357 : page 3 3 5 7 = v3357 := by decide +kernel
def a335 : List ℤ := eval% stack 3 [v3350,v3351,v3352,v3353,v3354,v3355,v3356,v3357]
theorem b335 : band 3 3 5 = a335 := by
  change stack 3 [page 3 3 5 0,page 3 3 5 1,page 3 3 5 2,page 3 3 5 3,page 3 3 5 4,page 3 3 5 5,page 3 3 5 6,page 3 3 5 7] = _
  rw [p3350,p3351,p3352,p3353,p3354,p3355,p3356,p3357]
  decide +kernel
#print axioms b335
end Uniform2754.Small.Digits.Upper
