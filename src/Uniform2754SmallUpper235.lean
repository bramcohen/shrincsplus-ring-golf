import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2350 : List ℤ := eval% Generator.hintUpper 32 1 3 5 0
theorem p2350 : page 2 3 5 0 = v2350 := by decide +kernel
def v2351 : List ℤ := eval% Generator.hintUpper 32 1 3 5 1
theorem p2351 : page 2 3 5 1 = v2351 := by decide +kernel
def v2352 : List ℤ := eval% Generator.hintUpper 32 1 3 5 2
theorem p2352 : page 2 3 5 2 = v2352 := by decide +kernel
def v2353 : List ℤ := eval% Generator.hintUpper 32 1 3 5 3
theorem p2353 : page 2 3 5 3 = v2353 := by decide +kernel
def v2354 : List ℤ := eval% Generator.hintUpper 32 1 3 5 4
theorem p2354 : page 2 3 5 4 = v2354 := by decide +kernel
def v2355 : List ℤ := eval% Generator.hintUpper 32 1 3 5 5
theorem p2355 : page 2 3 5 5 = v2355 := by decide +kernel
def v2356 : List ℤ := eval% Generator.hintUpper 32 1 3 5 6
theorem p2356 : page 2 3 5 6 = v2356 := by decide +kernel
def v2357 : List ℤ := eval% Generator.hintUpper 32 1 3 5 7
theorem p2357 : page 2 3 5 7 = v2357 := by decide +kernel
def a235 : List ℤ := eval% stack 3 [v2350,v2351,v2352,v2353,v2354,v2355,v2356,v2357]
theorem b235 : band 2 3 5 = a235 := by
  change stack 3 [page 2 3 5 0,page 2 3 5 1,page 2 3 5 2,page 2 3 5 3,page 2 3 5 4,page 2 3 5 5,page 2 3 5 6,page 2 3 5 7] = _
  rw [p2350,p2351,p2352,p2353,p2354,p2355,p2356,p2357]
  decide +kernel
#print axioms b235
end Uniform2754.Small.Digits.Upper
