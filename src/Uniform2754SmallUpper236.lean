import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2360 : List ℤ := eval% Generator.hintUpper 32 1 3 6 0
theorem p2360 : page 2 3 6 0 = v2360 := by decide +kernel
def v2361 : List ℤ := eval% Generator.hintUpper 32 1 3 6 1
theorem p2361 : page 2 3 6 1 = v2361 := by decide +kernel
def v2362 : List ℤ := eval% Generator.hintUpper 32 1 3 6 2
theorem p2362 : page 2 3 6 2 = v2362 := by decide +kernel
def v2363 : List ℤ := eval% Generator.hintUpper 32 1 3 6 3
theorem p2363 : page 2 3 6 3 = v2363 := by decide +kernel
def v2364 : List ℤ := eval% Generator.hintUpper 32 1 3 6 4
theorem p2364 : page 2 3 6 4 = v2364 := by decide +kernel
def v2365 : List ℤ := eval% Generator.hintUpper 32 1 3 6 5
theorem p2365 : page 2 3 6 5 = v2365 := by decide +kernel
def v2366 : List ℤ := eval% Generator.hintUpper 32 1 3 6 6
theorem p2366 : page 2 3 6 6 = v2366 := by decide +kernel
def v2367 : List ℤ := eval% Generator.hintUpper 32 1 3 6 7
theorem p2367 : page 2 3 6 7 = v2367 := by decide +kernel
def a236 : List ℤ := eval% stack 3 [v2360,v2361,v2362,v2363,v2364,v2365,v2366,v2367]
theorem b236 : band 2 3 6 = a236 := by
  change stack 3 [page 2 3 6 0,page 2 3 6 1,page 2 3 6 2,page 2 3 6 3,page 2 3 6 4,page 2 3 6 5,page 2 3 6 6,page 2 3 6 7] = _
  rw [p2360,p2361,p2362,p2363,p2364,p2365,p2366,p2367]
  decide +kernel
#print axioms b236
end Uniform2754.Small.Digits.Upper
