import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2370 : List ℤ := eval% Generator.hintUpper 32 1 3 7 0
theorem p2370 : page 2 3 7 0 = v2370 := by decide +kernel
def v2371 : List ℤ := eval% Generator.hintUpper 32 1 3 7 1
theorem p2371 : page 2 3 7 1 = v2371 := by decide +kernel
def v2372 : List ℤ := eval% Generator.hintUpper 32 1 3 7 2
theorem p2372 : page 2 3 7 2 = v2372 := by decide +kernel
def v2373 : List ℤ := eval% Generator.hintUpper 32 1 3 7 3
theorem p2373 : page 2 3 7 3 = v2373 := by decide +kernel
def v2374 : List ℤ := eval% Generator.hintUpper 32 1 3 7 4
theorem p2374 : page 2 3 7 4 = v2374 := by decide +kernel
def v2375 : List ℤ := eval% Generator.hintUpper 32 1 3 7 5
theorem p2375 : page 2 3 7 5 = v2375 := by decide +kernel
def v2376 : List ℤ := eval% Generator.hintUpper 32 1 3 7 6
theorem p2376 : page 2 3 7 6 = v2376 := by decide +kernel
def v2377 : List ℤ := eval% Generator.hintUpper 32 1 3 7 7
theorem p2377 : page 2 3 7 7 = v2377 := by decide +kernel
def a237 : List ℤ := eval% stack 3 [v2370,v2371,v2372,v2373,v2374,v2375,v2376,v2377]
theorem b237 : band 2 3 7 = a237 := by
  change stack 3 [page 2 3 7 0,page 2 3 7 1,page 2 3 7 2,page 2 3 7 3,page 2 3 7 4,page 2 3 7 5,page 2 3 7 6,page 2 3 7 7] = _
  rw [p2370,p2371,p2372,p2373,p2374,p2375,p2376,p2377]
  decide +kernel
#print axioms b237
end Uniform2754.Small.Digits.Upper
