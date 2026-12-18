import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2450 : List ℤ := eval% Generator.hintUpper 32 1 4 5 0
theorem p2450 : page 2 4 5 0 = v2450 := by decide +kernel
def v2451 : List ℤ := eval% Generator.hintUpper 32 1 4 5 1
theorem p2451 : page 2 4 5 1 = v2451 := by decide +kernel
def v2452 : List ℤ := eval% Generator.hintUpper 32 1 4 5 2
theorem p2452 : page 2 4 5 2 = v2452 := by decide +kernel
def v2453 : List ℤ := eval% Generator.hintUpper 32 1 4 5 3
theorem p2453 : page 2 4 5 3 = v2453 := by decide +kernel
def v2454 : List ℤ := eval% Generator.hintUpper 32 1 4 5 4
theorem p2454 : page 2 4 5 4 = v2454 := by decide +kernel
def v2455 : List ℤ := eval% Generator.hintUpper 32 1 4 5 5
theorem p2455 : page 2 4 5 5 = v2455 := by decide +kernel
def v2456 : List ℤ := eval% Generator.hintUpper 32 1 4 5 6
theorem p2456 : page 2 4 5 6 = v2456 := by decide +kernel
def v2457 : List ℤ := eval% Generator.hintUpper 32 1 4 5 7
theorem p2457 : page 2 4 5 7 = v2457 := by decide +kernel
def a245 : List ℤ := eval% stack 4 [v2450,v2451,v2452,v2453,v2454,v2455,v2456,v2457]
theorem b245 : band 2 4 5 = a245 := by
  change stack 4 [page 2 4 5 0,page 2 4 5 1,page 2 4 5 2,page 2 4 5 3,page 2 4 5 4,page 2 4 5 5,page 2 4 5 6,page 2 4 5 7] = _
  rw [p2450,p2451,p2452,p2453,p2454,p2455,p2456,p2457]
  decide +kernel
#print axioms b245
end Uniform2754.Small.Digits.Upper
