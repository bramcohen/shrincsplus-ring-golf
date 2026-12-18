import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2470 : List ℤ := eval% Generator.hintUpper 32 1 4 7 0
theorem p2470 : page 2 4 7 0 = v2470 := by decide +kernel
def v2471 : List ℤ := eval% Generator.hintUpper 32 1 4 7 1
theorem p2471 : page 2 4 7 1 = v2471 := by decide +kernel
def v2472 : List ℤ := eval% Generator.hintUpper 32 1 4 7 2
theorem p2472 : page 2 4 7 2 = v2472 := by decide +kernel
def v2473 : List ℤ := eval% Generator.hintUpper 32 1 4 7 3
theorem p2473 : page 2 4 7 3 = v2473 := by decide +kernel
def v2474 : List ℤ := eval% Generator.hintUpper 32 1 4 7 4
theorem p2474 : page 2 4 7 4 = v2474 := by decide +kernel
def v2475 : List ℤ := eval% Generator.hintUpper 32 1 4 7 5
theorem p2475 : page 2 4 7 5 = v2475 := by decide +kernel
def v2476 : List ℤ := eval% Generator.hintUpper 32 1 4 7 6
theorem p2476 : page 2 4 7 6 = v2476 := by decide +kernel
def v2477 : List ℤ := eval% Generator.hintUpper 32 1 4 7 7
theorem p2477 : page 2 4 7 7 = v2477 := by decide +kernel
def a247 : List ℤ := eval% stack 4 [v2470,v2471,v2472,v2473,v2474,v2475,v2476,v2477]
theorem b247 : band 2 4 7 = a247 := by
  change stack 4 [page 2 4 7 0,page 2 4 7 1,page 2 4 7 2,page 2 4 7 3,page 2 4 7 4,page 2 4 7 5,page 2 4 7 6,page 2 4 7 7] = _
  rw [p2470,p2471,p2472,p2473,p2474,p2475,p2476,p2477]
  decide +kernel
#print axioms b247
end Uniform2754.Small.Digits.Upper
