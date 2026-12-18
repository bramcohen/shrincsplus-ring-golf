import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2460 : List ℤ := eval% Generator.hintUpper 32 1 4 6 0
theorem p2460 : page 2 4 6 0 = v2460 := by decide +kernel
def v2461 : List ℤ := eval% Generator.hintUpper 32 1 4 6 1
theorem p2461 : page 2 4 6 1 = v2461 := by decide +kernel
def v2462 : List ℤ := eval% Generator.hintUpper 32 1 4 6 2
theorem p2462 : page 2 4 6 2 = v2462 := by decide +kernel
def v2463 : List ℤ := eval% Generator.hintUpper 32 1 4 6 3
theorem p2463 : page 2 4 6 3 = v2463 := by decide +kernel
def v2464 : List ℤ := eval% Generator.hintUpper 32 1 4 6 4
theorem p2464 : page 2 4 6 4 = v2464 := by decide +kernel
def v2465 : List ℤ := eval% Generator.hintUpper 32 1 4 6 5
theorem p2465 : page 2 4 6 5 = v2465 := by decide +kernel
def v2466 : List ℤ := eval% Generator.hintUpper 32 1 4 6 6
theorem p2466 : page 2 4 6 6 = v2466 := by decide +kernel
def v2467 : List ℤ := eval% Generator.hintUpper 32 1 4 6 7
theorem p2467 : page 2 4 6 7 = v2467 := by decide +kernel
def a246 : List ℤ := eval% stack 4 [v2460,v2461,v2462,v2463,v2464,v2465,v2466,v2467]
theorem b246 : band 2 4 6 = a246 := by
  change stack 4 [page 2 4 6 0,page 2 4 6 1,page 2 4 6 2,page 2 4 6 3,page 2 4 6 4,page 2 4 6 5,page 2 4 6 6,page 2 4 6 7] = _
  rw [p2460,p2461,p2462,p2463,p2464,p2465,p2466,p2467]
  decide +kernel
#print axioms b246
end Uniform2754.Small.Digits.Upper
