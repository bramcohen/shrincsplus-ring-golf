import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2400 : List ℤ := eval% Generator.hintUpper 32 1 4 0 0
theorem p2400 : page 2 4 0 0 = v2400 := by decide +kernel
def v2401 : List ℤ := eval% Generator.hintUpper 32 1 4 0 1
theorem p2401 : page 2 4 0 1 = v2401 := by decide +kernel
def v2402 : List ℤ := eval% Generator.hintUpper 32 1 4 0 2
theorem p2402 : page 2 4 0 2 = v2402 := by decide +kernel
def v2403 : List ℤ := eval% Generator.hintUpper 32 1 4 0 3
theorem p2403 : page 2 4 0 3 = v2403 := by decide +kernel
def v2404 : List ℤ := eval% Generator.hintUpper 32 1 4 0 4
theorem p2404 : page 2 4 0 4 = v2404 := by decide +kernel
def v2405 : List ℤ := eval% Generator.hintUpper 32 1 4 0 5
theorem p2405 : page 2 4 0 5 = v2405 := by decide +kernel
def v2406 : List ℤ := eval% Generator.hintUpper 32 1 4 0 6
theorem p2406 : page 2 4 0 6 = v2406 := by decide +kernel
def v2407 : List ℤ := eval% Generator.hintUpper 32 1 4 0 7
theorem p2407 : page 2 4 0 7 = v2407 := by decide +kernel
def a240 : List ℤ := eval% stack 4 [v2400,v2401,v2402,v2403,v2404,v2405,v2406,v2407]
theorem b240 : band 2 4 0 = a240 := by
  change stack 4 [page 2 4 0 0,page 2 4 0 1,page 2 4 0 2,page 2 4 0 3,page 2 4 0 4,page 2 4 0 5,page 2 4 0 6,page 2 4 0 7] = _
  rw [p2400,p2401,p2402,p2403,p2404,p2405,p2406,p2407]
  decide +kernel
#print axioms b240
end Uniform2754.Small.Digits.Upper
