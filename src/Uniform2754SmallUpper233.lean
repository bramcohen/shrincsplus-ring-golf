import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2330 : List ℤ := eval% Generator.hintUpper 32 1 3 3 0
theorem p2330 : page 2 3 3 0 = v2330 := by decide +kernel
def v2331 : List ℤ := eval% Generator.hintUpper 32 1 3 3 1
theorem p2331 : page 2 3 3 1 = v2331 := by decide +kernel
def v2332 : List ℤ := eval% Generator.hintUpper 32 1 3 3 2
theorem p2332 : page 2 3 3 2 = v2332 := by decide +kernel
def v2333 : List ℤ := eval% Generator.hintUpper 32 1 3 3 3
theorem p2333 : page 2 3 3 3 = v2333 := by decide +kernel
def v2334 : List ℤ := eval% Generator.hintUpper 32 1 3 3 4
theorem p2334 : page 2 3 3 4 = v2334 := by decide +kernel
def v2335 : List ℤ := eval% Generator.hintUpper 32 1 3 3 5
theorem p2335 : page 2 3 3 5 = v2335 := by decide +kernel
def v2336 : List ℤ := eval% Generator.hintUpper 32 1 3 3 6
theorem p2336 : page 2 3 3 6 = v2336 := by decide +kernel
def v2337 : List ℤ := eval% Generator.hintUpper 32 1 3 3 7
theorem p2337 : page 2 3 3 7 = v2337 := by decide +kernel
def a233 : List ℤ := eval% stack 3 [v2330,v2331,v2332,v2333,v2334,v2335,v2336,v2337]
theorem b233 : band 2 3 3 = a233 := by
  change stack 3 [page 2 3 3 0,page 2 3 3 1,page 2 3 3 2,page 2 3 3 3,page 2 3 3 4,page 2 3 3 5,page 2 3 3 6,page 2 3 3 7] = _
  rw [p2330,p2331,p2332,p2333,p2334,p2335,p2336,p2337]
  decide +kernel
#print axioms b233
end Uniform2754.Small.Digits.Upper
