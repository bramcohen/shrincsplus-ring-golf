import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2440 : List ℤ := eval% Generator.hintUpper 32 1 4 4 0
theorem p2440 : page 2 4 4 0 = v2440 := by decide +kernel
def v2441 : List ℤ := eval% Generator.hintUpper 32 1 4 4 1
theorem p2441 : page 2 4 4 1 = v2441 := by decide +kernel
def v2442 : List ℤ := eval% Generator.hintUpper 32 1 4 4 2
theorem p2442 : page 2 4 4 2 = v2442 := by decide +kernel
def v2443 : List ℤ := eval% Generator.hintUpper 32 1 4 4 3
theorem p2443 : page 2 4 4 3 = v2443 := by decide +kernel
def v2444 : List ℤ := eval% Generator.hintUpper 32 1 4 4 4
theorem p2444 : page 2 4 4 4 = v2444 := by decide +kernel
def v2445 : List ℤ := eval% Generator.hintUpper 32 1 4 4 5
theorem p2445 : page 2 4 4 5 = v2445 := by decide +kernel
def v2446 : List ℤ := eval% Generator.hintUpper 32 1 4 4 6
theorem p2446 : page 2 4 4 6 = v2446 := by decide +kernel
def v2447 : List ℤ := eval% Generator.hintUpper 32 1 4 4 7
theorem p2447 : page 2 4 4 7 = v2447 := by decide +kernel
def a244 : List ℤ := eval% stack 4 [v2440,v2441,v2442,v2443,v2444,v2445,v2446,v2447]
theorem b244 : band 2 4 4 = a244 := by
  change stack 4 [page 2 4 4 0,page 2 4 4 1,page 2 4 4 2,page 2 4 4 3,page 2 4 4 4,page 2 4 4 5,page 2 4 4 6,page 2 4 4 7] = _
  rw [p2440,p2441,p2442,p2443,p2444,p2445,p2446,p2447]
  decide +kernel
#print axioms b244
end Uniform2754.Small.Digits.Upper
