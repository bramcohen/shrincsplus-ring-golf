import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2060 : List ℤ := eval% Generator.hintUpper 32 1 0 6 0
theorem p2060 : page 2 0 6 0 = v2060 := by decide +kernel
def v2061 : List ℤ := eval% Generator.hintUpper 32 1 0 6 1
theorem p2061 : page 2 0 6 1 = v2061 := by decide +kernel
def v2062 : List ℤ := eval% Generator.hintUpper 32 1 0 6 2
theorem p2062 : page 2 0 6 2 = v2062 := by decide +kernel
def v2063 : List ℤ := eval% Generator.hintUpper 32 1 0 6 3
theorem p2063 : page 2 0 6 3 = v2063 := by decide +kernel
def v2064 : List ℤ := eval% Generator.hintUpper 32 1 0 6 4
theorem p2064 : page 2 0 6 4 = v2064 := by decide +kernel
def v2065 : List ℤ := eval% Generator.hintUpper 32 1 0 6 5
theorem p2065 : page 2 0 6 5 = v2065 := by decide +kernel
def v2066 : List ℤ := eval% Generator.hintUpper 32 1 0 6 6
theorem p2066 : page 2 0 6 6 = v2066 := by decide +kernel
def v2067 : List ℤ := eval% Generator.hintUpper 32 1 0 6 7
theorem p2067 : page 2 0 6 7 = v2067 := by decide +kernel
def a206 : List ℤ := eval% stack 0 [v2060,v2061,v2062,v2063,v2064,v2065,v2066,v2067]
theorem b206 : band 2 0 6 = a206 := by
  change stack 0 [page 2 0 6 0,page 2 0 6 1,page 2 0 6 2,page 2 0 6 3,page 2 0 6 4,page 2 0 6 5,page 2 0 6 6,page 2 0 6 7] = _
  rw [p2060,p2061,p2062,p2063,p2064,p2065,p2066,p2067]
  decide +kernel
#print axioms b206
end Uniform2754.Small.Digits.Upper
