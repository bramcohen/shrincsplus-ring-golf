import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2140 : List ℤ := eval% Generator.hintUpper 32 1 1 4 0
theorem p2140 : page 2 1 4 0 = v2140 := by decide +kernel
def v2141 : List ℤ := eval% Generator.hintUpper 32 1 1 4 1
theorem p2141 : page 2 1 4 1 = v2141 := by decide +kernel
def v2142 : List ℤ := eval% Generator.hintUpper 32 1 1 4 2
theorem p2142 : page 2 1 4 2 = v2142 := by decide +kernel
def v2143 : List ℤ := eval% Generator.hintUpper 32 1 1 4 3
theorem p2143 : page 2 1 4 3 = v2143 := by decide +kernel
def v2144 : List ℤ := eval% Generator.hintUpper 32 1 1 4 4
theorem p2144 : page 2 1 4 4 = v2144 := by decide +kernel
def v2145 : List ℤ := eval% Generator.hintUpper 32 1 1 4 5
theorem p2145 : page 2 1 4 5 = v2145 := by decide +kernel
def v2146 : List ℤ := eval% Generator.hintUpper 32 1 1 4 6
theorem p2146 : page 2 1 4 6 = v2146 := by decide +kernel
def v2147 : List ℤ := eval% Generator.hintUpper 32 1 1 4 7
theorem p2147 : page 2 1 4 7 = v2147 := by decide +kernel
def a214 : List ℤ := eval% stack 1 [v2140,v2141,v2142,v2143,v2144,v2145,v2146,v2147]
theorem b214 : band 2 1 4 = a214 := by
  change stack 1 [page 2 1 4 0,page 2 1 4 1,page 2 1 4 2,page 2 1 4 3,page 2 1 4 4,page 2 1 4 5,page 2 1 4 6,page 2 1 4 7] = _
  rw [p2140,p2141,p2142,p2143,p2144,p2145,p2146,p2147]
  decide +kernel
#print axioms b214
end Uniform2754.Small.Digits.Upper
