import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2170 : List ℤ := eval% Generator.hintUpper 32 1 1 7 0
theorem p2170 : page 2 1 7 0 = v2170 := by decide +kernel
def v2171 : List ℤ := eval% Generator.hintUpper 32 1 1 7 1
theorem p2171 : page 2 1 7 1 = v2171 := by decide +kernel
def v2172 : List ℤ := eval% Generator.hintUpper 32 1 1 7 2
theorem p2172 : page 2 1 7 2 = v2172 := by decide +kernel
def v2173 : List ℤ := eval% Generator.hintUpper 32 1 1 7 3
theorem p2173 : page 2 1 7 3 = v2173 := by decide +kernel
def v2174 : List ℤ := eval% Generator.hintUpper 32 1 1 7 4
theorem p2174 : page 2 1 7 4 = v2174 := by decide +kernel
def v2175 : List ℤ := eval% Generator.hintUpper 32 1 1 7 5
theorem p2175 : page 2 1 7 5 = v2175 := by decide +kernel
def v2176 : List ℤ := eval% Generator.hintUpper 32 1 1 7 6
theorem p2176 : page 2 1 7 6 = v2176 := by decide +kernel
def v2177 : List ℤ := eval% Generator.hintUpper 32 1 1 7 7
theorem p2177 : page 2 1 7 7 = v2177 := by decide +kernel
def a217 : List ℤ := eval% stack 1 [v2170,v2171,v2172,v2173,v2174,v2175,v2176,v2177]
theorem b217 : band 2 1 7 = a217 := by
  change stack 1 [page 2 1 7 0,page 2 1 7 1,page 2 1 7 2,page 2 1 7 3,page 2 1 7 4,page 2 1 7 5,page 2 1 7 6,page 2 1 7 7] = _
  rw [p2170,p2171,p2172,p2173,p2174,p2175,p2176,p2177]
  decide +kernel
#print axioms b217
end Uniform2754.Small.Digits.Upper
