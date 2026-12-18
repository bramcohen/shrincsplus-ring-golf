import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2260 : List ℤ := eval% Generator.hintUpper 32 1 2 6 0
theorem p2260 : page 2 2 6 0 = v2260 := by decide +kernel
def v2261 : List ℤ := eval% Generator.hintUpper 32 1 2 6 1
theorem p2261 : page 2 2 6 1 = v2261 := by decide +kernel
def v2262 : List ℤ := eval% Generator.hintUpper 32 1 2 6 2
theorem p2262 : page 2 2 6 2 = v2262 := by decide +kernel
def v2263 : List ℤ := eval% Generator.hintUpper 32 1 2 6 3
theorem p2263 : page 2 2 6 3 = v2263 := by decide +kernel
def v2264 : List ℤ := eval% Generator.hintUpper 32 1 2 6 4
theorem p2264 : page 2 2 6 4 = v2264 := by decide +kernel
def v2265 : List ℤ := eval% Generator.hintUpper 32 1 2 6 5
theorem p2265 : page 2 2 6 5 = v2265 := by decide +kernel
def v2266 : List ℤ := eval% Generator.hintUpper 32 1 2 6 6
theorem p2266 : page 2 2 6 6 = v2266 := by decide +kernel
def v2267 : List ℤ := eval% Generator.hintUpper 32 1 2 6 7
theorem p2267 : page 2 2 6 7 = v2267 := by decide +kernel
def a226 : List ℤ := eval% stack 2 [v2260,v2261,v2262,v2263,v2264,v2265,v2266,v2267]
theorem b226 : band 2 2 6 = a226 := by
  change stack 2 [page 2 2 6 0,page 2 2 6 1,page 2 2 6 2,page 2 2 6 3,page 2 2 6 4,page 2 2 6 5,page 2 2 6 6,page 2 2 6 7] = _
  rw [p2260,p2261,p2262,p2263,p2264,p2265,p2266,p2267]
  decide +kernel
#print axioms b226
end Uniform2754.Small.Digits.Upper
