import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2240 : List ℤ := eval% Generator.hintUpper 32 1 2 4 0
theorem p2240 : page 2 2 4 0 = v2240 := by decide +kernel
def v2241 : List ℤ := eval% Generator.hintUpper 32 1 2 4 1
theorem p2241 : page 2 2 4 1 = v2241 := by decide +kernel
def v2242 : List ℤ := eval% Generator.hintUpper 32 1 2 4 2
theorem p2242 : page 2 2 4 2 = v2242 := by decide +kernel
def v2243 : List ℤ := eval% Generator.hintUpper 32 1 2 4 3
theorem p2243 : page 2 2 4 3 = v2243 := by decide +kernel
def v2244 : List ℤ := eval% Generator.hintUpper 32 1 2 4 4
theorem p2244 : page 2 2 4 4 = v2244 := by decide +kernel
def v2245 : List ℤ := eval% Generator.hintUpper 32 1 2 4 5
theorem p2245 : page 2 2 4 5 = v2245 := by decide +kernel
def v2246 : List ℤ := eval% Generator.hintUpper 32 1 2 4 6
theorem p2246 : page 2 2 4 6 = v2246 := by decide +kernel
def v2247 : List ℤ := eval% Generator.hintUpper 32 1 2 4 7
theorem p2247 : page 2 2 4 7 = v2247 := by decide +kernel
def a224 : List ℤ := eval% stack 2 [v2240,v2241,v2242,v2243,v2244,v2245,v2246,v2247]
theorem b224 : band 2 2 4 = a224 := by
  change stack 2 [page 2 2 4 0,page 2 2 4 1,page 2 2 4 2,page 2 2 4 3,page 2 2 4 4,page 2 2 4 5,page 2 2 4 6,page 2 2 4 7] = _
  rw [p2240,p2241,p2242,p2243,p2244,p2245,p2246,p2247]
  decide +kernel
#print axioms b224
end Uniform2754.Small.Digits.Upper
