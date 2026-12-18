import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2130 : List ℤ := eval% Generator.hintUpper 32 1 1 3 0
theorem p2130 : page 2 1 3 0 = v2130 := by decide +kernel
def v2131 : List ℤ := eval% Generator.hintUpper 32 1 1 3 1
theorem p2131 : page 2 1 3 1 = v2131 := by decide +kernel
def v2132 : List ℤ := eval% Generator.hintUpper 32 1 1 3 2
theorem p2132 : page 2 1 3 2 = v2132 := by decide +kernel
def v2133 : List ℤ := eval% Generator.hintUpper 32 1 1 3 3
theorem p2133 : page 2 1 3 3 = v2133 := by decide +kernel
def v2134 : List ℤ := eval% Generator.hintUpper 32 1 1 3 4
theorem p2134 : page 2 1 3 4 = v2134 := by decide +kernel
def v2135 : List ℤ := eval% Generator.hintUpper 32 1 1 3 5
theorem p2135 : page 2 1 3 5 = v2135 := by decide +kernel
def v2136 : List ℤ := eval% Generator.hintUpper 32 1 1 3 6
theorem p2136 : page 2 1 3 6 = v2136 := by decide +kernel
def v2137 : List ℤ := eval% Generator.hintUpper 32 1 1 3 7
theorem p2137 : page 2 1 3 7 = v2137 := by decide +kernel
def a213 : List ℤ := eval% stack 1 [v2130,v2131,v2132,v2133,v2134,v2135,v2136,v2137]
theorem b213 : band 2 1 3 = a213 := by
  change stack 1 [page 2 1 3 0,page 2 1 3 1,page 2 1 3 2,page 2 1 3 3,page 2 1 3 4,page 2 1 3 5,page 2 1 3 6,page 2 1 3 7] = _
  rw [p2130,p2131,p2132,p2133,p2134,p2135,p2136,p2137]
  decide +kernel
#print axioms b213
end Uniform2754.Small.Digits.Upper
