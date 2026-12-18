import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2110 : List ℤ := eval% Generator.hintUpper 32 1 1 1 0
theorem p2110 : page 2 1 1 0 = v2110 := by decide +kernel
def v2111 : List ℤ := eval% Generator.hintUpper 32 1 1 1 1
theorem p2111 : page 2 1 1 1 = v2111 := by decide +kernel
def v2112 : List ℤ := eval% Generator.hintUpper 32 1 1 1 2
theorem p2112 : page 2 1 1 2 = v2112 := by decide +kernel
def v2113 : List ℤ := eval% Generator.hintUpper 32 1 1 1 3
theorem p2113 : page 2 1 1 3 = v2113 := by decide +kernel
def v2114 : List ℤ := eval% Generator.hintUpper 32 1 1 1 4
theorem p2114 : page 2 1 1 4 = v2114 := by decide +kernel
def v2115 : List ℤ := eval% Generator.hintUpper 32 1 1 1 5
theorem p2115 : page 2 1 1 5 = v2115 := by decide +kernel
def v2116 : List ℤ := eval% Generator.hintUpper 32 1 1 1 6
theorem p2116 : page 2 1 1 6 = v2116 := by decide +kernel
def v2117 : List ℤ := eval% Generator.hintUpper 32 1 1 1 7
theorem p2117 : page 2 1 1 7 = v2117 := by decide +kernel
def a211 : List ℤ := eval% stack 1 [v2110,v2111,v2112,v2113,v2114,v2115,v2116,v2117]
theorem b211 : band 2 1 1 = a211 := by
  change stack 1 [page 2 1 1 0,page 2 1 1 1,page 2 1 1 2,page 2 1 1 3,page 2 1 1 4,page 2 1 1 5,page 2 1 1 6,page 2 1 1 7] = _
  rw [p2110,p2111,p2112,p2113,p2114,p2115,p2116,p2117]
  decide +kernel
#print axioms b211
end Uniform2754.Small.Digits.Upper
