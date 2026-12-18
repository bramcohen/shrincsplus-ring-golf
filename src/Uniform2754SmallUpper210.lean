import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2100 : List ℤ := eval% Generator.hintUpper 32 1 1 0 0
theorem p2100 : page 2 1 0 0 = v2100 := by decide +kernel
def v2101 : List ℤ := eval% Generator.hintUpper 32 1 1 0 1
theorem p2101 : page 2 1 0 1 = v2101 := by decide +kernel
def v2102 : List ℤ := eval% Generator.hintUpper 32 1 1 0 2
theorem p2102 : page 2 1 0 2 = v2102 := by decide +kernel
def v2103 : List ℤ := eval% Generator.hintUpper 32 1 1 0 3
theorem p2103 : page 2 1 0 3 = v2103 := by decide +kernel
def v2104 : List ℤ := eval% Generator.hintUpper 32 1 1 0 4
theorem p2104 : page 2 1 0 4 = v2104 := by decide +kernel
def v2105 : List ℤ := eval% Generator.hintUpper 32 1 1 0 5
theorem p2105 : page 2 1 0 5 = v2105 := by decide +kernel
def v2106 : List ℤ := eval% Generator.hintUpper 32 1 1 0 6
theorem p2106 : page 2 1 0 6 = v2106 := by decide +kernel
def v2107 : List ℤ := eval% Generator.hintUpper 32 1 1 0 7
theorem p2107 : page 2 1 0 7 = v2107 := by decide +kernel
def a210 : List ℤ := eval% stack 1 [v2100,v2101,v2102,v2103,v2104,v2105,v2106,v2107]
theorem b210 : band 2 1 0 = a210 := by
  change stack 1 [page 2 1 0 0,page 2 1 0 1,page 2 1 0 2,page 2 1 0 3,page 2 1 0 4,page 2 1 0 5,page 2 1 0 6,page 2 1 0 7] = _
  rw [p2100,p2101,p2102,p2103,p2104,p2105,p2106,p2107]
  decide +kernel
#print axioms b210
end Uniform2754.Small.Digits.Upper
