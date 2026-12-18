import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1060 : List ℤ := eval% Generator.hintUpper 16 1 0 6 0
theorem p1060 : page 1 0 6 0 = v1060 := by decide +kernel
def v1061 : List ℤ := eval% Generator.hintUpper 16 1 0 6 1
theorem p1061 : page 1 0 6 1 = v1061 := by decide +kernel
def v1062 : List ℤ := eval% Generator.hintUpper 16 1 0 6 2
theorem p1062 : page 1 0 6 2 = v1062 := by decide +kernel
def v1063 : List ℤ := eval% Generator.hintUpper 16 1 0 6 3
theorem p1063 : page 1 0 6 3 = v1063 := by decide +kernel
def v1064 : List ℤ := eval% Generator.hintUpper 16 1 0 6 4
theorem p1064 : page 1 0 6 4 = v1064 := by decide +kernel
def v1065 : List ℤ := eval% Generator.hintUpper 16 1 0 6 5
theorem p1065 : page 1 0 6 5 = v1065 := by decide +kernel
def v1066 : List ℤ := eval% Generator.hintUpper 16 1 0 6 6
theorem p1066 : page 1 0 6 6 = v1066 := by decide +kernel
def v1067 : List ℤ := eval% Generator.hintUpper 16 1 0 6 7
theorem p1067 : page 1 0 6 7 = v1067 := by decide +kernel
def a106 : List ℤ := eval% stack 0 [v1060,v1061,v1062,v1063,v1064,v1065,v1066,v1067]
theorem b106 : band 1 0 6 = a106 := by
  change stack 0 [page 1 0 6 0,page 1 0 6 1,page 1 0 6 2,page 1 0 6 3,page 1 0 6 4,page 1 0 6 5,page 1 0 6 6,page 1 0 6 7] = _
  rw [p1060,p1061,p1062,p1063,p1064,p1065,p1066,p1067]
  decide +kernel
#print axioms b106
end Uniform2754.Small.Digits.Upper
