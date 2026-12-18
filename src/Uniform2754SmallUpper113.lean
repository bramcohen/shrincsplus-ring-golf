import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1130 : List ℤ := eval% Generator.hintUpper 16 1 1 3 0
theorem p1130 : page 1 1 3 0 = v1130 := by decide +kernel
def v1131 : List ℤ := eval% Generator.hintUpper 16 1 1 3 1
theorem p1131 : page 1 1 3 1 = v1131 := by decide +kernel
def v1132 : List ℤ := eval% Generator.hintUpper 16 1 1 3 2
theorem p1132 : page 1 1 3 2 = v1132 := by decide +kernel
def v1133 : List ℤ := eval% Generator.hintUpper 16 1 1 3 3
theorem p1133 : page 1 1 3 3 = v1133 := by decide +kernel
def v1134 : List ℤ := eval% Generator.hintUpper 16 1 1 3 4
theorem p1134 : page 1 1 3 4 = v1134 := by decide +kernel
def v1135 : List ℤ := eval% Generator.hintUpper 16 1 1 3 5
theorem p1135 : page 1 1 3 5 = v1135 := by decide +kernel
def v1136 : List ℤ := eval% Generator.hintUpper 16 1 1 3 6
theorem p1136 : page 1 1 3 6 = v1136 := by decide +kernel
def v1137 : List ℤ := eval% Generator.hintUpper 16 1 1 3 7
theorem p1137 : page 1 1 3 7 = v1137 := by decide +kernel
def a113 : List ℤ := eval% stack 1 [v1130,v1131,v1132,v1133,v1134,v1135,v1136,v1137]
theorem b113 : band 1 1 3 = a113 := by
  change stack 1 [page 1 1 3 0,page 1 1 3 1,page 1 1 3 2,page 1 1 3 3,page 1 1 3 4,page 1 1 3 5,page 1 1 3 6,page 1 1 3 7] = _
  rw [p1130,p1131,p1132,p1133,p1134,p1135,p1136,p1137]
  decide +kernel
#print axioms b113
end Uniform2754.Small.Digits.Upper
