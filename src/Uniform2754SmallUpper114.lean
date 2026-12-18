import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1140 : List ℤ := eval% Generator.hintUpper 16 1 1 4 0
theorem p1140 : page 1 1 4 0 = v1140 := by decide +kernel
def v1141 : List ℤ := eval% Generator.hintUpper 16 1 1 4 1
theorem p1141 : page 1 1 4 1 = v1141 := by decide +kernel
def v1142 : List ℤ := eval% Generator.hintUpper 16 1 1 4 2
theorem p1142 : page 1 1 4 2 = v1142 := by decide +kernel
def v1143 : List ℤ := eval% Generator.hintUpper 16 1 1 4 3
theorem p1143 : page 1 1 4 3 = v1143 := by decide +kernel
def v1144 : List ℤ := eval% Generator.hintUpper 16 1 1 4 4
theorem p1144 : page 1 1 4 4 = v1144 := by decide +kernel
def v1145 : List ℤ := eval% Generator.hintUpper 16 1 1 4 5
theorem p1145 : page 1 1 4 5 = v1145 := by decide +kernel
def v1146 : List ℤ := eval% Generator.hintUpper 16 1 1 4 6
theorem p1146 : page 1 1 4 6 = v1146 := by decide +kernel
def v1147 : List ℤ := eval% Generator.hintUpper 16 1 1 4 7
theorem p1147 : page 1 1 4 7 = v1147 := by decide +kernel
def a114 : List ℤ := eval% stack 1 [v1140,v1141,v1142,v1143,v1144,v1145,v1146,v1147]
theorem b114 : band 1 1 4 = a114 := by
  change stack 1 [page 1 1 4 0,page 1 1 4 1,page 1 1 4 2,page 1 1 4 3,page 1 1 4 4,page 1 1 4 5,page 1 1 4 6,page 1 1 4 7] = _
  rw [p1140,p1141,p1142,p1143,p1144,p1145,p1146,p1147]
  decide +kernel
#print axioms b114
end Uniform2754.Small.Digits.Upper
