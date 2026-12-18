import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1150 : List ℤ := eval% Generator.hintUpper 16 1 1 5 0
theorem p1150 : page 1 1 5 0 = v1150 := by decide +kernel
def v1151 : List ℤ := eval% Generator.hintUpper 16 1 1 5 1
theorem p1151 : page 1 1 5 1 = v1151 := by decide +kernel
def v1152 : List ℤ := eval% Generator.hintUpper 16 1 1 5 2
theorem p1152 : page 1 1 5 2 = v1152 := by decide +kernel
def v1153 : List ℤ := eval% Generator.hintUpper 16 1 1 5 3
theorem p1153 : page 1 1 5 3 = v1153 := by decide +kernel
def v1154 : List ℤ := eval% Generator.hintUpper 16 1 1 5 4
theorem p1154 : page 1 1 5 4 = v1154 := by decide +kernel
def v1155 : List ℤ := eval% Generator.hintUpper 16 1 1 5 5
theorem p1155 : page 1 1 5 5 = v1155 := by decide +kernel
def v1156 : List ℤ := eval% Generator.hintUpper 16 1 1 5 6
theorem p1156 : page 1 1 5 6 = v1156 := by decide +kernel
def v1157 : List ℤ := eval% Generator.hintUpper 16 1 1 5 7
theorem p1157 : page 1 1 5 7 = v1157 := by decide +kernel
def a115 : List ℤ := eval% stack 1 [v1150,v1151,v1152,v1153,v1154,v1155,v1156,v1157]
theorem b115 : band 1 1 5 = a115 := by
  change stack 1 [page 1 1 5 0,page 1 1 5 1,page 1 1 5 2,page 1 1 5 3,page 1 1 5 4,page 1 1 5 5,page 1 1 5 6,page 1 1 5 7] = _
  rw [p1150,p1151,p1152,p1153,p1154,p1155,p1156,p1157]
  decide +kernel
#print axioms b115
end Uniform2754.Small.Digits.Upper
