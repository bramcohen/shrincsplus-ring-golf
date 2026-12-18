import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1160 : List ℤ := eval% Generator.hintUpper 16 1 1 6 0
theorem p1160 : page 1 1 6 0 = v1160 := by decide +kernel
def v1161 : List ℤ := eval% Generator.hintUpper 16 1 1 6 1
theorem p1161 : page 1 1 6 1 = v1161 := by decide +kernel
def v1162 : List ℤ := eval% Generator.hintUpper 16 1 1 6 2
theorem p1162 : page 1 1 6 2 = v1162 := by decide +kernel
def v1163 : List ℤ := eval% Generator.hintUpper 16 1 1 6 3
theorem p1163 : page 1 1 6 3 = v1163 := by decide +kernel
def v1164 : List ℤ := eval% Generator.hintUpper 16 1 1 6 4
theorem p1164 : page 1 1 6 4 = v1164 := by decide +kernel
def v1165 : List ℤ := eval% Generator.hintUpper 16 1 1 6 5
theorem p1165 : page 1 1 6 5 = v1165 := by decide +kernel
def v1166 : List ℤ := eval% Generator.hintUpper 16 1 1 6 6
theorem p1166 : page 1 1 6 6 = v1166 := by decide +kernel
def v1167 : List ℤ := eval% Generator.hintUpper 16 1 1 6 7
theorem p1167 : page 1 1 6 7 = v1167 := by decide +kernel
def a116 : List ℤ := eval% stack 1 [v1160,v1161,v1162,v1163,v1164,v1165,v1166,v1167]
theorem b116 : band 1 1 6 = a116 := by
  change stack 1 [page 1 1 6 0,page 1 1 6 1,page 1 1 6 2,page 1 1 6 3,page 1 1 6 4,page 1 1 6 5,page 1 1 6 6,page 1 1 6 7] = _
  rw [p1160,p1161,p1162,p1163,p1164,p1165,p1166,p1167]
  decide +kernel
#print axioms b116
end Uniform2754.Small.Digits.Upper
