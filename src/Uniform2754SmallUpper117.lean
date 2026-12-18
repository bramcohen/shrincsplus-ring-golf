import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1170 : List ℤ := eval% Generator.hintUpper 16 1 1 7 0
theorem p1170 : page 1 1 7 0 = v1170 := by decide +kernel
def v1171 : List ℤ := eval% Generator.hintUpper 16 1 1 7 1
theorem p1171 : page 1 1 7 1 = v1171 := by decide +kernel
def v1172 : List ℤ := eval% Generator.hintUpper 16 1 1 7 2
theorem p1172 : page 1 1 7 2 = v1172 := by decide +kernel
def v1173 : List ℤ := eval% Generator.hintUpper 16 1 1 7 3
theorem p1173 : page 1 1 7 3 = v1173 := by decide +kernel
def v1174 : List ℤ := eval% Generator.hintUpper 16 1 1 7 4
theorem p1174 : page 1 1 7 4 = v1174 := by decide +kernel
def v1175 : List ℤ := eval% Generator.hintUpper 16 1 1 7 5
theorem p1175 : page 1 1 7 5 = v1175 := by decide +kernel
def v1176 : List ℤ := eval% Generator.hintUpper 16 1 1 7 6
theorem p1176 : page 1 1 7 6 = v1176 := by decide +kernel
def v1177 : List ℤ := eval% Generator.hintUpper 16 1 1 7 7
theorem p1177 : page 1 1 7 7 = v1177 := by decide +kernel
def a117 : List ℤ := eval% stack 1 [v1170,v1171,v1172,v1173,v1174,v1175,v1176,v1177]
theorem b117 : band 1 1 7 = a117 := by
  change stack 1 [page 1 1 7 0,page 1 1 7 1,page 1 1 7 2,page 1 1 7 3,page 1 1 7 4,page 1 1 7 5,page 1 1 7 6,page 1 1 7 7] = _
  rw [p1170,p1171,p1172,p1173,p1174,p1175,p1176,p1177]
  decide +kernel
#print axioms b117
end Uniform2754.Small.Digits.Upper
