import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1040 : List ℤ := eval% Generator.hintUpper 16 1 0 4 0
theorem p1040 : page 1 0 4 0 = v1040 := by decide +kernel
def v1041 : List ℤ := eval% Generator.hintUpper 16 1 0 4 1
theorem p1041 : page 1 0 4 1 = v1041 := by decide +kernel
def v1042 : List ℤ := eval% Generator.hintUpper 16 1 0 4 2
theorem p1042 : page 1 0 4 2 = v1042 := by decide +kernel
def v1043 : List ℤ := eval% Generator.hintUpper 16 1 0 4 3
theorem p1043 : page 1 0 4 3 = v1043 := by decide +kernel
def v1044 : List ℤ := eval% Generator.hintUpper 16 1 0 4 4
theorem p1044 : page 1 0 4 4 = v1044 := by decide +kernel
def v1045 : List ℤ := eval% Generator.hintUpper 16 1 0 4 5
theorem p1045 : page 1 0 4 5 = v1045 := by decide +kernel
def v1046 : List ℤ := eval% Generator.hintUpper 16 1 0 4 6
theorem p1046 : page 1 0 4 6 = v1046 := by decide +kernel
def v1047 : List ℤ := eval% Generator.hintUpper 16 1 0 4 7
theorem p1047 : page 1 0 4 7 = v1047 := by decide +kernel
def a104 : List ℤ := eval% stack 0 [v1040,v1041,v1042,v1043,v1044,v1045,v1046,v1047]
theorem b104 : band 1 0 4 = a104 := by
  change stack 0 [page 1 0 4 0,page 1 0 4 1,page 1 0 4 2,page 1 0 4 3,page 1 0 4 4,page 1 0 4 5,page 1 0 4 6,page 1 0 4 7] = _
  rw [p1040,p1041,p1042,p1043,p1044,p1045,p1046,p1047]
  decide +kernel
#print axioms b104
end Uniform2754.Small.Digits.Upper
