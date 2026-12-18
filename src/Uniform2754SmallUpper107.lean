import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1070 : List ℤ := eval% Generator.hintUpper 16 1 0 7 0
theorem p1070 : page 1 0 7 0 = v1070 := by decide +kernel
def v1071 : List ℤ := eval% Generator.hintUpper 16 1 0 7 1
theorem p1071 : page 1 0 7 1 = v1071 := by decide +kernel
def v1072 : List ℤ := eval% Generator.hintUpper 16 1 0 7 2
theorem p1072 : page 1 0 7 2 = v1072 := by decide +kernel
def v1073 : List ℤ := eval% Generator.hintUpper 16 1 0 7 3
theorem p1073 : page 1 0 7 3 = v1073 := by decide +kernel
def v1074 : List ℤ := eval% Generator.hintUpper 16 1 0 7 4
theorem p1074 : page 1 0 7 4 = v1074 := by decide +kernel
def v1075 : List ℤ := eval% Generator.hintUpper 16 1 0 7 5
theorem p1075 : page 1 0 7 5 = v1075 := by decide +kernel
def v1076 : List ℤ := eval% Generator.hintUpper 16 1 0 7 6
theorem p1076 : page 1 0 7 6 = v1076 := by decide +kernel
def v1077 : List ℤ := eval% Generator.hintUpper 16 1 0 7 7
theorem p1077 : page 1 0 7 7 = v1077 := by decide +kernel
def a107 : List ℤ := eval% stack 0 [v1070,v1071,v1072,v1073,v1074,v1075,v1076,v1077]
theorem b107 : band 1 0 7 = a107 := by
  change stack 0 [page 1 0 7 0,page 1 0 7 1,page 1 0 7 2,page 1 0 7 3,page 1 0 7 4,page 1 0 7 5,page 1 0 7 6,page 1 0 7 7] = _
  rw [p1070,p1071,p1072,p1073,p1074,p1075,p1076,p1077]
  decide +kernel
#print axioms b107
end Uniform2754.Small.Digits.Upper
