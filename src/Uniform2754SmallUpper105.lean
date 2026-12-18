import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1050 : List ℤ := eval% Generator.hintUpper 16 1 0 5 0
theorem p1050 : page 1 0 5 0 = v1050 := by decide +kernel
def v1051 : List ℤ := eval% Generator.hintUpper 16 1 0 5 1
theorem p1051 : page 1 0 5 1 = v1051 := by decide +kernel
def v1052 : List ℤ := eval% Generator.hintUpper 16 1 0 5 2
theorem p1052 : page 1 0 5 2 = v1052 := by decide +kernel
def v1053 : List ℤ := eval% Generator.hintUpper 16 1 0 5 3
theorem p1053 : page 1 0 5 3 = v1053 := by decide +kernel
def v1054 : List ℤ := eval% Generator.hintUpper 16 1 0 5 4
theorem p1054 : page 1 0 5 4 = v1054 := by decide +kernel
def v1055 : List ℤ := eval% Generator.hintUpper 16 1 0 5 5
theorem p1055 : page 1 0 5 5 = v1055 := by decide +kernel
def v1056 : List ℤ := eval% Generator.hintUpper 16 1 0 5 6
theorem p1056 : page 1 0 5 6 = v1056 := by decide +kernel
def v1057 : List ℤ := eval% Generator.hintUpper 16 1 0 5 7
theorem p1057 : page 1 0 5 7 = v1057 := by decide +kernel
def a105 : List ℤ := eval% stack 0 [v1050,v1051,v1052,v1053,v1054,v1055,v1056,v1057]
theorem b105 : band 1 0 5 = a105 := by
  change stack 0 [page 1 0 5 0,page 1 0 5 1,page 1 0 5 2,page 1 0 5 3,page 1 0 5 4,page 1 0 5 5,page 1 0 5 6,page 1 0 5 7] = _
  rw [p1050,p1051,p1052,p1053,p1054,p1055,p1056,p1057]
  decide +kernel
#print axioms b105
end Uniform2754.Small.Digits.Upper
