import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1230 : List ℤ := eval% Generator.hintUpper 16 1 2 3 0
theorem p1230 : page 1 2 3 0 = v1230 := by decide +kernel
def v1231 : List ℤ := eval% Generator.hintUpper 16 1 2 3 1
theorem p1231 : page 1 2 3 1 = v1231 := by decide +kernel
def v1232 : List ℤ := eval% Generator.hintUpper 16 1 2 3 2
theorem p1232 : page 1 2 3 2 = v1232 := by decide +kernel
def v1233 : List ℤ := eval% Generator.hintUpper 16 1 2 3 3
theorem p1233 : page 1 2 3 3 = v1233 := by decide +kernel
def v1234 : List ℤ := eval% Generator.hintUpper 16 1 2 3 4
theorem p1234 : page 1 2 3 4 = v1234 := by decide +kernel
def v1235 : List ℤ := eval% Generator.hintUpper 16 1 2 3 5
theorem p1235 : page 1 2 3 5 = v1235 := by decide +kernel
def v1236 : List ℤ := eval% Generator.hintUpper 16 1 2 3 6
theorem p1236 : page 1 2 3 6 = v1236 := by decide +kernel
def v1237 : List ℤ := eval% Generator.hintUpper 16 1 2 3 7
theorem p1237 : page 1 2 3 7 = v1237 := by decide +kernel
def a123 : List ℤ := eval% stack 2 [v1230,v1231,v1232,v1233,v1234,v1235,v1236,v1237]
theorem b123 : band 1 2 3 = a123 := by
  change stack 2 [page 1 2 3 0,page 1 2 3 1,page 1 2 3 2,page 1 2 3 3,page 1 2 3 4,page 1 2 3 5,page 1 2 3 6,page 1 2 3 7] = _
  rw [p1230,p1231,p1232,p1233,p1234,p1235,p1236,p1237]
  decide +kernel
#print axioms b123
end Uniform2754.Small.Digits.Upper
