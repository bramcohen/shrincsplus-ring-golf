import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1210 : List ℤ := eval% Generator.hintUpper 16 1 2 1 0
theorem p1210 : page 1 2 1 0 = v1210 := by decide +kernel
def v1211 : List ℤ := eval% Generator.hintUpper 16 1 2 1 1
theorem p1211 : page 1 2 1 1 = v1211 := by decide +kernel
def v1212 : List ℤ := eval% Generator.hintUpper 16 1 2 1 2
theorem p1212 : page 1 2 1 2 = v1212 := by decide +kernel
def v1213 : List ℤ := eval% Generator.hintUpper 16 1 2 1 3
theorem p1213 : page 1 2 1 3 = v1213 := by decide +kernel
def v1214 : List ℤ := eval% Generator.hintUpper 16 1 2 1 4
theorem p1214 : page 1 2 1 4 = v1214 := by decide +kernel
def v1215 : List ℤ := eval% Generator.hintUpper 16 1 2 1 5
theorem p1215 : page 1 2 1 5 = v1215 := by decide +kernel
def v1216 : List ℤ := eval% Generator.hintUpper 16 1 2 1 6
theorem p1216 : page 1 2 1 6 = v1216 := by decide +kernel
def v1217 : List ℤ := eval% Generator.hintUpper 16 1 2 1 7
theorem p1217 : page 1 2 1 7 = v1217 := by decide +kernel
def a121 : List ℤ := eval% stack 2 [v1210,v1211,v1212,v1213,v1214,v1215,v1216,v1217]
theorem b121 : band 1 2 1 = a121 := by
  change stack 2 [page 1 2 1 0,page 1 2 1 1,page 1 2 1 2,page 1 2 1 3,page 1 2 1 4,page 1 2 1 5,page 1 2 1 6,page 1 2 1 7] = _
  rw [p1210,p1211,p1212,p1213,p1214,p1215,p1216,p1217]
  decide +kernel
#print axioms b121
end Uniform2754.Small.Digits.Upper
