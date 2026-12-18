import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1200 : List ℤ := eval% Generator.hintUpper 16 1 2 0 0
theorem p1200 : page 1 2 0 0 = v1200 := by decide +kernel
def v1201 : List ℤ := eval% Generator.hintUpper 16 1 2 0 1
theorem p1201 : page 1 2 0 1 = v1201 := by decide +kernel
def v1202 : List ℤ := eval% Generator.hintUpper 16 1 2 0 2
theorem p1202 : page 1 2 0 2 = v1202 := by decide +kernel
def v1203 : List ℤ := eval% Generator.hintUpper 16 1 2 0 3
theorem p1203 : page 1 2 0 3 = v1203 := by decide +kernel
def v1204 : List ℤ := eval% Generator.hintUpper 16 1 2 0 4
theorem p1204 : page 1 2 0 4 = v1204 := by decide +kernel
def v1205 : List ℤ := eval% Generator.hintUpper 16 1 2 0 5
theorem p1205 : page 1 2 0 5 = v1205 := by decide +kernel
def v1206 : List ℤ := eval% Generator.hintUpper 16 1 2 0 6
theorem p1206 : page 1 2 0 6 = v1206 := by decide +kernel
def v1207 : List ℤ := eval% Generator.hintUpper 16 1 2 0 7
theorem p1207 : page 1 2 0 7 = v1207 := by decide +kernel
def a120 : List ℤ := eval% stack 2 [v1200,v1201,v1202,v1203,v1204,v1205,v1206,v1207]
theorem b120 : band 1 2 0 = a120 := by
  change stack 2 [page 1 2 0 0,page 1 2 0 1,page 1 2 0 2,page 1 2 0 3,page 1 2 0 4,page 1 2 0 5,page 1 2 0 6,page 1 2 0 7] = _
  rw [p1200,p1201,p1202,p1203,p1204,p1205,p1206,p1207]
  decide +kernel
#print axioms b120
end Uniform2754.Small.Digits.Upper
