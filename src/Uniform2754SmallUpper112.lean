import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1120 : List ℤ := eval% Generator.hintUpper 16 1 1 2 0
theorem p1120 : page 1 1 2 0 = v1120 := by decide +kernel
def v1121 : List ℤ := eval% Generator.hintUpper 16 1 1 2 1
theorem p1121 : page 1 1 2 1 = v1121 := by decide +kernel
def v1122 : List ℤ := eval% Generator.hintUpper 16 1 1 2 2
theorem p1122 : page 1 1 2 2 = v1122 := by decide +kernel
def v1123 : List ℤ := eval% Generator.hintUpper 16 1 1 2 3
theorem p1123 : page 1 1 2 3 = v1123 := by decide +kernel
def v1124 : List ℤ := eval% Generator.hintUpper 16 1 1 2 4
theorem p1124 : page 1 1 2 4 = v1124 := by decide +kernel
def v1125 : List ℤ := eval% Generator.hintUpper 16 1 1 2 5
theorem p1125 : page 1 1 2 5 = v1125 := by decide +kernel
def v1126 : List ℤ := eval% Generator.hintUpper 16 1 1 2 6
theorem p1126 : page 1 1 2 6 = v1126 := by decide +kernel
def v1127 : List ℤ := eval% Generator.hintUpper 16 1 1 2 7
theorem p1127 : page 1 1 2 7 = v1127 := by decide +kernel
def a112 : List ℤ := eval% stack 1 [v1120,v1121,v1122,v1123,v1124,v1125,v1126,v1127]
theorem b112 : band 1 1 2 = a112 := by
  change stack 1 [page 1 1 2 0,page 1 1 2 1,page 1 1 2 2,page 1 1 2 3,page 1 1 2 4,page 1 1 2 5,page 1 1 2 6,page 1 1 2 7] = _
  rw [p1120,p1121,p1122,p1123,p1124,p1125,p1126,p1127]
  decide +kernel
#print axioms b112
end Uniform2754.Small.Digits.Upper
