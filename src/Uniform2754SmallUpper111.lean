import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1110 : List ℤ := eval% Generator.hintUpper 16 1 1 1 0
theorem p1110 : page 1 1 1 0 = v1110 := by decide +kernel
def v1111 : List ℤ := eval% Generator.hintUpper 16 1 1 1 1
theorem p1111 : page 1 1 1 1 = v1111 := by decide +kernel
def v1112 : List ℤ := eval% Generator.hintUpper 16 1 1 1 2
theorem p1112 : page 1 1 1 2 = v1112 := by decide +kernel
def v1113 : List ℤ := eval% Generator.hintUpper 16 1 1 1 3
theorem p1113 : page 1 1 1 3 = v1113 := by decide +kernel
def v1114 : List ℤ := eval% Generator.hintUpper 16 1 1 1 4
theorem p1114 : page 1 1 1 4 = v1114 := by decide +kernel
def v1115 : List ℤ := eval% Generator.hintUpper 16 1 1 1 5
theorem p1115 : page 1 1 1 5 = v1115 := by decide +kernel
def v1116 : List ℤ := eval% Generator.hintUpper 16 1 1 1 6
theorem p1116 : page 1 1 1 6 = v1116 := by decide +kernel
def v1117 : List ℤ := eval% Generator.hintUpper 16 1 1 1 7
theorem p1117 : page 1 1 1 7 = v1117 := by decide +kernel
def a111 : List ℤ := eval% stack 1 [v1110,v1111,v1112,v1113,v1114,v1115,v1116,v1117]
theorem b111 : band 1 1 1 = a111 := by
  change stack 1 [page 1 1 1 0,page 1 1 1 1,page 1 1 1 2,page 1 1 1 3,page 1 1 1 4,page 1 1 1 5,page 1 1 1 6,page 1 1 1 7] = _
  rw [p1110,p1111,p1112,p1113,p1114,p1115,p1116,p1117]
  decide +kernel
#print axioms b111
end Uniform2754.Small.Digits.Upper
