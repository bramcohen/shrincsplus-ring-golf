import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1100 : List ℤ := eval% Generator.hintUpper 16 1 1 0 0
theorem p1100 : page 1 1 0 0 = v1100 := by decide +kernel
def v1101 : List ℤ := eval% Generator.hintUpper 16 1 1 0 1
theorem p1101 : page 1 1 0 1 = v1101 := by decide +kernel
def v1102 : List ℤ := eval% Generator.hintUpper 16 1 1 0 2
theorem p1102 : page 1 1 0 2 = v1102 := by decide +kernel
def v1103 : List ℤ := eval% Generator.hintUpper 16 1 1 0 3
theorem p1103 : page 1 1 0 3 = v1103 := by decide +kernel
def v1104 : List ℤ := eval% Generator.hintUpper 16 1 1 0 4
theorem p1104 : page 1 1 0 4 = v1104 := by decide +kernel
def v1105 : List ℤ := eval% Generator.hintUpper 16 1 1 0 5
theorem p1105 : page 1 1 0 5 = v1105 := by decide +kernel
def v1106 : List ℤ := eval% Generator.hintUpper 16 1 1 0 6
theorem p1106 : page 1 1 0 6 = v1106 := by decide +kernel
def v1107 : List ℤ := eval% Generator.hintUpper 16 1 1 0 7
theorem p1107 : page 1 1 0 7 = v1107 := by decide +kernel
def a110 : List ℤ := eval% stack 1 [v1100,v1101,v1102,v1103,v1104,v1105,v1106,v1107]
theorem b110 : band 1 1 0 = a110 := by
  change stack 1 [page 1 1 0 0,page 1 1 0 1,page 1 1 0 2,page 1 1 0 3,page 1 1 0 4,page 1 1 0 5,page 1 1 0 6,page 1 1 0 7] = _
  rw [p1100,p1101,p1102,p1103,p1104,p1105,p1106,p1107]
  decide +kernel
#print axioms b110
end Uniform2754.Small.Digits.Upper
