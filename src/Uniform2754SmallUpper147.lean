import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1470 : List ℤ := eval% Generator.hintUpper 16 1 4 7 0
theorem p1470 : page 1 4 7 0 = v1470 := by decide +kernel
def v1471 : List ℤ := eval% Generator.hintUpper 16 1 4 7 1
theorem p1471 : page 1 4 7 1 = v1471 := by decide +kernel
def v1472 : List ℤ := eval% Generator.hintUpper 16 1 4 7 2
theorem p1472 : page 1 4 7 2 = v1472 := by decide +kernel
def v1473 : List ℤ := eval% Generator.hintUpper 16 1 4 7 3
theorem p1473 : page 1 4 7 3 = v1473 := by decide +kernel
def v1474 : List ℤ := eval% Generator.hintUpper 16 1 4 7 4
theorem p1474 : page 1 4 7 4 = v1474 := by decide +kernel
def v1475 : List ℤ := eval% Generator.hintUpper 16 1 4 7 5
theorem p1475 : page 1 4 7 5 = v1475 := by decide +kernel
def v1476 : List ℤ := eval% Generator.hintUpper 16 1 4 7 6
theorem p1476 : page 1 4 7 6 = v1476 := by decide +kernel
def v1477 : List ℤ := eval% Generator.hintUpper 16 1 4 7 7
theorem p1477 : page 1 4 7 7 = v1477 := by decide +kernel
def a147 : List ℤ := eval% stack 4 [v1470,v1471,v1472,v1473,v1474,v1475,v1476,v1477]
theorem b147 : band 1 4 7 = a147 := by
  change stack 4 [page 1 4 7 0,page 1 4 7 1,page 1 4 7 2,page 1 4 7 3,page 1 4 7 4,page 1 4 7 5,page 1 4 7 6,page 1 4 7 7] = _
  rw [p1470,p1471,p1472,p1473,p1474,p1475,p1476,p1477]
  decide +kernel
#print axioms b147
end Uniform2754.Small.Digits.Upper
