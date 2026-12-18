import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1450 : List ℤ := eval% Generator.hintUpper 16 1 4 5 0
theorem p1450 : page 1 4 5 0 = v1450 := by decide +kernel
def v1451 : List ℤ := eval% Generator.hintUpper 16 1 4 5 1
theorem p1451 : page 1 4 5 1 = v1451 := by decide +kernel
def v1452 : List ℤ := eval% Generator.hintUpper 16 1 4 5 2
theorem p1452 : page 1 4 5 2 = v1452 := by decide +kernel
def v1453 : List ℤ := eval% Generator.hintUpper 16 1 4 5 3
theorem p1453 : page 1 4 5 3 = v1453 := by decide +kernel
def v1454 : List ℤ := eval% Generator.hintUpper 16 1 4 5 4
theorem p1454 : page 1 4 5 4 = v1454 := by decide +kernel
def v1455 : List ℤ := eval% Generator.hintUpper 16 1 4 5 5
theorem p1455 : page 1 4 5 5 = v1455 := by decide +kernel
def v1456 : List ℤ := eval% Generator.hintUpper 16 1 4 5 6
theorem p1456 : page 1 4 5 6 = v1456 := by decide +kernel
def v1457 : List ℤ := eval% Generator.hintUpper 16 1 4 5 7
theorem p1457 : page 1 4 5 7 = v1457 := by decide +kernel
def a145 : List ℤ := eval% stack 4 [v1450,v1451,v1452,v1453,v1454,v1455,v1456,v1457]
theorem b145 : band 1 4 5 = a145 := by
  change stack 4 [page 1 4 5 0,page 1 4 5 1,page 1 4 5 2,page 1 4 5 3,page 1 4 5 4,page 1 4 5 5,page 1 4 5 6,page 1 4 5 7] = _
  rw [p1450,p1451,p1452,p1453,p1454,p1455,p1456,p1457]
  decide +kernel
#print axioms b145
end Uniform2754.Small.Digits.Upper
