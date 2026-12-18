import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1430 : List ℤ := eval% Generator.hintUpper 16 1 4 3 0
theorem p1430 : page 1 4 3 0 = v1430 := by decide +kernel
def v1431 : List ℤ := eval% Generator.hintUpper 16 1 4 3 1
theorem p1431 : page 1 4 3 1 = v1431 := by decide +kernel
def v1432 : List ℤ := eval% Generator.hintUpper 16 1 4 3 2
theorem p1432 : page 1 4 3 2 = v1432 := by decide +kernel
def v1433 : List ℤ := eval% Generator.hintUpper 16 1 4 3 3
theorem p1433 : page 1 4 3 3 = v1433 := by decide +kernel
def v1434 : List ℤ := eval% Generator.hintUpper 16 1 4 3 4
theorem p1434 : page 1 4 3 4 = v1434 := by decide +kernel
def v1435 : List ℤ := eval% Generator.hintUpper 16 1 4 3 5
theorem p1435 : page 1 4 3 5 = v1435 := by decide +kernel
def v1436 : List ℤ := eval% Generator.hintUpper 16 1 4 3 6
theorem p1436 : page 1 4 3 6 = v1436 := by decide +kernel
def v1437 : List ℤ := eval% Generator.hintUpper 16 1 4 3 7
theorem p1437 : page 1 4 3 7 = v1437 := by decide +kernel
def a143 : List ℤ := eval% stack 4 [v1430,v1431,v1432,v1433,v1434,v1435,v1436,v1437]
theorem b143 : band 1 4 3 = a143 := by
  change stack 4 [page 1 4 3 0,page 1 4 3 1,page 1 4 3 2,page 1 4 3 3,page 1 4 3 4,page 1 4 3 5,page 1 4 3 6,page 1 4 3 7] = _
  rw [p1430,p1431,p1432,p1433,p1434,p1435,p1436,p1437]
  decide +kernel
#print axioms b143
end Uniform2754.Small.Digits.Upper
