import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1460 : List ℤ := eval% Generator.hintUpper 16 1 4 6 0
theorem p1460 : page 1 4 6 0 = v1460 := by decide +kernel
def v1461 : List ℤ := eval% Generator.hintUpper 16 1 4 6 1
theorem p1461 : page 1 4 6 1 = v1461 := by decide +kernel
def v1462 : List ℤ := eval% Generator.hintUpper 16 1 4 6 2
theorem p1462 : page 1 4 6 2 = v1462 := by decide +kernel
def v1463 : List ℤ := eval% Generator.hintUpper 16 1 4 6 3
theorem p1463 : page 1 4 6 3 = v1463 := by decide +kernel
def v1464 : List ℤ := eval% Generator.hintUpper 16 1 4 6 4
theorem p1464 : page 1 4 6 4 = v1464 := by decide +kernel
def v1465 : List ℤ := eval% Generator.hintUpper 16 1 4 6 5
theorem p1465 : page 1 4 6 5 = v1465 := by decide +kernel
def v1466 : List ℤ := eval% Generator.hintUpper 16 1 4 6 6
theorem p1466 : page 1 4 6 6 = v1466 := by decide +kernel
def v1467 : List ℤ := eval% Generator.hintUpper 16 1 4 6 7
theorem p1467 : page 1 4 6 7 = v1467 := by decide +kernel
def a146 : List ℤ := eval% stack 4 [v1460,v1461,v1462,v1463,v1464,v1465,v1466,v1467]
theorem b146 : band 1 4 6 = a146 := by
  change stack 4 [page 1 4 6 0,page 1 4 6 1,page 1 4 6 2,page 1 4 6 3,page 1 4 6 4,page 1 4 6 5,page 1 4 6 6,page 1 4 6 7] = _
  rw [p1460,p1461,p1462,p1463,p1464,p1465,p1466,p1467]
  decide +kernel
#print axioms b146
end Uniform2754.Small.Digits.Upper
