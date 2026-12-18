import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1350 : List ℤ := eval% Generator.hintUpper 16 1 3 5 0
theorem p1350 : page 1 3 5 0 = v1350 := by decide +kernel
def v1351 : List ℤ := eval% Generator.hintUpper 16 1 3 5 1
theorem p1351 : page 1 3 5 1 = v1351 := by decide +kernel
def v1352 : List ℤ := eval% Generator.hintUpper 16 1 3 5 2
theorem p1352 : page 1 3 5 2 = v1352 := by decide +kernel
def v1353 : List ℤ := eval% Generator.hintUpper 16 1 3 5 3
theorem p1353 : page 1 3 5 3 = v1353 := by decide +kernel
def v1354 : List ℤ := eval% Generator.hintUpper 16 1 3 5 4
theorem p1354 : page 1 3 5 4 = v1354 := by decide +kernel
def v1355 : List ℤ := eval% Generator.hintUpper 16 1 3 5 5
theorem p1355 : page 1 3 5 5 = v1355 := by decide +kernel
def v1356 : List ℤ := eval% Generator.hintUpper 16 1 3 5 6
theorem p1356 : page 1 3 5 6 = v1356 := by decide +kernel
def v1357 : List ℤ := eval% Generator.hintUpper 16 1 3 5 7
theorem p1357 : page 1 3 5 7 = v1357 := by decide +kernel
def a135 : List ℤ := eval% stack 3 [v1350,v1351,v1352,v1353,v1354,v1355,v1356,v1357]
theorem b135 : band 1 3 5 = a135 := by
  change stack 3 [page 1 3 5 0,page 1 3 5 1,page 1 3 5 2,page 1 3 5 3,page 1 3 5 4,page 1 3 5 5,page 1 3 5 6,page 1 3 5 7] = _
  rw [p1350,p1351,p1352,p1353,p1354,p1355,p1356,p1357]
  decide +kernel
#print axioms b135
end Uniform2754.Small.Digits.Upper
