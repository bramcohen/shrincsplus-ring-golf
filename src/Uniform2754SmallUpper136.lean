import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1360 : List ℤ := eval% Generator.hintUpper 16 1 3 6 0
theorem p1360 : page 1 3 6 0 = v1360 := by decide +kernel
def v1361 : List ℤ := eval% Generator.hintUpper 16 1 3 6 1
theorem p1361 : page 1 3 6 1 = v1361 := by decide +kernel
def v1362 : List ℤ := eval% Generator.hintUpper 16 1 3 6 2
theorem p1362 : page 1 3 6 2 = v1362 := by decide +kernel
def v1363 : List ℤ := eval% Generator.hintUpper 16 1 3 6 3
theorem p1363 : page 1 3 6 3 = v1363 := by decide +kernel
def v1364 : List ℤ := eval% Generator.hintUpper 16 1 3 6 4
theorem p1364 : page 1 3 6 4 = v1364 := by decide +kernel
def v1365 : List ℤ := eval% Generator.hintUpper 16 1 3 6 5
theorem p1365 : page 1 3 6 5 = v1365 := by decide +kernel
def v1366 : List ℤ := eval% Generator.hintUpper 16 1 3 6 6
theorem p1366 : page 1 3 6 6 = v1366 := by decide +kernel
def v1367 : List ℤ := eval% Generator.hintUpper 16 1 3 6 7
theorem p1367 : page 1 3 6 7 = v1367 := by decide +kernel
def a136 : List ℤ := eval% stack 3 [v1360,v1361,v1362,v1363,v1364,v1365,v1366,v1367]
theorem b136 : band 1 3 6 = a136 := by
  change stack 3 [page 1 3 6 0,page 1 3 6 1,page 1 3 6 2,page 1 3 6 3,page 1 3 6 4,page 1 3 6 5,page 1 3 6 6,page 1 3 6 7] = _
  rw [p1360,p1361,p1362,p1363,p1364,p1365,p1366,p1367]
  decide +kernel
#print axioms b136
end Uniform2754.Small.Digits.Upper
