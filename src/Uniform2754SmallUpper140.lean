import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1400 : List ℤ := eval% Generator.hintUpper 16 1 4 0 0
theorem p1400 : page 1 4 0 0 = v1400 := by decide +kernel
def v1401 : List ℤ := eval% Generator.hintUpper 16 1 4 0 1
theorem p1401 : page 1 4 0 1 = v1401 := by decide +kernel
def v1402 : List ℤ := eval% Generator.hintUpper 16 1 4 0 2
theorem p1402 : page 1 4 0 2 = v1402 := by decide +kernel
def v1403 : List ℤ := eval% Generator.hintUpper 16 1 4 0 3
theorem p1403 : page 1 4 0 3 = v1403 := by decide +kernel
def v1404 : List ℤ := eval% Generator.hintUpper 16 1 4 0 4
theorem p1404 : page 1 4 0 4 = v1404 := by decide +kernel
def v1405 : List ℤ := eval% Generator.hintUpper 16 1 4 0 5
theorem p1405 : page 1 4 0 5 = v1405 := by decide +kernel
def v1406 : List ℤ := eval% Generator.hintUpper 16 1 4 0 6
theorem p1406 : page 1 4 0 6 = v1406 := by decide +kernel
def v1407 : List ℤ := eval% Generator.hintUpper 16 1 4 0 7
theorem p1407 : page 1 4 0 7 = v1407 := by decide +kernel
def a140 : List ℤ := eval% stack 4 [v1400,v1401,v1402,v1403,v1404,v1405,v1406,v1407]
theorem b140 : band 1 4 0 = a140 := by
  change stack 4 [page 1 4 0 0,page 1 4 0 1,page 1 4 0 2,page 1 4 0 3,page 1 4 0 4,page 1 4 0 5,page 1 4 0 6,page 1 4 0 7] = _
  rw [p1400,p1401,p1402,p1403,p1404,p1405,p1406,p1407]
  decide +kernel
#print axioms b140
end Uniform2754.Small.Digits.Upper
