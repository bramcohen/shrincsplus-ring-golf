import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1320 : List ℤ := eval% Generator.hintUpper 16 1 3 2 0
theorem p1320 : page 1 3 2 0 = v1320 := by decide +kernel
def v1321 : List ℤ := eval% Generator.hintUpper 16 1 3 2 1
theorem p1321 : page 1 3 2 1 = v1321 := by decide +kernel
def v1322 : List ℤ := eval% Generator.hintUpper 16 1 3 2 2
theorem p1322 : page 1 3 2 2 = v1322 := by decide +kernel
def v1323 : List ℤ := eval% Generator.hintUpper 16 1 3 2 3
theorem p1323 : page 1 3 2 3 = v1323 := by decide +kernel
def v1324 : List ℤ := eval% Generator.hintUpper 16 1 3 2 4
theorem p1324 : page 1 3 2 4 = v1324 := by decide +kernel
def v1325 : List ℤ := eval% Generator.hintUpper 16 1 3 2 5
theorem p1325 : page 1 3 2 5 = v1325 := by decide +kernel
def v1326 : List ℤ := eval% Generator.hintUpper 16 1 3 2 6
theorem p1326 : page 1 3 2 6 = v1326 := by decide +kernel
def v1327 : List ℤ := eval% Generator.hintUpper 16 1 3 2 7
theorem p1327 : page 1 3 2 7 = v1327 := by decide +kernel
def a132 : List ℤ := eval% stack 3 [v1320,v1321,v1322,v1323,v1324,v1325,v1326,v1327]
theorem b132 : band 1 3 2 = a132 := by
  change stack 3 [page 1 3 2 0,page 1 3 2 1,page 1 3 2 2,page 1 3 2 3,page 1 3 2 4,page 1 3 2 5,page 1 3 2 6,page 1 3 2 7] = _
  rw [p1320,p1321,p1322,p1323,p1324,p1325,p1326,p1327]
  decide +kernel
#print axioms b132
end Uniform2754.Small.Digits.Upper
