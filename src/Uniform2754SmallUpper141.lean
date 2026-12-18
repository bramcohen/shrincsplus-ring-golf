import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1410 : List ℤ := eval% Generator.hintUpper 16 1 4 1 0
theorem p1410 : page 1 4 1 0 = v1410 := by decide +kernel
def v1411 : List ℤ := eval% Generator.hintUpper 16 1 4 1 1
theorem p1411 : page 1 4 1 1 = v1411 := by decide +kernel
def v1412 : List ℤ := eval% Generator.hintUpper 16 1 4 1 2
theorem p1412 : page 1 4 1 2 = v1412 := by decide +kernel
def v1413 : List ℤ := eval% Generator.hintUpper 16 1 4 1 3
theorem p1413 : page 1 4 1 3 = v1413 := by decide +kernel
def v1414 : List ℤ := eval% Generator.hintUpper 16 1 4 1 4
theorem p1414 : page 1 4 1 4 = v1414 := by decide +kernel
def v1415 : List ℤ := eval% Generator.hintUpper 16 1 4 1 5
theorem p1415 : page 1 4 1 5 = v1415 := by decide +kernel
def v1416 : List ℤ := eval% Generator.hintUpper 16 1 4 1 6
theorem p1416 : page 1 4 1 6 = v1416 := by decide +kernel
def v1417 : List ℤ := eval% Generator.hintUpper 16 1 4 1 7
theorem p1417 : page 1 4 1 7 = v1417 := by decide +kernel
def a141 : List ℤ := eval% stack 4 [v1410,v1411,v1412,v1413,v1414,v1415,v1416,v1417]
theorem b141 : band 1 4 1 = a141 := by
  change stack 4 [page 1 4 1 0,page 1 4 1 1,page 1 4 1 2,page 1 4 1 3,page 1 4 1 4,page 1 4 1 5,page 1 4 1 6,page 1 4 1 7] = _
  rw [p1410,p1411,p1412,p1413,p1414,p1415,p1416,p1417]
  decide +kernel
#print axioms b141
end Uniform2754.Small.Digits.Upper
