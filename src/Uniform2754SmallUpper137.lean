import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1370 : List ℤ := eval% Generator.hintUpper 16 1 3 7 0
theorem p1370 : page 1 3 7 0 = v1370 := by decide +kernel
def v1371 : List ℤ := eval% Generator.hintUpper 16 1 3 7 1
theorem p1371 : page 1 3 7 1 = v1371 := by decide +kernel
def v1372 : List ℤ := eval% Generator.hintUpper 16 1 3 7 2
theorem p1372 : page 1 3 7 2 = v1372 := by decide +kernel
def v1373 : List ℤ := eval% Generator.hintUpper 16 1 3 7 3
theorem p1373 : page 1 3 7 3 = v1373 := by decide +kernel
def v1374 : List ℤ := eval% Generator.hintUpper 16 1 3 7 4
theorem p1374 : page 1 3 7 4 = v1374 := by decide +kernel
def v1375 : List ℤ := eval% Generator.hintUpper 16 1 3 7 5
theorem p1375 : page 1 3 7 5 = v1375 := by decide +kernel
def v1376 : List ℤ := eval% Generator.hintUpper 16 1 3 7 6
theorem p1376 : page 1 3 7 6 = v1376 := by decide +kernel
def v1377 : List ℤ := eval% Generator.hintUpper 16 1 3 7 7
theorem p1377 : page 1 3 7 7 = v1377 := by decide +kernel
def a137 : List ℤ := eval% stack 3 [v1370,v1371,v1372,v1373,v1374,v1375,v1376,v1377]
theorem b137 : band 1 3 7 = a137 := by
  change stack 3 [page 1 3 7 0,page 1 3 7 1,page 1 3 7 2,page 1 3 7 3,page 1 3 7 4,page 1 3 7 5,page 1 3 7 6,page 1 3 7 7] = _
  rw [p1370,p1371,p1372,p1373,p1374,p1375,p1376,p1377]
  decide +kernel
#print axioms b137
end Uniform2754.Small.Digits.Upper
