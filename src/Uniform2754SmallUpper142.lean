import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1420 : List ℤ := eval% Generator.hintUpper 16 1 4 2 0
theorem p1420 : page 1 4 2 0 = v1420 := by decide +kernel
def v1421 : List ℤ := eval% Generator.hintUpper 16 1 4 2 1
theorem p1421 : page 1 4 2 1 = v1421 := by decide +kernel
def v1422 : List ℤ := eval% Generator.hintUpper 16 1 4 2 2
theorem p1422 : page 1 4 2 2 = v1422 := by decide +kernel
def v1423 : List ℤ := eval% Generator.hintUpper 16 1 4 2 3
theorem p1423 : page 1 4 2 3 = v1423 := by decide +kernel
def v1424 : List ℤ := eval% Generator.hintUpper 16 1 4 2 4
theorem p1424 : page 1 4 2 4 = v1424 := by decide +kernel
def v1425 : List ℤ := eval% Generator.hintUpper 16 1 4 2 5
theorem p1425 : page 1 4 2 5 = v1425 := by decide +kernel
def v1426 : List ℤ := eval% Generator.hintUpper 16 1 4 2 6
theorem p1426 : page 1 4 2 6 = v1426 := by decide +kernel
def v1427 : List ℤ := eval% Generator.hintUpper 16 1 4 2 7
theorem p1427 : page 1 4 2 7 = v1427 := by decide +kernel
def a142 : List ℤ := eval% stack 4 [v1420,v1421,v1422,v1423,v1424,v1425,v1426,v1427]
theorem b142 : band 1 4 2 = a142 := by
  change stack 4 [page 1 4 2 0,page 1 4 2 1,page 1 4 2 2,page 1 4 2 3,page 1 4 2 4,page 1 4 2 5,page 1 4 2 6,page 1 4 2 7] = _
  rw [p1420,p1421,p1422,p1423,p1424,p1425,p1426,p1427]
  decide +kernel
#print axioms b142
end Uniform2754.Small.Digits.Upper
