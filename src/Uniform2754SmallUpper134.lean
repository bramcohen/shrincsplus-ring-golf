import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1340 : List ℤ := eval% Generator.hintUpper 16 1 3 4 0
theorem p1340 : page 1 3 4 0 = v1340 := by decide +kernel
def v1341 : List ℤ := eval% Generator.hintUpper 16 1 3 4 1
theorem p1341 : page 1 3 4 1 = v1341 := by decide +kernel
def v1342 : List ℤ := eval% Generator.hintUpper 16 1 3 4 2
theorem p1342 : page 1 3 4 2 = v1342 := by decide +kernel
def v1343 : List ℤ := eval% Generator.hintUpper 16 1 3 4 3
theorem p1343 : page 1 3 4 3 = v1343 := by decide +kernel
def v1344 : List ℤ := eval% Generator.hintUpper 16 1 3 4 4
theorem p1344 : page 1 3 4 4 = v1344 := by decide +kernel
def v1345 : List ℤ := eval% Generator.hintUpper 16 1 3 4 5
theorem p1345 : page 1 3 4 5 = v1345 := by decide +kernel
def v1346 : List ℤ := eval% Generator.hintUpper 16 1 3 4 6
theorem p1346 : page 1 3 4 6 = v1346 := by decide +kernel
def v1347 : List ℤ := eval% Generator.hintUpper 16 1 3 4 7
theorem p1347 : page 1 3 4 7 = v1347 := by decide +kernel
def a134 : List ℤ := eval% stack 3 [v1340,v1341,v1342,v1343,v1344,v1345,v1346,v1347]
theorem b134 : band 1 3 4 = a134 := by
  change stack 3 [page 1 3 4 0,page 1 3 4 1,page 1 3 4 2,page 1 3 4 3,page 1 3 4 4,page 1 3 4 5,page 1 3 4 6,page 1 3 4 7] = _
  rw [p1340,p1341,p1342,p1343,p1344,p1345,p1346,p1347]
  decide +kernel
#print axioms b134
end Uniform2754.Small.Digits.Upper
