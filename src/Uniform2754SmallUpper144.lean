import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1440 : List ℤ := eval% Generator.hintUpper 16 1 4 4 0
theorem p1440 : page 1 4 4 0 = v1440 := by decide +kernel
def v1441 : List ℤ := eval% Generator.hintUpper 16 1 4 4 1
theorem p1441 : page 1 4 4 1 = v1441 := by decide +kernel
def v1442 : List ℤ := eval% Generator.hintUpper 16 1 4 4 2
theorem p1442 : page 1 4 4 2 = v1442 := by decide +kernel
def v1443 : List ℤ := eval% Generator.hintUpper 16 1 4 4 3
theorem p1443 : page 1 4 4 3 = v1443 := by decide +kernel
def v1444 : List ℤ := eval% Generator.hintUpper 16 1 4 4 4
theorem p1444 : page 1 4 4 4 = v1444 := by decide +kernel
def v1445 : List ℤ := eval% Generator.hintUpper 16 1 4 4 5
theorem p1445 : page 1 4 4 5 = v1445 := by decide +kernel
def v1446 : List ℤ := eval% Generator.hintUpper 16 1 4 4 6
theorem p1446 : page 1 4 4 6 = v1446 := by decide +kernel
def v1447 : List ℤ := eval% Generator.hintUpper 16 1 4 4 7
theorem p1447 : page 1 4 4 7 = v1447 := by decide +kernel
def a144 : List ℤ := eval% stack 4 [v1440,v1441,v1442,v1443,v1444,v1445,v1446,v1447]
theorem b144 : band 1 4 4 = a144 := by
  change stack 4 [page 1 4 4 0,page 1 4 4 1,page 1 4 4 2,page 1 4 4 3,page 1 4 4 4,page 1 4 4 5,page 1 4 4 6,page 1 4 4 7] = _
  rw [p1440,p1441,p1442,p1443,p1444,p1445,p1446,p1447]
  decide +kernel
#print axioms b144
end Uniform2754.Small.Digits.Upper
