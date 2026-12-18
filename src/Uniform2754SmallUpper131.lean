import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1310 : List ℤ := eval% Generator.hintUpper 16 1 3 1 0
theorem p1310 : page 1 3 1 0 = v1310 := by decide +kernel
def v1311 : List ℤ := eval% Generator.hintUpper 16 1 3 1 1
theorem p1311 : page 1 3 1 1 = v1311 := by decide +kernel
def v1312 : List ℤ := eval% Generator.hintUpper 16 1 3 1 2
theorem p1312 : page 1 3 1 2 = v1312 := by decide +kernel
def v1313 : List ℤ := eval% Generator.hintUpper 16 1 3 1 3
theorem p1313 : page 1 3 1 3 = v1313 := by decide +kernel
def v1314 : List ℤ := eval% Generator.hintUpper 16 1 3 1 4
theorem p1314 : page 1 3 1 4 = v1314 := by decide +kernel
def v1315 : List ℤ := eval% Generator.hintUpper 16 1 3 1 5
theorem p1315 : page 1 3 1 5 = v1315 := by decide +kernel
def v1316 : List ℤ := eval% Generator.hintUpper 16 1 3 1 6
theorem p1316 : page 1 3 1 6 = v1316 := by decide +kernel
def v1317 : List ℤ := eval% Generator.hintUpper 16 1 3 1 7
theorem p1317 : page 1 3 1 7 = v1317 := by decide +kernel
def a131 : List ℤ := eval% stack 3 [v1310,v1311,v1312,v1313,v1314,v1315,v1316,v1317]
theorem b131 : band 1 3 1 = a131 := by
  change stack 3 [page 1 3 1 0,page 1 3 1 1,page 1 3 1 2,page 1 3 1 3,page 1 3 1 4,page 1 3 1 5,page 1 3 1 6,page 1 3 1 7] = _
  rw [p1310,p1311,p1312,p1313,p1314,p1315,p1316,p1317]
  decide +kernel
#print axioms b131
end Uniform2754.Small.Digits.Upper
