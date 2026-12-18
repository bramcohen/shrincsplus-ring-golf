import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1270 : List ℤ := eval% Generator.hintUpper 16 1 2 7 0
theorem p1270 : page 1 2 7 0 = v1270 := by decide +kernel
def v1271 : List ℤ := eval% Generator.hintUpper 16 1 2 7 1
theorem p1271 : page 1 2 7 1 = v1271 := by decide +kernel
def v1272 : List ℤ := eval% Generator.hintUpper 16 1 2 7 2
theorem p1272 : page 1 2 7 2 = v1272 := by decide +kernel
def v1273 : List ℤ := eval% Generator.hintUpper 16 1 2 7 3
theorem p1273 : page 1 2 7 3 = v1273 := by decide +kernel
def v1274 : List ℤ := eval% Generator.hintUpper 16 1 2 7 4
theorem p1274 : page 1 2 7 4 = v1274 := by decide +kernel
def v1275 : List ℤ := eval% Generator.hintUpper 16 1 2 7 5
theorem p1275 : page 1 2 7 5 = v1275 := by decide +kernel
def v1276 : List ℤ := eval% Generator.hintUpper 16 1 2 7 6
theorem p1276 : page 1 2 7 6 = v1276 := by decide +kernel
def v1277 : List ℤ := eval% Generator.hintUpper 16 1 2 7 7
theorem p1277 : page 1 2 7 7 = v1277 := by decide +kernel
def a127 : List ℤ := eval% stack 2 [v1270,v1271,v1272,v1273,v1274,v1275,v1276,v1277]
theorem b127 : band 1 2 7 = a127 := by
  change stack 2 [page 1 2 7 0,page 1 2 7 1,page 1 2 7 2,page 1 2 7 3,page 1 2 7 4,page 1 2 7 5,page 1 2 7 6,page 1 2 7 7] = _
  rw [p1270,p1271,p1272,p1273,p1274,p1275,p1276,p1277]
  decide +kernel
#print axioms b127
end Uniform2754.Small.Digits.Upper
