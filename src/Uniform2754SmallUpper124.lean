import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1240 : List ℤ := eval% Generator.hintUpper 16 1 2 4 0
theorem p1240 : page 1 2 4 0 = v1240 := by decide +kernel
def v1241 : List ℤ := eval% Generator.hintUpper 16 1 2 4 1
theorem p1241 : page 1 2 4 1 = v1241 := by decide +kernel
def v1242 : List ℤ := eval% Generator.hintUpper 16 1 2 4 2
theorem p1242 : page 1 2 4 2 = v1242 := by decide +kernel
def v1243 : List ℤ := eval% Generator.hintUpper 16 1 2 4 3
theorem p1243 : page 1 2 4 3 = v1243 := by decide +kernel
def v1244 : List ℤ := eval% Generator.hintUpper 16 1 2 4 4
theorem p1244 : page 1 2 4 4 = v1244 := by decide +kernel
def v1245 : List ℤ := eval% Generator.hintUpper 16 1 2 4 5
theorem p1245 : page 1 2 4 5 = v1245 := by decide +kernel
def v1246 : List ℤ := eval% Generator.hintUpper 16 1 2 4 6
theorem p1246 : page 1 2 4 6 = v1246 := by decide +kernel
def v1247 : List ℤ := eval% Generator.hintUpper 16 1 2 4 7
theorem p1247 : page 1 2 4 7 = v1247 := by decide +kernel
def a124 : List ℤ := eval% stack 2 [v1240,v1241,v1242,v1243,v1244,v1245,v1246,v1247]
theorem b124 : band 1 2 4 = a124 := by
  change stack 2 [page 1 2 4 0,page 1 2 4 1,page 1 2 4 2,page 1 2 4 3,page 1 2 4 4,page 1 2 4 5,page 1 2 4 6,page 1 2 4 7] = _
  rw [p1240,p1241,p1242,p1243,p1244,p1245,p1246,p1247]
  decide +kernel
#print axioms b124
end Uniform2754.Small.Digits.Upper
