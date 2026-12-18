import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1260 : List ℤ := eval% Generator.hintUpper 16 1 2 6 0
theorem p1260 : page 1 2 6 0 = v1260 := by decide +kernel
def v1261 : List ℤ := eval% Generator.hintUpper 16 1 2 6 1
theorem p1261 : page 1 2 6 1 = v1261 := by decide +kernel
def v1262 : List ℤ := eval% Generator.hintUpper 16 1 2 6 2
theorem p1262 : page 1 2 6 2 = v1262 := by decide +kernel
def v1263 : List ℤ := eval% Generator.hintUpper 16 1 2 6 3
theorem p1263 : page 1 2 6 3 = v1263 := by decide +kernel
def v1264 : List ℤ := eval% Generator.hintUpper 16 1 2 6 4
theorem p1264 : page 1 2 6 4 = v1264 := by decide +kernel
def v1265 : List ℤ := eval% Generator.hintUpper 16 1 2 6 5
theorem p1265 : page 1 2 6 5 = v1265 := by decide +kernel
def v1266 : List ℤ := eval% Generator.hintUpper 16 1 2 6 6
theorem p1266 : page 1 2 6 6 = v1266 := by decide +kernel
def v1267 : List ℤ := eval% Generator.hintUpper 16 1 2 6 7
theorem p1267 : page 1 2 6 7 = v1267 := by decide +kernel
def a126 : List ℤ := eval% stack 2 [v1260,v1261,v1262,v1263,v1264,v1265,v1266,v1267]
theorem b126 : band 1 2 6 = a126 := by
  change stack 2 [page 1 2 6 0,page 1 2 6 1,page 1 2 6 2,page 1 2 6 3,page 1 2 6 4,page 1 2 6 5,page 1 2 6 6,page 1 2 6 7] = _
  rw [p1260,p1261,p1262,p1263,p1264,p1265,p1266,p1267]
  decide +kernel
#print axioms b126
end Uniform2754.Small.Digits.Upper
