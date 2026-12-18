import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3270 : List ℤ := eval% Generator.hintUpper 64 1 2 7 0
theorem p3270 : page 3 2 7 0 = v3270 := by decide +kernel
def v3271 : List ℤ := eval% Generator.hintUpper 64 1 2 7 1
theorem p3271 : page 3 2 7 1 = v3271 := by decide +kernel
def v3272 : List ℤ := eval% Generator.hintUpper 64 1 2 7 2
theorem p3272 : page 3 2 7 2 = v3272 := by decide +kernel
def v3273 : List ℤ := eval% Generator.hintUpper 64 1 2 7 3
theorem p3273 : page 3 2 7 3 = v3273 := by decide +kernel
def v3274 : List ℤ := eval% Generator.hintUpper 64 1 2 7 4
theorem p3274 : page 3 2 7 4 = v3274 := by decide +kernel
def v3275 : List ℤ := eval% Generator.hintUpper 64 1 2 7 5
theorem p3275 : page 3 2 7 5 = v3275 := by decide +kernel
def v3276 : List ℤ := eval% Generator.hintUpper 64 1 2 7 6
theorem p3276 : page 3 2 7 6 = v3276 := by decide +kernel
def v3277 : List ℤ := eval% Generator.hintUpper 64 1 2 7 7
theorem p3277 : page 3 2 7 7 = v3277 := by decide +kernel
def a327 : List ℤ := eval% stack 2 [v3270,v3271,v3272,v3273,v3274,v3275,v3276,v3277]
theorem b327 : band 3 2 7 = a327 := by
  change stack 2 [page 3 2 7 0,page 3 2 7 1,page 3 2 7 2,page 3 2 7 3,page 3 2 7 4,page 3 2 7 5,page 3 2 7 6,page 3 2 7 7] = _
  rw [p3270,p3271,p3272,p3273,p3274,p3275,p3276,p3277]
  decide +kernel
#print axioms b327
end Uniform2754.Small.Digits.Upper
