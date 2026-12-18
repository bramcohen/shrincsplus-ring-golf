import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3240 : List ℤ := eval% Generator.hintUpper 64 1 2 4 0
theorem p3240 : page 3 2 4 0 = v3240 := by decide +kernel
def v3241 : List ℤ := eval% Generator.hintUpper 64 1 2 4 1
theorem p3241 : page 3 2 4 1 = v3241 := by decide +kernel
def v3242 : List ℤ := eval% Generator.hintUpper 64 1 2 4 2
theorem p3242 : page 3 2 4 2 = v3242 := by decide +kernel
def v3243 : List ℤ := eval% Generator.hintUpper 64 1 2 4 3
theorem p3243 : page 3 2 4 3 = v3243 := by decide +kernel
def v3244 : List ℤ := eval% Generator.hintUpper 64 1 2 4 4
theorem p3244 : page 3 2 4 4 = v3244 := by decide +kernel
def v3245 : List ℤ := eval% Generator.hintUpper 64 1 2 4 5
theorem p3245 : page 3 2 4 5 = v3245 := by decide +kernel
def v3246 : List ℤ := eval% Generator.hintUpper 64 1 2 4 6
theorem p3246 : page 3 2 4 6 = v3246 := by decide +kernel
def v3247 : List ℤ := eval% Generator.hintUpper 64 1 2 4 7
theorem p3247 : page 3 2 4 7 = v3247 := by decide +kernel
def a324 : List ℤ := eval% stack 2 [v3240,v3241,v3242,v3243,v3244,v3245,v3246,v3247]
theorem b324 : band 3 2 4 = a324 := by
  change stack 2 [page 3 2 4 0,page 3 2 4 1,page 3 2 4 2,page 3 2 4 3,page 3 2 4 4,page 3 2 4 5,page 3 2 4 6,page 3 2 4 7] = _
  rw [p3240,p3241,p3242,p3243,p3244,p3245,p3246,p3247]
  decide +kernel
#print axioms b324
end Uniform2754.Small.Digits.Upper
