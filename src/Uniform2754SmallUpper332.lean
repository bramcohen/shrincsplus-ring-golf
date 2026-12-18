import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3320 : List ℤ := eval% Generator.hintUpper 64 1 3 2 0
theorem p3320 : page 3 3 2 0 = v3320 := by decide +kernel
def v3321 : List ℤ := eval% Generator.hintUpper 64 1 3 2 1
theorem p3321 : page 3 3 2 1 = v3321 := by decide +kernel
def v3322 : List ℤ := eval% Generator.hintUpper 64 1 3 2 2
theorem p3322 : page 3 3 2 2 = v3322 := by decide +kernel
def v3323 : List ℤ := eval% Generator.hintUpper 64 1 3 2 3
theorem p3323 : page 3 3 2 3 = v3323 := by decide +kernel
def v3324 : List ℤ := eval% Generator.hintUpper 64 1 3 2 4
theorem p3324 : page 3 3 2 4 = v3324 := by decide +kernel
def v3325 : List ℤ := eval% Generator.hintUpper 64 1 3 2 5
theorem p3325 : page 3 3 2 5 = v3325 := by decide +kernel
def v3326 : List ℤ := eval% Generator.hintUpper 64 1 3 2 6
theorem p3326 : page 3 3 2 6 = v3326 := by decide +kernel
def v3327 : List ℤ := eval% Generator.hintUpper 64 1 3 2 7
theorem p3327 : page 3 3 2 7 = v3327 := by decide +kernel
def a332 : List ℤ := eval% stack 3 [v3320,v3321,v3322,v3323,v3324,v3325,v3326,v3327]
theorem b332 : band 3 3 2 = a332 := by
  change stack 3 [page 3 3 2 0,page 3 3 2 1,page 3 3 2 2,page 3 3 2 3,page 3 3 2 4,page 3 3 2 5,page 3 3 2 6,page 3 3 2 7] = _
  rw [p3320,p3321,p3322,p3323,p3324,p3325,p3326,p3327]
  decide +kernel
#print axioms b332
end Uniform2754.Small.Digits.Upper
