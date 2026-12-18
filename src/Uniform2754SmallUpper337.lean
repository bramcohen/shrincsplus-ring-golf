import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3370 : List ℤ := eval% Generator.hintUpper 64 1 3 7 0
theorem p3370 : page 3 3 7 0 = v3370 := by decide +kernel
def v3371 : List ℤ := eval% Generator.hintUpper 64 1 3 7 1
theorem p3371 : page 3 3 7 1 = v3371 := by decide +kernel
def v3372 : List ℤ := eval% Generator.hintUpper 64 1 3 7 2
theorem p3372 : page 3 3 7 2 = v3372 := by decide +kernel
def v3373 : List ℤ := eval% Generator.hintUpper 64 1 3 7 3
theorem p3373 : page 3 3 7 3 = v3373 := by decide +kernel
def v3374 : List ℤ := eval% Generator.hintUpper 64 1 3 7 4
theorem p3374 : page 3 3 7 4 = v3374 := by decide +kernel
def v3375 : List ℤ := eval% Generator.hintUpper 64 1 3 7 5
theorem p3375 : page 3 3 7 5 = v3375 := by decide +kernel
def v3376 : List ℤ := eval% Generator.hintUpper 64 1 3 7 6
theorem p3376 : page 3 3 7 6 = v3376 := by decide +kernel
def v3377 : List ℤ := eval% Generator.hintUpper 64 1 3 7 7
theorem p3377 : page 3 3 7 7 = v3377 := by decide +kernel
def a337 : List ℤ := eval% stack 3 [v3370,v3371,v3372,v3373,v3374,v3375,v3376,v3377]
theorem b337 : band 3 3 7 = a337 := by
  change stack 3 [page 3 3 7 0,page 3 3 7 1,page 3 3 7 2,page 3 3 7 3,page 3 3 7 4,page 3 3 7 5,page 3 3 7 6,page 3 3 7 7] = _
  rw [p3370,p3371,p3372,p3373,p3374,p3375,p3376,p3377]
  decide +kernel
#print axioms b337
end Uniform2754.Small.Digits.Upper
