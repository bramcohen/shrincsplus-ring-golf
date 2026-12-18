import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3460 : List ℤ := eval% Generator.hintUpper 64 1 4 6 0
theorem p3460 : page 3 4 6 0 = v3460 := by decide +kernel
def v3461 : List ℤ := eval% Generator.hintUpper 64 1 4 6 1
theorem p3461 : page 3 4 6 1 = v3461 := by decide +kernel
def v3462 : List ℤ := eval% Generator.hintUpper 64 1 4 6 2
theorem p3462 : page 3 4 6 2 = v3462 := by decide +kernel
def v3463 : List ℤ := eval% Generator.hintUpper 64 1 4 6 3
theorem p3463 : page 3 4 6 3 = v3463 := by decide +kernel
def v3464 : List ℤ := eval% Generator.hintUpper 64 1 4 6 4
theorem p3464 : page 3 4 6 4 = v3464 := by decide +kernel
def v3465 : List ℤ := eval% Generator.hintUpper 64 1 4 6 5
theorem p3465 : page 3 4 6 5 = v3465 := by decide +kernel
def v3466 : List ℤ := eval% Generator.hintUpper 64 1 4 6 6
theorem p3466 : page 3 4 6 6 = v3466 := by decide +kernel
def v3467 : List ℤ := eval% Generator.hintUpper 64 1 4 6 7
theorem p3467 : page 3 4 6 7 = v3467 := by decide +kernel
def a346 : List ℤ := eval% stack 4 [v3460,v3461,v3462,v3463,v3464,v3465,v3466,v3467]
theorem b346 : band 3 4 6 = a346 := by
  change stack 4 [page 3 4 6 0,page 3 4 6 1,page 3 4 6 2,page 3 4 6 3,page 3 4 6 4,page 3 4 6 5,page 3 4 6 6,page 3 4 6 7] = _
  rw [p3460,p3461,p3462,p3463,p3464,p3465,p3466,p3467]
  decide +kernel
#print axioms b346
end Uniform2754.Small.Digits.Upper
