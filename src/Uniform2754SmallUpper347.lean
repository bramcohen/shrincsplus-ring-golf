import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3470 : List ℤ := eval% Generator.hintUpper 64 1 4 7 0
theorem p3470 : page 3 4 7 0 = v3470 := by decide +kernel
def v3471 : List ℤ := eval% Generator.hintUpper 64 1 4 7 1
theorem p3471 : page 3 4 7 1 = v3471 := by decide +kernel
def v3472 : List ℤ := eval% Generator.hintUpper 64 1 4 7 2
theorem p3472 : page 3 4 7 2 = v3472 := by decide +kernel
def v3473 : List ℤ := eval% Generator.hintUpper 64 1 4 7 3
theorem p3473 : page 3 4 7 3 = v3473 := by decide +kernel
def v3474 : List ℤ := eval% Generator.hintUpper 64 1 4 7 4
theorem p3474 : page 3 4 7 4 = v3474 := by decide +kernel
def v3475 : List ℤ := eval% Generator.hintUpper 64 1 4 7 5
theorem p3475 : page 3 4 7 5 = v3475 := by decide +kernel
def v3476 : List ℤ := eval% Generator.hintUpper 64 1 4 7 6
theorem p3476 : page 3 4 7 6 = v3476 := by decide +kernel
def v3477 : List ℤ := eval% Generator.hintUpper 64 1 4 7 7
theorem p3477 : page 3 4 7 7 = v3477 := by decide +kernel
def a347 : List ℤ := eval% stack 4 [v3470,v3471,v3472,v3473,v3474,v3475,v3476,v3477]
theorem b347 : band 3 4 7 = a347 := by
  change stack 4 [page 3 4 7 0,page 3 4 7 1,page 3 4 7 2,page 3 4 7 3,page 3 4 7 4,page 3 4 7 5,page 3 4 7 6,page 3 4 7 7] = _
  rw [p3470,p3471,p3472,p3473,p3474,p3475,p3476,p3477]
  decide +kernel
#print axioms b347
end Uniform2754.Small.Digits.Upper
