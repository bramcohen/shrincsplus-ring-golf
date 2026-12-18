import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3440 : List ℤ := eval% Generator.hintUpper 64 1 4 4 0
theorem p3440 : page 3 4 4 0 = v3440 := by decide +kernel
def v3441 : List ℤ := eval% Generator.hintUpper 64 1 4 4 1
theorem p3441 : page 3 4 4 1 = v3441 := by decide +kernel
def v3442 : List ℤ := eval% Generator.hintUpper 64 1 4 4 2
theorem p3442 : page 3 4 4 2 = v3442 := by decide +kernel
def v3443 : List ℤ := eval% Generator.hintUpper 64 1 4 4 3
theorem p3443 : page 3 4 4 3 = v3443 := by decide +kernel
def v3444 : List ℤ := eval% Generator.hintUpper 64 1 4 4 4
theorem p3444 : page 3 4 4 4 = v3444 := by decide +kernel
def v3445 : List ℤ := eval% Generator.hintUpper 64 1 4 4 5
theorem p3445 : page 3 4 4 5 = v3445 := by decide +kernel
def v3446 : List ℤ := eval% Generator.hintUpper 64 1 4 4 6
theorem p3446 : page 3 4 4 6 = v3446 := by decide +kernel
def v3447 : List ℤ := eval% Generator.hintUpper 64 1 4 4 7
theorem p3447 : page 3 4 4 7 = v3447 := by decide +kernel
def a344 : List ℤ := eval% stack 4 [v3440,v3441,v3442,v3443,v3444,v3445,v3446,v3447]
theorem b344 : band 3 4 4 = a344 := by
  change stack 4 [page 3 4 4 0,page 3 4 4 1,page 3 4 4 2,page 3 4 4 3,page 3 4 4 4,page 3 4 4 5,page 3 4 4 6,page 3 4 4 7] = _
  rw [p3440,p3441,p3442,p3443,p3444,p3445,p3446,p3447]
  decide +kernel
#print axioms b344
end Uniform2754.Small.Digits.Upper
