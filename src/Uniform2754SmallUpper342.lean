import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3420 : List ℤ := eval% Generator.hintUpper 64 1 4 2 0
theorem p3420 : page 3 4 2 0 = v3420 := by decide +kernel
def v3421 : List ℤ := eval% Generator.hintUpper 64 1 4 2 1
theorem p3421 : page 3 4 2 1 = v3421 := by decide +kernel
def v3422 : List ℤ := eval% Generator.hintUpper 64 1 4 2 2
theorem p3422 : page 3 4 2 2 = v3422 := by decide +kernel
def v3423 : List ℤ := eval% Generator.hintUpper 64 1 4 2 3
theorem p3423 : page 3 4 2 3 = v3423 := by decide +kernel
def v3424 : List ℤ := eval% Generator.hintUpper 64 1 4 2 4
theorem p3424 : page 3 4 2 4 = v3424 := by decide +kernel
def v3425 : List ℤ := eval% Generator.hintUpper 64 1 4 2 5
theorem p3425 : page 3 4 2 5 = v3425 := by decide +kernel
def v3426 : List ℤ := eval% Generator.hintUpper 64 1 4 2 6
theorem p3426 : page 3 4 2 6 = v3426 := by decide +kernel
def v3427 : List ℤ := eval% Generator.hintUpper 64 1 4 2 7
theorem p3427 : page 3 4 2 7 = v3427 := by decide +kernel
def a342 : List ℤ := eval% stack 4 [v3420,v3421,v3422,v3423,v3424,v3425,v3426,v3427]
theorem b342 : band 3 4 2 = a342 := by
  change stack 4 [page 3 4 2 0,page 3 4 2 1,page 3 4 2 2,page 3 4 2 3,page 3 4 2 4,page 3 4 2 5,page 3 4 2 6,page 3 4 2 7] = _
  rw [p3420,p3421,p3422,p3423,p3424,p3425,p3426,p3427]
  decide +kernel
#print axioms b342
end Uniform2754.Small.Digits.Upper
