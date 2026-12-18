import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3030 : List ℤ := eval% Generator.hintUpper 64 1 0 3 0
theorem p3030 : page 3 0 3 0 = v3030 := by decide +kernel
def v3031 : List ℤ := eval% Generator.hintUpper 64 1 0 3 1
theorem p3031 : page 3 0 3 1 = v3031 := by decide +kernel
def v3032 : List ℤ := eval% Generator.hintUpper 64 1 0 3 2
theorem p3032 : page 3 0 3 2 = v3032 := by decide +kernel
def v3033 : List ℤ := eval% Generator.hintUpper 64 1 0 3 3
theorem p3033 : page 3 0 3 3 = v3033 := by decide +kernel
def v3034 : List ℤ := eval% Generator.hintUpper 64 1 0 3 4
theorem p3034 : page 3 0 3 4 = v3034 := by decide +kernel
def v3035 : List ℤ := eval% Generator.hintUpper 64 1 0 3 5
theorem p3035 : page 3 0 3 5 = v3035 := by decide +kernel
def v3036 : List ℤ := eval% Generator.hintUpper 64 1 0 3 6
theorem p3036 : page 3 0 3 6 = v3036 := by decide +kernel
def v3037 : List ℤ := eval% Generator.hintUpper 64 1 0 3 7
theorem p3037 : page 3 0 3 7 = v3037 := by decide +kernel
def a303 : List ℤ := eval% stack 0 [v3030,v3031,v3032,v3033,v3034,v3035,v3036,v3037]
theorem b303 : band 3 0 3 = a303 := by
  change stack 0 [page 3 0 3 0,page 3 0 3 1,page 3 0 3 2,page 3 0 3 3,page 3 0 3 4,page 3 0 3 5,page 3 0 3 6,page 3 0 3 7] = _
  rw [p3030,p3031,p3032,p3033,p3034,p3035,p3036,p3037]
  decide +kernel
#print axioms b303
end Uniform2754.Small.Digits.Upper
