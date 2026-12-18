import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3040 : List ℤ := eval% Generator.hintUpper 64 1 0 4 0
theorem p3040 : page 3 0 4 0 = v3040 := by decide +kernel
def v3041 : List ℤ := eval% Generator.hintUpper 64 1 0 4 1
theorem p3041 : page 3 0 4 1 = v3041 := by decide +kernel
def v3042 : List ℤ := eval% Generator.hintUpper 64 1 0 4 2
theorem p3042 : page 3 0 4 2 = v3042 := by decide +kernel
def v3043 : List ℤ := eval% Generator.hintUpper 64 1 0 4 3
theorem p3043 : page 3 0 4 3 = v3043 := by decide +kernel
def v3044 : List ℤ := eval% Generator.hintUpper 64 1 0 4 4
theorem p3044 : page 3 0 4 4 = v3044 := by decide +kernel
def v3045 : List ℤ := eval% Generator.hintUpper 64 1 0 4 5
theorem p3045 : page 3 0 4 5 = v3045 := by decide +kernel
def v3046 : List ℤ := eval% Generator.hintUpper 64 1 0 4 6
theorem p3046 : page 3 0 4 6 = v3046 := by decide +kernel
def v3047 : List ℤ := eval% Generator.hintUpper 64 1 0 4 7
theorem p3047 : page 3 0 4 7 = v3047 := by decide +kernel
def a304 : List ℤ := eval% stack 0 [v3040,v3041,v3042,v3043,v3044,v3045,v3046,v3047]
theorem b304 : band 3 0 4 = a304 := by
  change stack 0 [page 3 0 4 0,page 3 0 4 1,page 3 0 4 2,page 3 0 4 3,page 3 0 4 4,page 3 0 4 5,page 3 0 4 6,page 3 0 4 7] = _
  rw [p3040,p3041,p3042,p3043,p3044,p3045,p3046,p3047]
  decide +kernel
#print axioms b304
end Uniform2754.Small.Digits.Upper
