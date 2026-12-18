import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2040 : List ℤ := eval% Generator.hintUpper 32 1 0 4 0
theorem p2040 : page 2 0 4 0 = v2040 := by decide +kernel
def v2041 : List ℤ := eval% Generator.hintUpper 32 1 0 4 1
theorem p2041 : page 2 0 4 1 = v2041 := by decide +kernel
def v2042 : List ℤ := eval% Generator.hintUpper 32 1 0 4 2
theorem p2042 : page 2 0 4 2 = v2042 := by decide +kernel
def v2043 : List ℤ := eval% Generator.hintUpper 32 1 0 4 3
theorem p2043 : page 2 0 4 3 = v2043 := by decide +kernel
def v2044 : List ℤ := eval% Generator.hintUpper 32 1 0 4 4
theorem p2044 : page 2 0 4 4 = v2044 := by decide +kernel
def v2045 : List ℤ := eval% Generator.hintUpper 32 1 0 4 5
theorem p2045 : page 2 0 4 5 = v2045 := by decide +kernel
def v2046 : List ℤ := eval% Generator.hintUpper 32 1 0 4 6
theorem p2046 : page 2 0 4 6 = v2046 := by decide +kernel
def v2047 : List ℤ := eval% Generator.hintUpper 32 1 0 4 7
theorem p2047 : page 2 0 4 7 = v2047 := by decide +kernel
def a204 : List ℤ := eval% stack 0 [v2040,v2041,v2042,v2043,v2044,v2045,v2046,v2047]
theorem b204 : band 2 0 4 = a204 := by
  change stack 0 [page 2 0 4 0,page 2 0 4 1,page 2 0 4 2,page 2 0 4 3,page 2 0 4 4,page 2 0 4 5,page 2 0 4 6,page 2 0 4 7] = _
  rw [p2040,p2041,p2042,p2043,p2044,p2045,p2046,p2047]
  decide +kernel
#print axioms b204
end Uniform2754.Small.Digits.Upper
