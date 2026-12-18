import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2030 : List ℤ := eval% Generator.hintUpper 32 1 0 3 0
theorem p2030 : page 2 0 3 0 = v2030 := by decide +kernel
def v2031 : List ℤ := eval% Generator.hintUpper 32 1 0 3 1
theorem p2031 : page 2 0 3 1 = v2031 := by decide +kernel
def v2032 : List ℤ := eval% Generator.hintUpper 32 1 0 3 2
theorem p2032 : page 2 0 3 2 = v2032 := by decide +kernel
def v2033 : List ℤ := eval% Generator.hintUpper 32 1 0 3 3
theorem p2033 : page 2 0 3 3 = v2033 := by decide +kernel
def v2034 : List ℤ := eval% Generator.hintUpper 32 1 0 3 4
theorem p2034 : page 2 0 3 4 = v2034 := by decide +kernel
def v2035 : List ℤ := eval% Generator.hintUpper 32 1 0 3 5
theorem p2035 : page 2 0 3 5 = v2035 := by decide +kernel
def v2036 : List ℤ := eval% Generator.hintUpper 32 1 0 3 6
theorem p2036 : page 2 0 3 6 = v2036 := by decide +kernel
def v2037 : List ℤ := eval% Generator.hintUpper 32 1 0 3 7
theorem p2037 : page 2 0 3 7 = v2037 := by decide +kernel
def a203 : List ℤ := eval% stack 0 [v2030,v2031,v2032,v2033,v2034,v2035,v2036,v2037]
theorem b203 : band 2 0 3 = a203 := by
  change stack 0 [page 2 0 3 0,page 2 0 3 1,page 2 0 3 2,page 2 0 3 3,page 2 0 3 4,page 2 0 3 5,page 2 0 3 6,page 2 0 3 7] = _
  rw [p2030,p2031,p2032,p2033,p2034,p2035,p2036,p2037]
  decide +kernel
#print axioms b203
end Uniform2754.Small.Digits.Upper
