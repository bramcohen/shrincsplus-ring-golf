import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2120 : List ℤ := eval% Generator.hintUpper 32 1 1 2 0
theorem p2120 : page 2 1 2 0 = v2120 := by decide +kernel
def v2121 : List ℤ := eval% Generator.hintUpper 32 1 1 2 1
theorem p2121 : page 2 1 2 1 = v2121 := by decide +kernel
def v2122 : List ℤ := eval% Generator.hintUpper 32 1 1 2 2
theorem p2122 : page 2 1 2 2 = v2122 := by decide +kernel
def v2123 : List ℤ := eval% Generator.hintUpper 32 1 1 2 3
theorem p2123 : page 2 1 2 3 = v2123 := by decide +kernel
def v2124 : List ℤ := eval% Generator.hintUpper 32 1 1 2 4
theorem p2124 : page 2 1 2 4 = v2124 := by decide +kernel
def v2125 : List ℤ := eval% Generator.hintUpper 32 1 1 2 5
theorem p2125 : page 2 1 2 5 = v2125 := by decide +kernel
def v2126 : List ℤ := eval% Generator.hintUpper 32 1 1 2 6
theorem p2126 : page 2 1 2 6 = v2126 := by decide +kernel
def v2127 : List ℤ := eval% Generator.hintUpper 32 1 1 2 7
theorem p2127 : page 2 1 2 7 = v2127 := by decide +kernel
def a212 : List ℤ := eval% stack 1 [v2120,v2121,v2122,v2123,v2124,v2125,v2126,v2127]
theorem b212 : band 2 1 2 = a212 := by
  change stack 1 [page 2 1 2 0,page 2 1 2 1,page 2 1 2 2,page 2 1 2 3,page 2 1 2 4,page 2 1 2 5,page 2 1 2 6,page 2 1 2 7] = _
  rw [p2120,p2121,p2122,p2123,p2124,p2125,p2126,p2127]
  decide +kernel
#print axioms b212
end Uniform2754.Small.Digits.Upper
