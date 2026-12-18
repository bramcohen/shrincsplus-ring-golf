import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2230 : List ℤ := eval% Generator.hintUpper 32 1 2 3 0
theorem p2230 : page 2 2 3 0 = v2230 := by decide +kernel
def v2231 : List ℤ := eval% Generator.hintUpper 32 1 2 3 1
theorem p2231 : page 2 2 3 1 = v2231 := by decide +kernel
def v2232 : List ℤ := eval% Generator.hintUpper 32 1 2 3 2
theorem p2232 : page 2 2 3 2 = v2232 := by decide +kernel
def v2233 : List ℤ := eval% Generator.hintUpper 32 1 2 3 3
theorem p2233 : page 2 2 3 3 = v2233 := by decide +kernel
def v2234 : List ℤ := eval% Generator.hintUpper 32 1 2 3 4
theorem p2234 : page 2 2 3 4 = v2234 := by decide +kernel
def v2235 : List ℤ := eval% Generator.hintUpper 32 1 2 3 5
theorem p2235 : page 2 2 3 5 = v2235 := by decide +kernel
def v2236 : List ℤ := eval% Generator.hintUpper 32 1 2 3 6
theorem p2236 : page 2 2 3 6 = v2236 := by decide +kernel
def v2237 : List ℤ := eval% Generator.hintUpper 32 1 2 3 7
theorem p2237 : page 2 2 3 7 = v2237 := by decide +kernel
def a223 : List ℤ := eval% stack 2 [v2230,v2231,v2232,v2233,v2234,v2235,v2236,v2237]
theorem b223 : band 2 2 3 = a223 := by
  change stack 2 [page 2 2 3 0,page 2 2 3 1,page 2 2 3 2,page 2 2 3 3,page 2 2 3 4,page 2 2 3 5,page 2 2 3 6,page 2 2 3 7] = _
  rw [p2230,p2231,p2232,p2233,p2234,p2235,p2236,p2237]
  decide +kernel
#print axioms b223
end Uniform2754.Small.Digits.Upper
