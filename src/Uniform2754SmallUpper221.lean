import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2210 : List ℤ := eval% Generator.hintUpper 32 1 2 1 0
theorem p2210 : page 2 2 1 0 = v2210 := by decide +kernel
def v2211 : List ℤ := eval% Generator.hintUpper 32 1 2 1 1
theorem p2211 : page 2 2 1 1 = v2211 := by decide +kernel
def v2212 : List ℤ := eval% Generator.hintUpper 32 1 2 1 2
theorem p2212 : page 2 2 1 2 = v2212 := by decide +kernel
def v2213 : List ℤ := eval% Generator.hintUpper 32 1 2 1 3
theorem p2213 : page 2 2 1 3 = v2213 := by decide +kernel
def v2214 : List ℤ := eval% Generator.hintUpper 32 1 2 1 4
theorem p2214 : page 2 2 1 4 = v2214 := by decide +kernel
def v2215 : List ℤ := eval% Generator.hintUpper 32 1 2 1 5
theorem p2215 : page 2 2 1 5 = v2215 := by decide +kernel
def v2216 : List ℤ := eval% Generator.hintUpper 32 1 2 1 6
theorem p2216 : page 2 2 1 6 = v2216 := by decide +kernel
def v2217 : List ℤ := eval% Generator.hintUpper 32 1 2 1 7
theorem p2217 : page 2 2 1 7 = v2217 := by decide +kernel
def a221 : List ℤ := eval% stack 2 [v2210,v2211,v2212,v2213,v2214,v2215,v2216,v2217]
theorem b221 : band 2 2 1 = a221 := by
  change stack 2 [page 2 2 1 0,page 2 2 1 1,page 2 2 1 2,page 2 2 1 3,page 2 2 1 4,page 2 2 1 5,page 2 2 1 6,page 2 2 1 7] = _
  rw [p2210,p2211,p2212,p2213,p2214,p2215,p2216,p2217]
  decide +kernel
#print axioms b221
end Uniform2754.Small.Digits.Upper
