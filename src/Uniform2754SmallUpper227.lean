import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2270 : List ℤ := eval% Generator.hintUpper 32 1 2 7 0
theorem p2270 : page 2 2 7 0 = v2270 := by decide +kernel
def v2271 : List ℤ := eval% Generator.hintUpper 32 1 2 7 1
theorem p2271 : page 2 2 7 1 = v2271 := by decide +kernel
def v2272 : List ℤ := eval% Generator.hintUpper 32 1 2 7 2
theorem p2272 : page 2 2 7 2 = v2272 := by decide +kernel
def v2273 : List ℤ := eval% Generator.hintUpper 32 1 2 7 3
theorem p2273 : page 2 2 7 3 = v2273 := by decide +kernel
def v2274 : List ℤ := eval% Generator.hintUpper 32 1 2 7 4
theorem p2274 : page 2 2 7 4 = v2274 := by decide +kernel
def v2275 : List ℤ := eval% Generator.hintUpper 32 1 2 7 5
theorem p2275 : page 2 2 7 5 = v2275 := by decide +kernel
def v2276 : List ℤ := eval% Generator.hintUpper 32 1 2 7 6
theorem p2276 : page 2 2 7 6 = v2276 := by decide +kernel
def v2277 : List ℤ := eval% Generator.hintUpper 32 1 2 7 7
theorem p2277 : page 2 2 7 7 = v2277 := by decide +kernel
def a227 : List ℤ := eval% stack 2 [v2270,v2271,v2272,v2273,v2274,v2275,v2276,v2277]
theorem b227 : band 2 2 7 = a227 := by
  change stack 2 [page 2 2 7 0,page 2 2 7 1,page 2 2 7 2,page 2 2 7 3,page 2 2 7 4,page 2 2 7 5,page 2 2 7 6,page 2 2 7 7] = _
  rw [p2270,p2271,p2272,p2273,p2274,p2275,p2276,p2277]
  decide +kernel
#print axioms b227
end Uniform2754.Small.Digits.Upper
