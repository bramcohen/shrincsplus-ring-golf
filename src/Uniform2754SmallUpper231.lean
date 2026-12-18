import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2310 : List ℤ := eval% Generator.hintUpper 32 1 3 1 0
theorem p2310 : page 2 3 1 0 = v2310 := by decide +kernel
def v2311 : List ℤ := eval% Generator.hintUpper 32 1 3 1 1
theorem p2311 : page 2 3 1 1 = v2311 := by decide +kernel
def v2312 : List ℤ := eval% Generator.hintUpper 32 1 3 1 2
theorem p2312 : page 2 3 1 2 = v2312 := by decide +kernel
def v2313 : List ℤ := eval% Generator.hintUpper 32 1 3 1 3
theorem p2313 : page 2 3 1 3 = v2313 := by decide +kernel
def v2314 : List ℤ := eval% Generator.hintUpper 32 1 3 1 4
theorem p2314 : page 2 3 1 4 = v2314 := by decide +kernel
def v2315 : List ℤ := eval% Generator.hintUpper 32 1 3 1 5
theorem p2315 : page 2 3 1 5 = v2315 := by decide +kernel
def v2316 : List ℤ := eval% Generator.hintUpper 32 1 3 1 6
theorem p2316 : page 2 3 1 6 = v2316 := by decide +kernel
def v2317 : List ℤ := eval% Generator.hintUpper 32 1 3 1 7
theorem p2317 : page 2 3 1 7 = v2317 := by decide +kernel
def a231 : List ℤ := eval% stack 3 [v2310,v2311,v2312,v2313,v2314,v2315,v2316,v2317]
theorem b231 : band 2 3 1 = a231 := by
  change stack 3 [page 2 3 1 0,page 2 3 1 1,page 2 3 1 2,page 2 3 1 3,page 2 3 1 4,page 2 3 1 5,page 2 3 1 6,page 2 3 1 7] = _
  rw [p2310,p2311,p2312,p2313,p2314,p2315,p2316,p2317]
  decide +kernel
#print axioms b231
end Uniform2754.Small.Digits.Upper
