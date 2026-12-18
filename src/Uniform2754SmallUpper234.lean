import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2340 : List ℤ := eval% Generator.hintUpper 32 1 3 4 0
theorem p2340 : page 2 3 4 0 = v2340 := by decide +kernel
def v2341 : List ℤ := eval% Generator.hintUpper 32 1 3 4 1
theorem p2341 : page 2 3 4 1 = v2341 := by decide +kernel
def v2342 : List ℤ := eval% Generator.hintUpper 32 1 3 4 2
theorem p2342 : page 2 3 4 2 = v2342 := by decide +kernel
def v2343 : List ℤ := eval% Generator.hintUpper 32 1 3 4 3
theorem p2343 : page 2 3 4 3 = v2343 := by decide +kernel
def v2344 : List ℤ := eval% Generator.hintUpper 32 1 3 4 4
theorem p2344 : page 2 3 4 4 = v2344 := by decide +kernel
def v2345 : List ℤ := eval% Generator.hintUpper 32 1 3 4 5
theorem p2345 : page 2 3 4 5 = v2345 := by decide +kernel
def v2346 : List ℤ := eval% Generator.hintUpper 32 1 3 4 6
theorem p2346 : page 2 3 4 6 = v2346 := by decide +kernel
def v2347 : List ℤ := eval% Generator.hintUpper 32 1 3 4 7
theorem p2347 : page 2 3 4 7 = v2347 := by decide +kernel
def a234 : List ℤ := eval% stack 3 [v2340,v2341,v2342,v2343,v2344,v2345,v2346,v2347]
theorem b234 : band 2 3 4 = a234 := by
  change stack 3 [page 2 3 4 0,page 2 3 4 1,page 2 3 4 2,page 2 3 4 3,page 2 3 4 4,page 2 3 4 5,page 2 3 4 6,page 2 3 4 7] = _
  rw [p2340,p2341,p2342,p2343,p2344,p2345,p2346,p2347]
  decide +kernel
#print axioms b234
end Uniform2754.Small.Digits.Upper
