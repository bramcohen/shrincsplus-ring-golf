import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2300 : List ℤ := eval% Generator.hintUpper 32 1 3 0 0
theorem p2300 : page 2 3 0 0 = v2300 := by decide +kernel
def v2301 : List ℤ := eval% Generator.hintUpper 32 1 3 0 1
theorem p2301 : page 2 3 0 1 = v2301 := by decide +kernel
def v2302 : List ℤ := eval% Generator.hintUpper 32 1 3 0 2
theorem p2302 : page 2 3 0 2 = v2302 := by decide +kernel
def v2303 : List ℤ := eval% Generator.hintUpper 32 1 3 0 3
theorem p2303 : page 2 3 0 3 = v2303 := by decide +kernel
def v2304 : List ℤ := eval% Generator.hintUpper 32 1 3 0 4
theorem p2304 : page 2 3 0 4 = v2304 := by decide +kernel
def v2305 : List ℤ := eval% Generator.hintUpper 32 1 3 0 5
theorem p2305 : page 2 3 0 5 = v2305 := by decide +kernel
def v2306 : List ℤ := eval% Generator.hintUpper 32 1 3 0 6
theorem p2306 : page 2 3 0 6 = v2306 := by decide +kernel
def v2307 : List ℤ := eval% Generator.hintUpper 32 1 3 0 7
theorem p2307 : page 2 3 0 7 = v2307 := by decide +kernel
def a230 : List ℤ := eval% stack 3 [v2300,v2301,v2302,v2303,v2304,v2305,v2306,v2307]
theorem b230 : band 2 3 0 = a230 := by
  change stack 3 [page 2 3 0 0,page 2 3 0 1,page 2 3 0 2,page 2 3 0 3,page 2 3 0 4,page 2 3 0 5,page 2 3 0 6,page 2 3 0 7] = _
  rw [p2300,p2301,p2302,p2303,p2304,p2305,p2306,p2307]
  decide +kernel
#print axioms b230
end Uniform2754.Small.Digits.Upper
