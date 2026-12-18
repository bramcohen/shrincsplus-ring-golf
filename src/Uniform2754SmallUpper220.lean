import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2200 : List ℤ := eval% Generator.hintUpper 32 1 2 0 0
theorem p2200 : page 2 2 0 0 = v2200 := by decide +kernel
def v2201 : List ℤ := eval% Generator.hintUpper 32 1 2 0 1
theorem p2201 : page 2 2 0 1 = v2201 := by decide +kernel
def v2202 : List ℤ := eval% Generator.hintUpper 32 1 2 0 2
theorem p2202 : page 2 2 0 2 = v2202 := by decide +kernel
def v2203 : List ℤ := eval% Generator.hintUpper 32 1 2 0 3
theorem p2203 : page 2 2 0 3 = v2203 := by decide +kernel
def v2204 : List ℤ := eval% Generator.hintUpper 32 1 2 0 4
theorem p2204 : page 2 2 0 4 = v2204 := by decide +kernel
def v2205 : List ℤ := eval% Generator.hintUpper 32 1 2 0 5
theorem p2205 : page 2 2 0 5 = v2205 := by decide +kernel
def v2206 : List ℤ := eval% Generator.hintUpper 32 1 2 0 6
theorem p2206 : page 2 2 0 6 = v2206 := by decide +kernel
def v2207 : List ℤ := eval% Generator.hintUpper 32 1 2 0 7
theorem p2207 : page 2 2 0 7 = v2207 := by decide +kernel
def a220 : List ℤ := eval% stack 2 [v2200,v2201,v2202,v2203,v2204,v2205,v2206,v2207]
theorem b220 : band 2 2 0 = a220 := by
  change stack 2 [page 2 2 0 0,page 2 2 0 1,page 2 2 0 2,page 2 2 0 3,page 2 2 0 4,page 2 2 0 5,page 2 2 0 6,page 2 2 0 7] = _
  rw [p2200,p2201,p2202,p2203,p2204,p2205,p2206,p2207]
  decide +kernel
#print axioms b220
end Uniform2754.Small.Digits.Upper
