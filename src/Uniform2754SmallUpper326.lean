import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3260 : List ℤ := eval% Generator.hintUpper 64 1 2 6 0
theorem p3260 : page 3 2 6 0 = v3260 := by decide +kernel
def v3261 : List ℤ := eval% Generator.hintUpper 64 1 2 6 1
theorem p3261 : page 3 2 6 1 = v3261 := by decide +kernel
def v3262 : List ℤ := eval% Generator.hintUpper 64 1 2 6 2
theorem p3262 : page 3 2 6 2 = v3262 := by decide +kernel
def v3263 : List ℤ := eval% Generator.hintUpper 64 1 2 6 3
theorem p3263 : page 3 2 6 3 = v3263 := by decide +kernel
def v3264 : List ℤ := eval% Generator.hintUpper 64 1 2 6 4
theorem p3264 : page 3 2 6 4 = v3264 := by decide +kernel
def v3265 : List ℤ := eval% Generator.hintUpper 64 1 2 6 5
theorem p3265 : page 3 2 6 5 = v3265 := by decide +kernel
def v3266 : List ℤ := eval% Generator.hintUpper 64 1 2 6 6
theorem p3266 : page 3 2 6 6 = v3266 := by decide +kernel
def v3267 : List ℤ := eval% Generator.hintUpper 64 1 2 6 7
theorem p3267 : page 3 2 6 7 = v3267 := by decide +kernel
def a326 : List ℤ := eval% stack 2 [v3260,v3261,v3262,v3263,v3264,v3265,v3266,v3267]
theorem b326 : band 3 2 6 = a326 := by
  change stack 2 [page 3 2 6 0,page 3 2 6 1,page 3 2 6 2,page 3 2 6 3,page 3 2 6 4,page 3 2 6 5,page 3 2 6 6,page 3 2 6 7] = _
  rw [p3260,p3261,p3262,p3263,p3264,p3265,p3266,p3267]
  decide +kernel
#print axioms b326
end Uniform2754.Small.Digits.Upper
