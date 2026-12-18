import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3060 : List ℤ := eval% Generator.hintUpper 64 1 0 6 0
theorem p3060 : page 3 0 6 0 = v3060 := by decide +kernel
def v3061 : List ℤ := eval% Generator.hintUpper 64 1 0 6 1
theorem p3061 : page 3 0 6 1 = v3061 := by decide +kernel
def v3062 : List ℤ := eval% Generator.hintUpper 64 1 0 6 2
theorem p3062 : page 3 0 6 2 = v3062 := by decide +kernel
def v3063 : List ℤ := eval% Generator.hintUpper 64 1 0 6 3
theorem p3063 : page 3 0 6 3 = v3063 := by decide +kernel
def v3064 : List ℤ := eval% Generator.hintUpper 64 1 0 6 4
theorem p3064 : page 3 0 6 4 = v3064 := by decide +kernel
def v3065 : List ℤ := eval% Generator.hintUpper 64 1 0 6 5
theorem p3065 : page 3 0 6 5 = v3065 := by decide +kernel
def v3066 : List ℤ := eval% Generator.hintUpper 64 1 0 6 6
theorem p3066 : page 3 0 6 6 = v3066 := by decide +kernel
def v3067 : List ℤ := eval% Generator.hintUpper 64 1 0 6 7
theorem p3067 : page 3 0 6 7 = v3067 := by decide +kernel
def a306 : List ℤ := eval% stack 0 [v3060,v3061,v3062,v3063,v3064,v3065,v3066,v3067]
theorem b306 : band 3 0 6 = a306 := by
  change stack 0 [page 3 0 6 0,page 3 0 6 1,page 3 0 6 2,page 3 0 6 3,page 3 0 6 4,page 3 0 6 5,page 3 0 6 6,page 3 0 6 7] = _
  rw [p3060,p3061,p3062,p3063,p3064,p3065,p3066,p3067]
  decide +kernel
#print axioms b306
end Uniform2754.Small.Digits.Upper
