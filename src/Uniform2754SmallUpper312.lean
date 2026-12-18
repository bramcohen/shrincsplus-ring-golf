import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3120 : List ℤ := eval% Generator.hintUpper 64 1 1 2 0
theorem p3120 : page 3 1 2 0 = v3120 := by decide +kernel
def v3121 : List ℤ := eval% Generator.hintUpper 64 1 1 2 1
theorem p3121 : page 3 1 2 1 = v3121 := by decide +kernel
def v3122 : List ℤ := eval% Generator.hintUpper 64 1 1 2 2
theorem p3122 : page 3 1 2 2 = v3122 := by decide +kernel
def v3123 : List ℤ := eval% Generator.hintUpper 64 1 1 2 3
theorem p3123 : page 3 1 2 3 = v3123 := by decide +kernel
def v3124 : List ℤ := eval% Generator.hintUpper 64 1 1 2 4
theorem p3124 : page 3 1 2 4 = v3124 := by decide +kernel
def v3125 : List ℤ := eval% Generator.hintUpper 64 1 1 2 5
theorem p3125 : page 3 1 2 5 = v3125 := by decide +kernel
def v3126 : List ℤ := eval% Generator.hintUpper 64 1 1 2 6
theorem p3126 : page 3 1 2 6 = v3126 := by decide +kernel
def v3127 : List ℤ := eval% Generator.hintUpper 64 1 1 2 7
theorem p3127 : page 3 1 2 7 = v3127 := by decide +kernel
def a312 : List ℤ := eval% stack 1 [v3120,v3121,v3122,v3123,v3124,v3125,v3126,v3127]
theorem b312 : band 3 1 2 = a312 := by
  change stack 1 [page 3 1 2 0,page 3 1 2 1,page 3 1 2 2,page 3 1 2 3,page 3 1 2 4,page 3 1 2 5,page 3 1 2 6,page 3 1 2 7] = _
  rw [p3120,p3121,p3122,p3123,p3124,p3125,p3126,p3127]
  decide +kernel
#print axioms b312
end Uniform2754.Small.Digits.Upper
