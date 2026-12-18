import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3150 : List ℤ := eval% Generator.hintUpper 64 1 1 5 0
theorem p3150 : page 3 1 5 0 = v3150 := by decide +kernel
def v3151 : List ℤ := eval% Generator.hintUpper 64 1 1 5 1
theorem p3151 : page 3 1 5 1 = v3151 := by decide +kernel
def v3152 : List ℤ := eval% Generator.hintUpper 64 1 1 5 2
theorem p3152 : page 3 1 5 2 = v3152 := by decide +kernel
def v3153 : List ℤ := eval% Generator.hintUpper 64 1 1 5 3
theorem p3153 : page 3 1 5 3 = v3153 := by decide +kernel
def v3154 : List ℤ := eval% Generator.hintUpper 64 1 1 5 4
theorem p3154 : page 3 1 5 4 = v3154 := by decide +kernel
def v3155 : List ℤ := eval% Generator.hintUpper 64 1 1 5 5
theorem p3155 : page 3 1 5 5 = v3155 := by decide +kernel
def v3156 : List ℤ := eval% Generator.hintUpper 64 1 1 5 6
theorem p3156 : page 3 1 5 6 = v3156 := by decide +kernel
def v3157 : List ℤ := eval% Generator.hintUpper 64 1 1 5 7
theorem p3157 : page 3 1 5 7 = v3157 := by decide +kernel
def a315 : List ℤ := eval% stack 1 [v3150,v3151,v3152,v3153,v3154,v3155,v3156,v3157]
theorem b315 : band 3 1 5 = a315 := by
  change stack 1 [page 3 1 5 0,page 3 1 5 1,page 3 1 5 2,page 3 1 5 3,page 3 1 5 4,page 3 1 5 5,page 3 1 5 6,page 3 1 5 7] = _
  rw [p3150,p3151,p3152,p3153,p3154,p3155,p3156,p3157]
  decide +kernel
#print axioms b315
end Uniform2754.Small.Digits.Upper
