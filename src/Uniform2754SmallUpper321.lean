import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3210 : List ℤ := eval% Generator.hintUpper 64 1 2 1 0
theorem p3210 : page 3 2 1 0 = v3210 := by decide +kernel
def v3211 : List ℤ := eval% Generator.hintUpper 64 1 2 1 1
theorem p3211 : page 3 2 1 1 = v3211 := by decide +kernel
def v3212 : List ℤ := eval% Generator.hintUpper 64 1 2 1 2
theorem p3212 : page 3 2 1 2 = v3212 := by decide +kernel
def v3213 : List ℤ := eval% Generator.hintUpper 64 1 2 1 3
theorem p3213 : page 3 2 1 3 = v3213 := by decide +kernel
def v3214 : List ℤ := eval% Generator.hintUpper 64 1 2 1 4
theorem p3214 : page 3 2 1 4 = v3214 := by decide +kernel
def v3215 : List ℤ := eval% Generator.hintUpper 64 1 2 1 5
theorem p3215 : page 3 2 1 5 = v3215 := by decide +kernel
def v3216 : List ℤ := eval% Generator.hintUpper 64 1 2 1 6
theorem p3216 : page 3 2 1 6 = v3216 := by decide +kernel
def v3217 : List ℤ := eval% Generator.hintUpper 64 1 2 1 7
theorem p3217 : page 3 2 1 7 = v3217 := by decide +kernel
def a321 : List ℤ := eval% stack 2 [v3210,v3211,v3212,v3213,v3214,v3215,v3216,v3217]
theorem b321 : band 3 2 1 = a321 := by
  change stack 2 [page 3 2 1 0,page 3 2 1 1,page 3 2 1 2,page 3 2 1 3,page 3 2 1 4,page 3 2 1 5,page 3 2 1 6,page 3 2 1 7] = _
  rw [p3210,p3211,p3212,p3213,p3214,p3215,p3216,p3217]
  decide +kernel
#print axioms b321
end Uniform2754.Small.Digits.Upper
