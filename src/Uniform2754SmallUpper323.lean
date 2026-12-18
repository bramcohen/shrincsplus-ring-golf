import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3230 : List ℤ := eval% Generator.hintUpper 64 1 2 3 0
theorem p3230 : page 3 2 3 0 = v3230 := by decide +kernel
def v3231 : List ℤ := eval% Generator.hintUpper 64 1 2 3 1
theorem p3231 : page 3 2 3 1 = v3231 := by decide +kernel
def v3232 : List ℤ := eval% Generator.hintUpper 64 1 2 3 2
theorem p3232 : page 3 2 3 2 = v3232 := by decide +kernel
def v3233 : List ℤ := eval% Generator.hintUpper 64 1 2 3 3
theorem p3233 : page 3 2 3 3 = v3233 := by decide +kernel
def v3234 : List ℤ := eval% Generator.hintUpper 64 1 2 3 4
theorem p3234 : page 3 2 3 4 = v3234 := by decide +kernel
def v3235 : List ℤ := eval% Generator.hintUpper 64 1 2 3 5
theorem p3235 : page 3 2 3 5 = v3235 := by decide +kernel
def v3236 : List ℤ := eval% Generator.hintUpper 64 1 2 3 6
theorem p3236 : page 3 2 3 6 = v3236 := by decide +kernel
def v3237 : List ℤ := eval% Generator.hintUpper 64 1 2 3 7
theorem p3237 : page 3 2 3 7 = v3237 := by decide +kernel
def a323 : List ℤ := eval% stack 2 [v3230,v3231,v3232,v3233,v3234,v3235,v3236,v3237]
theorem b323 : band 3 2 3 = a323 := by
  change stack 2 [page 3 2 3 0,page 3 2 3 1,page 3 2 3 2,page 3 2 3 3,page 3 2 3 4,page 3 2 3 5,page 3 2 3 6,page 3 2 3 7] = _
  rw [p3230,p3231,p3232,p3233,p3234,p3235,p3236,p3237]
  decide +kernel
#print axioms b323
end Uniform2754.Small.Digits.Upper
