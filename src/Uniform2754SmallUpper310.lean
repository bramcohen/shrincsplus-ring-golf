import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3100 : List ℤ := eval% Generator.hintUpper 64 1 1 0 0
theorem p3100 : page 3 1 0 0 = v3100 := by decide +kernel
def v3101 : List ℤ := eval% Generator.hintUpper 64 1 1 0 1
theorem p3101 : page 3 1 0 1 = v3101 := by decide +kernel
def v3102 : List ℤ := eval% Generator.hintUpper 64 1 1 0 2
theorem p3102 : page 3 1 0 2 = v3102 := by decide +kernel
def v3103 : List ℤ := eval% Generator.hintUpper 64 1 1 0 3
theorem p3103 : page 3 1 0 3 = v3103 := by decide +kernel
def v3104 : List ℤ := eval% Generator.hintUpper 64 1 1 0 4
theorem p3104 : page 3 1 0 4 = v3104 := by decide +kernel
def v3105 : List ℤ := eval% Generator.hintUpper 64 1 1 0 5
theorem p3105 : page 3 1 0 5 = v3105 := by decide +kernel
def v3106 : List ℤ := eval% Generator.hintUpper 64 1 1 0 6
theorem p3106 : page 3 1 0 6 = v3106 := by decide +kernel
def v3107 : List ℤ := eval% Generator.hintUpper 64 1 1 0 7
theorem p3107 : page 3 1 0 7 = v3107 := by decide +kernel
def a310 : List ℤ := eval% stack 1 [v3100,v3101,v3102,v3103,v3104,v3105,v3106,v3107]
theorem b310 : band 3 1 0 = a310 := by
  change stack 1 [page 3 1 0 0,page 3 1 0 1,page 3 1 0 2,page 3 1 0 3,page 3 1 0 4,page 3 1 0 5,page 3 1 0 6,page 3 1 0 7] = _
  rw [p3100,p3101,p3102,p3103,p3104,p3105,p3106,p3107]
  decide +kernel
#print axioms b310
end Uniform2754.Small.Digits.Upper
