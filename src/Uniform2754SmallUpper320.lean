import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3200 : List ℤ := eval% Generator.hintUpper 64 1 2 0 0
theorem p3200 : page 3 2 0 0 = v3200 := by decide +kernel
def v3201 : List ℤ := eval% Generator.hintUpper 64 1 2 0 1
theorem p3201 : page 3 2 0 1 = v3201 := by decide +kernel
def v3202 : List ℤ := eval% Generator.hintUpper 64 1 2 0 2
theorem p3202 : page 3 2 0 2 = v3202 := by decide +kernel
def v3203 : List ℤ := eval% Generator.hintUpper 64 1 2 0 3
theorem p3203 : page 3 2 0 3 = v3203 := by decide +kernel
def v3204 : List ℤ := eval% Generator.hintUpper 64 1 2 0 4
theorem p3204 : page 3 2 0 4 = v3204 := by decide +kernel
def v3205 : List ℤ := eval% Generator.hintUpper 64 1 2 0 5
theorem p3205 : page 3 2 0 5 = v3205 := by decide +kernel
def v3206 : List ℤ := eval% Generator.hintUpper 64 1 2 0 6
theorem p3206 : page 3 2 0 6 = v3206 := by decide +kernel
def v3207 : List ℤ := eval% Generator.hintUpper 64 1 2 0 7
theorem p3207 : page 3 2 0 7 = v3207 := by decide +kernel
def a320 : List ℤ := eval% stack 2 [v3200,v3201,v3202,v3203,v3204,v3205,v3206,v3207]
theorem b320 : band 3 2 0 = a320 := by
  change stack 2 [page 3 2 0 0,page 3 2 0 1,page 3 2 0 2,page 3 2 0 3,page 3 2 0 4,page 3 2 0 5,page 3 2 0 6,page 3 2 0 7] = _
  rw [p3200,p3201,p3202,p3203,p3204,p3205,p3206,p3207]
  decide +kernel
#print axioms b320
end Uniform2754.Small.Digits.Upper
