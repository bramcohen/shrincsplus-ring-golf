import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3170 : List ℤ := eval% Generator.hintUpper 64 1 1 7 0
theorem p3170 : page 3 1 7 0 = v3170 := by decide +kernel
def v3171 : List ℤ := eval% Generator.hintUpper 64 1 1 7 1
theorem p3171 : page 3 1 7 1 = v3171 := by decide +kernel
def v3172 : List ℤ := eval% Generator.hintUpper 64 1 1 7 2
theorem p3172 : page 3 1 7 2 = v3172 := by decide +kernel
def v3173 : List ℤ := eval% Generator.hintUpper 64 1 1 7 3
theorem p3173 : page 3 1 7 3 = v3173 := by decide +kernel
def v3174 : List ℤ := eval% Generator.hintUpper 64 1 1 7 4
theorem p3174 : page 3 1 7 4 = v3174 := by decide +kernel
def v3175 : List ℤ := eval% Generator.hintUpper 64 1 1 7 5
theorem p3175 : page 3 1 7 5 = v3175 := by decide +kernel
def v3176 : List ℤ := eval% Generator.hintUpper 64 1 1 7 6
theorem p3176 : page 3 1 7 6 = v3176 := by decide +kernel
def v3177 : List ℤ := eval% Generator.hintUpper 64 1 1 7 7
theorem p3177 : page 3 1 7 7 = v3177 := by decide +kernel
def a317 : List ℤ := eval% stack 1 [v3170,v3171,v3172,v3173,v3174,v3175,v3176,v3177]
theorem b317 : band 3 1 7 = a317 := by
  change stack 1 [page 3 1 7 0,page 3 1 7 1,page 3 1 7 2,page 3 1 7 3,page 3 1 7 4,page 3 1 7 5,page 3 1 7 6,page 3 1 7 7] = _
  rw [p3170,p3171,p3172,p3173,p3174,p3175,p3176,p3177]
  decide +kernel
#print axioms b317
end Uniform2754.Small.Digits.Upper
