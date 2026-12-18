import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3050 : List ℤ := eval% Generator.hintUpper 64 1 0 5 0
theorem p3050 : page 3 0 5 0 = v3050 := by decide +kernel
def v3051 : List ℤ := eval% Generator.hintUpper 64 1 0 5 1
theorem p3051 : page 3 0 5 1 = v3051 := by decide +kernel
def v3052 : List ℤ := eval% Generator.hintUpper 64 1 0 5 2
theorem p3052 : page 3 0 5 2 = v3052 := by decide +kernel
def v3053 : List ℤ := eval% Generator.hintUpper 64 1 0 5 3
theorem p3053 : page 3 0 5 3 = v3053 := by decide +kernel
def v3054 : List ℤ := eval% Generator.hintUpper 64 1 0 5 4
theorem p3054 : page 3 0 5 4 = v3054 := by decide +kernel
def v3055 : List ℤ := eval% Generator.hintUpper 64 1 0 5 5
theorem p3055 : page 3 0 5 5 = v3055 := by decide +kernel
def v3056 : List ℤ := eval% Generator.hintUpper 64 1 0 5 6
theorem p3056 : page 3 0 5 6 = v3056 := by decide +kernel
def v3057 : List ℤ := eval% Generator.hintUpper 64 1 0 5 7
theorem p3057 : page 3 0 5 7 = v3057 := by decide +kernel
def a305 : List ℤ := eval% stack 0 [v3050,v3051,v3052,v3053,v3054,v3055,v3056,v3057]
theorem b305 : band 3 0 5 = a305 := by
  change stack 0 [page 3 0 5 0,page 3 0 5 1,page 3 0 5 2,page 3 0 5 3,page 3 0 5 4,page 3 0 5 5,page 3 0 5 6,page 3 0 5 7] = _
  rw [p3050,p3051,p3052,p3053,p3054,p3055,p3056,p3057]
  decide +kernel
#print axioms b305
end Uniform2754.Small.Digits.Upper
