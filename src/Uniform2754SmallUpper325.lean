import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3250 : List ℤ := eval% Generator.hintUpper 64 1 2 5 0
theorem p3250 : page 3 2 5 0 = v3250 := by decide +kernel
def v3251 : List ℤ := eval% Generator.hintUpper 64 1 2 5 1
theorem p3251 : page 3 2 5 1 = v3251 := by decide +kernel
def v3252 : List ℤ := eval% Generator.hintUpper 64 1 2 5 2
theorem p3252 : page 3 2 5 2 = v3252 := by decide +kernel
def v3253 : List ℤ := eval% Generator.hintUpper 64 1 2 5 3
theorem p3253 : page 3 2 5 3 = v3253 := by decide +kernel
def v3254 : List ℤ := eval% Generator.hintUpper 64 1 2 5 4
theorem p3254 : page 3 2 5 4 = v3254 := by decide +kernel
def v3255 : List ℤ := eval% Generator.hintUpper 64 1 2 5 5
theorem p3255 : page 3 2 5 5 = v3255 := by decide +kernel
def v3256 : List ℤ := eval% Generator.hintUpper 64 1 2 5 6
theorem p3256 : page 3 2 5 6 = v3256 := by decide +kernel
def v3257 : List ℤ := eval% Generator.hintUpper 64 1 2 5 7
theorem p3257 : page 3 2 5 7 = v3257 := by decide +kernel
def a325 : List ℤ := eval% stack 2 [v3250,v3251,v3252,v3253,v3254,v3255,v3256,v3257]
theorem b325 : band 3 2 5 = a325 := by
  change stack 2 [page 3 2 5 0,page 3 2 5 1,page 3 2 5 2,page 3 2 5 3,page 3 2 5 4,page 3 2 5 5,page 3 2 5 6,page 3 2 5 7] = _
  rw [p3250,p3251,p3252,p3253,p3254,p3255,p3256,p3257]
  decide +kernel
#print axioms b325
end Uniform2754.Small.Digits.Upper
