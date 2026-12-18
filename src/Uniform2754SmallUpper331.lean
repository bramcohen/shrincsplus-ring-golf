import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3310 : List ℤ := eval% Generator.hintUpper 64 1 3 1 0
theorem p3310 : page 3 3 1 0 = v3310 := by decide +kernel
def v3311 : List ℤ := eval% Generator.hintUpper 64 1 3 1 1
theorem p3311 : page 3 3 1 1 = v3311 := by decide +kernel
def v3312 : List ℤ := eval% Generator.hintUpper 64 1 3 1 2
theorem p3312 : page 3 3 1 2 = v3312 := by decide +kernel
def v3313 : List ℤ := eval% Generator.hintUpper 64 1 3 1 3
theorem p3313 : page 3 3 1 3 = v3313 := by decide +kernel
def v3314 : List ℤ := eval% Generator.hintUpper 64 1 3 1 4
theorem p3314 : page 3 3 1 4 = v3314 := by decide +kernel
def v3315 : List ℤ := eval% Generator.hintUpper 64 1 3 1 5
theorem p3315 : page 3 3 1 5 = v3315 := by decide +kernel
def v3316 : List ℤ := eval% Generator.hintUpper 64 1 3 1 6
theorem p3316 : page 3 3 1 6 = v3316 := by decide +kernel
def v3317 : List ℤ := eval% Generator.hintUpper 64 1 3 1 7
theorem p3317 : page 3 3 1 7 = v3317 := by decide +kernel
def a331 : List ℤ := eval% stack 3 [v3310,v3311,v3312,v3313,v3314,v3315,v3316,v3317]
theorem b331 : band 3 3 1 = a331 := by
  change stack 3 [page 3 3 1 0,page 3 3 1 1,page 3 3 1 2,page 3 3 1 3,page 3 3 1 4,page 3 3 1 5,page 3 3 1 6,page 3 3 1 7] = _
  rw [p3310,p3311,p3312,p3313,p3314,p3315,p3316,p3317]
  decide +kernel
#print axioms b331
end Uniform2754.Small.Digits.Upper
