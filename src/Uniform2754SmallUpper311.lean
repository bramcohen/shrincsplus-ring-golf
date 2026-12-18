import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3110 : List ℤ := eval% Generator.hintUpper 64 1 1 1 0
theorem p3110 : page 3 1 1 0 = v3110 := by decide +kernel
def v3111 : List ℤ := eval% Generator.hintUpper 64 1 1 1 1
theorem p3111 : page 3 1 1 1 = v3111 := by decide +kernel
def v3112 : List ℤ := eval% Generator.hintUpper 64 1 1 1 2
theorem p3112 : page 3 1 1 2 = v3112 := by decide +kernel
def v3113 : List ℤ := eval% Generator.hintUpper 64 1 1 1 3
theorem p3113 : page 3 1 1 3 = v3113 := by decide +kernel
def v3114 : List ℤ := eval% Generator.hintUpper 64 1 1 1 4
theorem p3114 : page 3 1 1 4 = v3114 := by decide +kernel
def v3115 : List ℤ := eval% Generator.hintUpper 64 1 1 1 5
theorem p3115 : page 3 1 1 5 = v3115 := by decide +kernel
def v3116 : List ℤ := eval% Generator.hintUpper 64 1 1 1 6
theorem p3116 : page 3 1 1 6 = v3116 := by decide +kernel
def v3117 : List ℤ := eval% Generator.hintUpper 64 1 1 1 7
theorem p3117 : page 3 1 1 7 = v3117 := by decide +kernel
def a311 : List ℤ := eval% stack 1 [v3110,v3111,v3112,v3113,v3114,v3115,v3116,v3117]
theorem b311 : band 3 1 1 = a311 := by
  change stack 1 [page 3 1 1 0,page 3 1 1 1,page 3 1 1 2,page 3 1 1 3,page 3 1 1 4,page 3 1 1 5,page 3 1 1 6,page 3 1 1 7] = _
  rw [p3110,p3111,p3112,p3113,p3114,p3115,p3116,p3117]
  decide +kernel
#print axioms b311
end Uniform2754.Small.Digits.Upper
