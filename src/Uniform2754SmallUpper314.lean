import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3140 : List ℤ := eval% Generator.hintUpper 64 1 1 4 0
theorem p3140 : page 3 1 4 0 = v3140 := by decide +kernel
def v3141 : List ℤ := eval% Generator.hintUpper 64 1 1 4 1
theorem p3141 : page 3 1 4 1 = v3141 := by decide +kernel
def v3142 : List ℤ := eval% Generator.hintUpper 64 1 1 4 2
theorem p3142 : page 3 1 4 2 = v3142 := by decide +kernel
def v3143 : List ℤ := eval% Generator.hintUpper 64 1 1 4 3
theorem p3143 : page 3 1 4 3 = v3143 := by decide +kernel
def v3144 : List ℤ := eval% Generator.hintUpper 64 1 1 4 4
theorem p3144 : page 3 1 4 4 = v3144 := by decide +kernel
def v3145 : List ℤ := eval% Generator.hintUpper 64 1 1 4 5
theorem p3145 : page 3 1 4 5 = v3145 := by decide +kernel
def v3146 : List ℤ := eval% Generator.hintUpper 64 1 1 4 6
theorem p3146 : page 3 1 4 6 = v3146 := by decide +kernel
def v3147 : List ℤ := eval% Generator.hintUpper 64 1 1 4 7
theorem p3147 : page 3 1 4 7 = v3147 := by decide +kernel
def a314 : List ℤ := eval% stack 1 [v3140,v3141,v3142,v3143,v3144,v3145,v3146,v3147]
theorem b314 : band 3 1 4 = a314 := by
  change stack 1 [page 3 1 4 0,page 3 1 4 1,page 3 1 4 2,page 3 1 4 3,page 3 1 4 4,page 3 1 4 5,page 3 1 4 6,page 3 1 4 7] = _
  rw [p3140,p3141,p3142,p3143,p3144,p3145,p3146,p3147]
  decide +kernel
#print axioms b314
end Uniform2754.Small.Digits.Upper
