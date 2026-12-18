import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1010 : List ℤ := eval% Generator.hintUpper 16 1 0 1 0
theorem p1010 : page 1 0 1 0 = v1010 := by decide +kernel
def v1011 : List ℤ := eval% Generator.hintUpper 16 1 0 1 1
theorem p1011 : page 1 0 1 1 = v1011 := by decide +kernel
def v1012 : List ℤ := eval% Generator.hintUpper 16 1 0 1 2
theorem p1012 : page 1 0 1 2 = v1012 := by decide +kernel
def v1013 : List ℤ := eval% Generator.hintUpper 16 1 0 1 3
theorem p1013 : page 1 0 1 3 = v1013 := by decide +kernel
def v1014 : List ℤ := eval% Generator.hintUpper 16 1 0 1 4
theorem p1014 : page 1 0 1 4 = v1014 := by decide +kernel
def v1015 : List ℤ := eval% Generator.hintUpper 16 1 0 1 5
theorem p1015 : page 1 0 1 5 = v1015 := by decide +kernel
def v1016 : List ℤ := eval% Generator.hintUpper 16 1 0 1 6
theorem p1016 : page 1 0 1 6 = v1016 := by decide +kernel
def v1017 : List ℤ := eval% Generator.hintUpper 16 1 0 1 7
theorem p1017 : page 1 0 1 7 = v1017 := by decide +kernel
def a101 : List ℤ := eval% stack 0 [v1010,v1011,v1012,v1013,v1014,v1015,v1016,v1017]
theorem b101 : band 1 0 1 = a101 := by
  change stack 0 [page 1 0 1 0,page 1 0 1 1,page 1 0 1 2,page 1 0 1 3,page 1 0 1 4,page 1 0 1 5,page 1 0 1 6,page 1 0 1 7] = _
  rw [p1010,p1011,p1012,p1013,p1014,p1015,p1016,p1017]
  decide +kernel
#print axioms b101
end Uniform2754.Small.Digits.Upper
