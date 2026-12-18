import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1030 : List ℤ := eval% Generator.hintUpper 16 1 0 3 0
theorem p1030 : page 1 0 3 0 = v1030 := by decide +kernel
def v1031 : List ℤ := eval% Generator.hintUpper 16 1 0 3 1
theorem p1031 : page 1 0 3 1 = v1031 := by decide +kernel
def v1032 : List ℤ := eval% Generator.hintUpper 16 1 0 3 2
theorem p1032 : page 1 0 3 2 = v1032 := by decide +kernel
def v1033 : List ℤ := eval% Generator.hintUpper 16 1 0 3 3
theorem p1033 : page 1 0 3 3 = v1033 := by decide +kernel
def v1034 : List ℤ := eval% Generator.hintUpper 16 1 0 3 4
theorem p1034 : page 1 0 3 4 = v1034 := by decide +kernel
def v1035 : List ℤ := eval% Generator.hintUpper 16 1 0 3 5
theorem p1035 : page 1 0 3 5 = v1035 := by decide +kernel
def v1036 : List ℤ := eval% Generator.hintUpper 16 1 0 3 6
theorem p1036 : page 1 0 3 6 = v1036 := by decide +kernel
def v1037 : List ℤ := eval% Generator.hintUpper 16 1 0 3 7
theorem p1037 : page 1 0 3 7 = v1037 := by decide +kernel
def a103 : List ℤ := eval% stack 0 [v1030,v1031,v1032,v1033,v1034,v1035,v1036,v1037]
theorem b103 : band 1 0 3 = a103 := by
  change stack 0 [page 1 0 3 0,page 1 0 3 1,page 1 0 3 2,page 1 0 3 3,page 1 0 3 4,page 1 0 3 5,page 1 0 3 6,page 1 0 3 7] = _
  rw [p1030,p1031,p1032,p1033,p1034,p1035,p1036,p1037]
  decide +kernel
#print axioms b103
end Uniform2754.Small.Digits.Upper
