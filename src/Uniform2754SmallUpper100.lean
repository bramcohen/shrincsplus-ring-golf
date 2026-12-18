import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1000 : List ℤ := eval% Generator.hintUpper 16 1 0 0 0
theorem p1000 : page 1 0 0 0 = v1000 := by decide +kernel
def v1001 : List ℤ := eval% Generator.hintUpper 16 1 0 0 1
theorem p1001 : page 1 0 0 1 = v1001 := by decide +kernel
def v1002 : List ℤ := eval% Generator.hintUpper 16 1 0 0 2
theorem p1002 : page 1 0 0 2 = v1002 := by decide +kernel
def v1003 : List ℤ := eval% Generator.hintUpper 16 1 0 0 3
theorem p1003 : page 1 0 0 3 = v1003 := by decide +kernel
def v1004 : List ℤ := eval% Generator.hintUpper 16 1 0 0 4
theorem p1004 : page 1 0 0 4 = v1004 := by decide +kernel
def v1005 : List ℤ := eval% Generator.hintUpper 16 1 0 0 5
theorem p1005 : page 1 0 0 5 = v1005 := by decide +kernel
def v1006 : List ℤ := eval% Generator.hintUpper 16 1 0 0 6
theorem p1006 : page 1 0 0 6 = v1006 := by decide +kernel
def v1007 : List ℤ := eval% Generator.hintUpper 16 1 0 0 7
theorem p1007 : page 1 0 0 7 = v1007 := by decide +kernel
def a100 : List ℤ := eval% stack 0 [v1000,v1001,v1002,v1003,v1004,v1005,v1006,v1007]
theorem b100 : band 1 0 0 = a100 := by
  change stack 0 [page 1 0 0 0,page 1 0 0 1,page 1 0 0 2,page 1 0 0 3,page 1 0 0 4,page 1 0 0 5,page 1 0 0 6,page 1 0 0 7] = _
  rw [p1000,p1001,p1002,p1003,p1004,p1005,p1006,p1007]
  decide +kernel
#print axioms b100
end Uniform2754.Small.Digits.Upper
