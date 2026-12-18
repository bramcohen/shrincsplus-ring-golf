import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3000 : List ℤ := eval% Generator.hintUpper 64 1 0 0 0
theorem p3000 : page 3 0 0 0 = v3000 := by decide +kernel
def v3001 : List ℤ := eval% Generator.hintUpper 64 1 0 0 1
theorem p3001 : page 3 0 0 1 = v3001 := by decide +kernel
def v3002 : List ℤ := eval% Generator.hintUpper 64 1 0 0 2
theorem p3002 : page 3 0 0 2 = v3002 := by decide +kernel
def v3003 : List ℤ := eval% Generator.hintUpper 64 1 0 0 3
theorem p3003 : page 3 0 0 3 = v3003 := by decide +kernel
def v3004 : List ℤ := eval% Generator.hintUpper 64 1 0 0 4
theorem p3004 : page 3 0 0 4 = v3004 := by decide +kernel
def v3005 : List ℤ := eval% Generator.hintUpper 64 1 0 0 5
theorem p3005 : page 3 0 0 5 = v3005 := by decide +kernel
def v3006 : List ℤ := eval% Generator.hintUpper 64 1 0 0 6
theorem p3006 : page 3 0 0 6 = v3006 := by decide +kernel
def v3007 : List ℤ := eval% Generator.hintUpper 64 1 0 0 7
theorem p3007 : page 3 0 0 7 = v3007 := by decide +kernel
def a300 : List ℤ := eval% stack 0 [v3000,v3001,v3002,v3003,v3004,v3005,v3006,v3007]
theorem b300 : band 3 0 0 = a300 := by
  change stack 0 [page 3 0 0 0,page 3 0 0 1,page 3 0 0 2,page 3 0 0 3,page 3 0 0 4,page 3 0 0 5,page 3 0 0 6,page 3 0 0 7] = _
  rw [p3000,p3001,p3002,p3003,p3004,p3005,p3006,p3007]
  decide +kernel
#print axioms b300
end Uniform2754.Small.Digits.Upper
