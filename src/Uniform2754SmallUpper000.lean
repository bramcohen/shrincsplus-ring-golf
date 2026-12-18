import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0000 : List ℤ := eval% Generator.hintUpper 16 0 0 0 0
theorem p0000 : page 0 0 0 0 = v0000 := by decide +kernel
def v0001 : List ℤ := eval% Generator.hintUpper 16 0 0 0 1
theorem p0001 : page 0 0 0 1 = v0001 := by decide +kernel
def v0002 : List ℤ := eval% Generator.hintUpper 16 0 0 0 2
theorem p0002 : page 0 0 0 2 = v0002 := by decide +kernel
def v0003 : List ℤ := eval% Generator.hintUpper 16 0 0 0 3
theorem p0003 : page 0 0 0 3 = v0003 := by decide +kernel
def v0004 : List ℤ := eval% Generator.hintUpper 16 0 0 0 4
theorem p0004 : page 0 0 0 4 = v0004 := by decide +kernel
def v0005 : List ℤ := eval% Generator.hintUpper 16 0 0 0 5
theorem p0005 : page 0 0 0 5 = v0005 := by decide +kernel
def v0006 : List ℤ := eval% Generator.hintUpper 16 0 0 0 6
theorem p0006 : page 0 0 0 6 = v0006 := by decide +kernel
def v0007 : List ℤ := eval% Generator.hintUpper 16 0 0 0 7
theorem p0007 : page 0 0 0 7 = v0007 := by decide +kernel
def v0008 : List ℤ := eval% Generator.hintUpper 16 0 0 0 8
theorem p0008 : page 0 0 0 8 = v0008 := by decide +kernel
def a000 : List ℤ := eval% stack 0 [v0000,v0001,v0002,v0003,v0004,v0005,v0006,v0007,v0008]
theorem b000 : band 0 0 0 = a000 := by
  change stack 0 [page 0 0 0 0,page 0 0 0 1,page 0 0 0 2,page 0 0 0 3,page 0 0 0 4,page 0 0 0 5,page 0 0 0 6,page 0 0 0 7,page 0 0 0 8] = _
  rw [p0000,p0001,p0002,p0003,p0004,p0005,p0006,p0007,p0008]
  decide +kernel
#print axioms b000
end Uniform2754.Small.Digits.Upper
