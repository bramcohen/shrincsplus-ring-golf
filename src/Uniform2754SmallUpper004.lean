import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0040 : List ℤ := eval% Generator.hintUpper 16 0 0 4 0
theorem p0040 : page 0 0 4 0 = v0040 := by decide +kernel
def v0041 : List ℤ := eval% Generator.hintUpper 16 0 0 4 1
theorem p0041 : page 0 0 4 1 = v0041 := by decide +kernel
def v0042 : List ℤ := eval% Generator.hintUpper 16 0 0 4 2
theorem p0042 : page 0 0 4 2 = v0042 := by decide +kernel
def v0043 : List ℤ := eval% Generator.hintUpper 16 0 0 4 3
theorem p0043 : page 0 0 4 3 = v0043 := by decide +kernel
def v0044 : List ℤ := eval% Generator.hintUpper 16 0 0 4 4
theorem p0044 : page 0 0 4 4 = v0044 := by decide +kernel
def v0045 : List ℤ := eval% Generator.hintUpper 16 0 0 4 5
theorem p0045 : page 0 0 4 5 = v0045 := by decide +kernel
def v0046 : List ℤ := eval% Generator.hintUpper 16 0 0 4 6
theorem p0046 : page 0 0 4 6 = v0046 := by decide +kernel
def v0047 : List ℤ := eval% Generator.hintUpper 16 0 0 4 7
theorem p0047 : page 0 0 4 7 = v0047 := by decide +kernel
def v0048 : List ℤ := eval% Generator.hintUpper 16 0 0 4 8
theorem p0048 : page 0 0 4 8 = v0048 := by decide +kernel
def a004 : List ℤ := eval% stack 0 [v0040,v0041,v0042,v0043,v0044,v0045,v0046,v0047,v0048]
theorem b004 : band 0 0 4 = a004 := by
  change stack 0 [page 0 0 4 0,page 0 0 4 1,page 0 0 4 2,page 0 0 4 3,page 0 0 4 4,page 0 0 4 5,page 0 0 4 6,page 0 0 4 7,page 0 0 4 8] = _
  rw [p0040,p0041,p0042,p0043,p0044,p0045,p0046,p0047,p0048]
  decide +kernel
#print axioms b004
end Uniform2754.Small.Digits.Upper
