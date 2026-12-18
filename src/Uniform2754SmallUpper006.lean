import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0060 : List ℤ := eval% Generator.hintUpper 16 0 0 6 0
theorem p0060 : page 0 0 6 0 = v0060 := by decide +kernel
def v0061 : List ℤ := eval% Generator.hintUpper 16 0 0 6 1
theorem p0061 : page 0 0 6 1 = v0061 := by decide +kernel
def v0062 : List ℤ := eval% Generator.hintUpper 16 0 0 6 2
theorem p0062 : page 0 0 6 2 = v0062 := by decide +kernel
def v0063 : List ℤ := eval% Generator.hintUpper 16 0 0 6 3
theorem p0063 : page 0 0 6 3 = v0063 := by decide +kernel
def v0064 : List ℤ := eval% Generator.hintUpper 16 0 0 6 4
theorem p0064 : page 0 0 6 4 = v0064 := by decide +kernel
def v0065 : List ℤ := eval% Generator.hintUpper 16 0 0 6 5
theorem p0065 : page 0 0 6 5 = v0065 := by decide +kernel
def v0066 : List ℤ := eval% Generator.hintUpper 16 0 0 6 6
theorem p0066 : page 0 0 6 6 = v0066 := by decide +kernel
def v0067 : List ℤ := eval% Generator.hintUpper 16 0 0 6 7
theorem p0067 : page 0 0 6 7 = v0067 := by decide +kernel
def v0068 : List ℤ := eval% Generator.hintUpper 16 0 0 6 8
theorem p0068 : page 0 0 6 8 = v0068 := by decide +kernel
def a006 : List ℤ := eval% stack 0 [v0060,v0061,v0062,v0063,v0064,v0065,v0066,v0067,v0068]
theorem b006 : band 0 0 6 = a006 := by
  change stack 0 [page 0 0 6 0,page 0 0 6 1,page 0 0 6 2,page 0 0 6 3,page 0 0 6 4,page 0 0 6 5,page 0 0 6 6,page 0 0 6 7,page 0 0 6 8] = _
  rw [p0060,p0061,p0062,p0063,p0064,p0065,p0066,p0067,p0068]
  decide +kernel
#print axioms b006
end Uniform2754.Small.Digits.Upper
