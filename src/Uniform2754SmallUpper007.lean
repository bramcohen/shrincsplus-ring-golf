import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0070 : List ℤ := eval% Generator.hintUpper 16 0 0 7 0
theorem p0070 : page 0 0 7 0 = v0070 := by decide +kernel
def v0071 : List ℤ := eval% Generator.hintUpper 16 0 0 7 1
theorem p0071 : page 0 0 7 1 = v0071 := by decide +kernel
def v0072 : List ℤ := eval% Generator.hintUpper 16 0 0 7 2
theorem p0072 : page 0 0 7 2 = v0072 := by decide +kernel
def v0073 : List ℤ := eval% Generator.hintUpper 16 0 0 7 3
theorem p0073 : page 0 0 7 3 = v0073 := by decide +kernel
def v0074 : List ℤ := eval% Generator.hintUpper 16 0 0 7 4
theorem p0074 : page 0 0 7 4 = v0074 := by decide +kernel
def v0075 : List ℤ := eval% Generator.hintUpper 16 0 0 7 5
theorem p0075 : page 0 0 7 5 = v0075 := by decide +kernel
def v0076 : List ℤ := eval% Generator.hintUpper 16 0 0 7 6
theorem p0076 : page 0 0 7 6 = v0076 := by decide +kernel
def v0077 : List ℤ := eval% Generator.hintUpper 16 0 0 7 7
theorem p0077 : page 0 0 7 7 = v0077 := by decide +kernel
def v0078 : List ℤ := eval% Generator.hintUpper 16 0 0 7 8
theorem p0078 : page 0 0 7 8 = v0078 := by decide +kernel
def a007 : List ℤ := eval% stack 0 [v0070,v0071,v0072,v0073,v0074,v0075,v0076,v0077,v0078]
theorem b007 : band 0 0 7 = a007 := by
  change stack 0 [page 0 0 7 0,page 0 0 7 1,page 0 0 7 2,page 0 0 7 3,page 0 0 7 4,page 0 0 7 5,page 0 0 7 6,page 0 0 7 7,page 0 0 7 8] = _
  rw [p0070,p0071,p0072,p0073,p0074,p0075,p0076,p0077,p0078]
  decide +kernel
#print axioms b007
end Uniform2754.Small.Digits.Upper
