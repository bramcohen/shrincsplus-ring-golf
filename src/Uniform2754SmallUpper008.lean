import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0080 : List ℤ := eval% Generator.hintUpper 16 0 0 8 0
theorem p0080 : page 0 0 8 0 = v0080 := by decide +kernel
def v0081 : List ℤ := eval% Generator.hintUpper 16 0 0 8 1
theorem p0081 : page 0 0 8 1 = v0081 := by decide +kernel
def v0082 : List ℤ := eval% Generator.hintUpper 16 0 0 8 2
theorem p0082 : page 0 0 8 2 = v0082 := by decide +kernel
def v0083 : List ℤ := eval% Generator.hintUpper 16 0 0 8 3
theorem p0083 : page 0 0 8 3 = v0083 := by decide +kernel
def v0084 : List ℤ := eval% Generator.hintUpper 16 0 0 8 4
theorem p0084 : page 0 0 8 4 = v0084 := by decide +kernel
def v0085 : List ℤ := eval% Generator.hintUpper 16 0 0 8 5
theorem p0085 : page 0 0 8 5 = v0085 := by decide +kernel
def v0086 : List ℤ := eval% Generator.hintUpper 16 0 0 8 6
theorem p0086 : page 0 0 8 6 = v0086 := by decide +kernel
def v0087 : List ℤ := eval% Generator.hintUpper 16 0 0 8 7
theorem p0087 : page 0 0 8 7 = v0087 := by decide +kernel
def v0088 : List ℤ := eval% Generator.hintUpper 16 0 0 8 8
theorem p0088 : page 0 0 8 8 = v0088 := by decide +kernel
def a008 : List ℤ := eval% stack 0 [v0080,v0081,v0082,v0083,v0084,v0085,v0086,v0087,v0088]
theorem b008 : band 0 0 8 = a008 := by
  change stack 0 [page 0 0 8 0,page 0 0 8 1,page 0 0 8 2,page 0 0 8 3,page 0 0 8 4,page 0 0 8 5,page 0 0 8 6,page 0 0 8 7,page 0 0 8 8] = _
  rw [p0080,p0081,p0082,p0083,p0084,p0085,p0086,p0087,p0088]
  decide +kernel
#print axioms b008
end Uniform2754.Small.Digits.Upper
