import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0030 : List ℤ := eval% Generator.hintUpper 16 0 0 3 0
theorem p0030 : page 0 0 3 0 = v0030 := by decide +kernel
def v0031 : List ℤ := eval% Generator.hintUpper 16 0 0 3 1
theorem p0031 : page 0 0 3 1 = v0031 := by decide +kernel
def v0032 : List ℤ := eval% Generator.hintUpper 16 0 0 3 2
theorem p0032 : page 0 0 3 2 = v0032 := by decide +kernel
def v0033 : List ℤ := eval% Generator.hintUpper 16 0 0 3 3
theorem p0033 : page 0 0 3 3 = v0033 := by decide +kernel
def v0034 : List ℤ := eval% Generator.hintUpper 16 0 0 3 4
theorem p0034 : page 0 0 3 4 = v0034 := by decide +kernel
def v0035 : List ℤ := eval% Generator.hintUpper 16 0 0 3 5
theorem p0035 : page 0 0 3 5 = v0035 := by decide +kernel
def v0036 : List ℤ := eval% Generator.hintUpper 16 0 0 3 6
theorem p0036 : page 0 0 3 6 = v0036 := by decide +kernel
def v0037 : List ℤ := eval% Generator.hintUpper 16 0 0 3 7
theorem p0037 : page 0 0 3 7 = v0037 := by decide +kernel
def v0038 : List ℤ := eval% Generator.hintUpper 16 0 0 3 8
theorem p0038 : page 0 0 3 8 = v0038 := by decide +kernel
def a003 : List ℤ := eval% stack 0 [v0030,v0031,v0032,v0033,v0034,v0035,v0036,v0037,v0038]
theorem b003 : band 0 0 3 = a003 := by
  change stack 0 [page 0 0 3 0,page 0 0 3 1,page 0 0 3 2,page 0 0 3 3,page 0 0 3 4,page 0 0 3 5,page 0 0 3 6,page 0 0 3 7,page 0 0 3 8] = _
  rw [p0030,p0031,p0032,p0033,p0034,p0035,p0036,p0037,p0038]
  decide +kernel
#print axioms b003
end Uniform2754.Small.Digits.Upper
