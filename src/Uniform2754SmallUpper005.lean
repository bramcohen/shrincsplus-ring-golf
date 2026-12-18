import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0050 : List ℤ := eval% Generator.hintUpper 16 0 0 5 0
theorem p0050 : page 0 0 5 0 = v0050 := by decide +kernel
def v0051 : List ℤ := eval% Generator.hintUpper 16 0 0 5 1
theorem p0051 : page 0 0 5 1 = v0051 := by decide +kernel
def v0052 : List ℤ := eval% Generator.hintUpper 16 0 0 5 2
theorem p0052 : page 0 0 5 2 = v0052 := by decide +kernel
def v0053 : List ℤ := eval% Generator.hintUpper 16 0 0 5 3
theorem p0053 : page 0 0 5 3 = v0053 := by decide +kernel
def v0054 : List ℤ := eval% Generator.hintUpper 16 0 0 5 4
theorem p0054 : page 0 0 5 4 = v0054 := by decide +kernel
def v0055 : List ℤ := eval% Generator.hintUpper 16 0 0 5 5
theorem p0055 : page 0 0 5 5 = v0055 := by decide +kernel
def v0056 : List ℤ := eval% Generator.hintUpper 16 0 0 5 6
theorem p0056 : page 0 0 5 6 = v0056 := by decide +kernel
def v0057 : List ℤ := eval% Generator.hintUpper 16 0 0 5 7
theorem p0057 : page 0 0 5 7 = v0057 := by decide +kernel
def v0058 : List ℤ := eval% Generator.hintUpper 16 0 0 5 8
theorem p0058 : page 0 0 5 8 = v0058 := by decide +kernel
def a005 : List ℤ := eval% stack 0 [v0050,v0051,v0052,v0053,v0054,v0055,v0056,v0057,v0058]
theorem b005 : band 0 0 5 = a005 := by
  change stack 0 [page 0 0 5 0,page 0 0 5 1,page 0 0 5 2,page 0 0 5 3,page 0 0 5 4,page 0 0 5 5,page 0 0 5 6,page 0 0 5 7,page 0 0 5 8] = _
  rw [p0050,p0051,p0052,p0053,p0054,p0055,p0056,p0057,p0058]
  decide +kernel
#print axioms b005
end Uniform2754.Small.Digits.Upper
