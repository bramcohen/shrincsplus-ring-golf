import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1300 : List ℤ := eval% Generator.hintUpper 16 1 3 0 0
theorem p1300 : page 1 3 0 0 = v1300 := by decide +kernel
def v1301 : List ℤ := eval% Generator.hintUpper 16 1 3 0 1
theorem p1301 : page 1 3 0 1 = v1301 := by decide +kernel
def v1302 : List ℤ := eval% Generator.hintUpper 16 1 3 0 2
theorem p1302 : page 1 3 0 2 = v1302 := by decide +kernel
def v1303 : List ℤ := eval% Generator.hintUpper 16 1 3 0 3
theorem p1303 : page 1 3 0 3 = v1303 := by decide +kernel
def v1304 : List ℤ := eval% Generator.hintUpper 16 1 3 0 4
theorem p1304 : page 1 3 0 4 = v1304 := by decide +kernel
def v1305 : List ℤ := eval% Generator.hintUpper 16 1 3 0 5
theorem p1305 : page 1 3 0 5 = v1305 := by decide +kernel
def v1306 : List ℤ := eval% Generator.hintUpper 16 1 3 0 6
theorem p1306 : page 1 3 0 6 = v1306 := by decide +kernel
def v1307 : List ℤ := eval% Generator.hintUpper 16 1 3 0 7
theorem p1307 : page 1 3 0 7 = v1307 := by decide +kernel
def a130 : List ℤ := eval% stack 3 [v1300,v1301,v1302,v1303,v1304,v1305,v1306,v1307]
theorem b130 : band 1 3 0 = a130 := by
  change stack 3 [page 1 3 0 0,page 1 3 0 1,page 1 3 0 2,page 1 3 0 3,page 1 3 0 4,page 1 3 0 5,page 1 3 0 6,page 1 3 0 7] = _
  rw [p1300,p1301,p1302,p1303,p1304,p1305,p1306,p1307]
  decide +kernel
#print axioms b130
end Uniform2754.Small.Digits.Upper
