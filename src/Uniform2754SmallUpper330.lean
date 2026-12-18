import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3300 : List ℤ := eval% Generator.hintUpper 64 1 3 0 0
theorem p3300 : page 3 3 0 0 = v3300 := by decide +kernel
def v3301 : List ℤ := eval% Generator.hintUpper 64 1 3 0 1
theorem p3301 : page 3 3 0 1 = v3301 := by decide +kernel
def v3302 : List ℤ := eval% Generator.hintUpper 64 1 3 0 2
theorem p3302 : page 3 3 0 2 = v3302 := by decide +kernel
def v3303 : List ℤ := eval% Generator.hintUpper 64 1 3 0 3
theorem p3303 : page 3 3 0 3 = v3303 := by decide +kernel
def v3304 : List ℤ := eval% Generator.hintUpper 64 1 3 0 4
theorem p3304 : page 3 3 0 4 = v3304 := by decide +kernel
def v3305 : List ℤ := eval% Generator.hintUpper 64 1 3 0 5
theorem p3305 : page 3 3 0 5 = v3305 := by decide +kernel
def v3306 : List ℤ := eval% Generator.hintUpper 64 1 3 0 6
theorem p3306 : page 3 3 0 6 = v3306 := by decide +kernel
def v3307 : List ℤ := eval% Generator.hintUpper 64 1 3 0 7
theorem p3307 : page 3 3 0 7 = v3307 := by decide +kernel
def a330 : List ℤ := eval% stack 3 [v3300,v3301,v3302,v3303,v3304,v3305,v3306,v3307]
theorem b330 : band 3 3 0 = a330 := by
  change stack 3 [page 3 3 0 0,page 3 3 0 1,page 3 3 0 2,page 3 3 0 3,page 3 3 0 4,page 3 3 0 5,page 3 3 0 6,page 3 3 0 7] = _
  rw [p3300,p3301,p3302,p3303,p3304,p3305,p3306,p3307]
  decide +kernel
#print axioms b330
end Uniform2754.Small.Digits.Upper
