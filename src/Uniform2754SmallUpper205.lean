import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2050 : List ℤ := eval% Generator.hintUpper 32 1 0 5 0
theorem p2050 : page 2 0 5 0 = v2050 := by decide +kernel
def v2051 : List ℤ := eval% Generator.hintUpper 32 1 0 5 1
theorem p2051 : page 2 0 5 1 = v2051 := by decide +kernel
def v2052 : List ℤ := eval% Generator.hintUpper 32 1 0 5 2
theorem p2052 : page 2 0 5 2 = v2052 := by decide +kernel
def v2053 : List ℤ := eval% Generator.hintUpper 32 1 0 5 3
theorem p2053 : page 2 0 5 3 = v2053 := by decide +kernel
def v2054 : List ℤ := eval% Generator.hintUpper 32 1 0 5 4
theorem p2054 : page 2 0 5 4 = v2054 := by decide +kernel
def v2055 : List ℤ := eval% Generator.hintUpper 32 1 0 5 5
theorem p2055 : page 2 0 5 5 = v2055 := by decide +kernel
def v2056 : List ℤ := eval% Generator.hintUpper 32 1 0 5 6
theorem p2056 : page 2 0 5 6 = v2056 := by decide +kernel
def v2057 : List ℤ := eval% Generator.hintUpper 32 1 0 5 7
theorem p2057 : page 2 0 5 7 = v2057 := by decide +kernel
def a205 : List ℤ := eval% stack 0 [v2050,v2051,v2052,v2053,v2054,v2055,v2056,v2057]
theorem b205 : band 2 0 5 = a205 := by
  change stack 0 [page 2 0 5 0,page 2 0 5 1,page 2 0 5 2,page 2 0 5 3,page 2 0 5 4,page 2 0 5 5,page 2 0 5 6,page 2 0 5 7] = _
  rw [p2050,p2051,p2052,p2053,p2054,p2055,p2056,p2057]
  decide +kernel
#print axioms b205
end Uniform2754.Small.Digits.Upper
