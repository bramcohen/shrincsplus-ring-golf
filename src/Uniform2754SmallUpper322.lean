import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3220 : List ℤ := eval% Generator.hintUpper 64 1 2 2 0
theorem p3220 : page 3 2 2 0 = v3220 := by decide +kernel
def v3221 : List ℤ := eval% Generator.hintUpper 64 1 2 2 1
theorem p3221 : page 3 2 2 1 = v3221 := by decide +kernel
def v3222 : List ℤ := eval% Generator.hintUpper 64 1 2 2 2
theorem p3222 : page 3 2 2 2 = v3222 := by decide +kernel
def v3223 : List ℤ := eval% Generator.hintUpper 64 1 2 2 3
theorem p3223 : page 3 2 2 3 = v3223 := by decide +kernel
def v3224 : List ℤ := eval% Generator.hintUpper 64 1 2 2 4
theorem p3224 : page 3 2 2 4 = v3224 := by decide +kernel
def v3225 : List ℤ := eval% Generator.hintUpper 64 1 2 2 5
theorem p3225 : page 3 2 2 5 = v3225 := by decide +kernel
def v3226 : List ℤ := eval% Generator.hintUpper 64 1 2 2 6
theorem p3226 : page 3 2 2 6 = v3226 := by decide +kernel
def v3227 : List ℤ := eval% Generator.hintUpper 64 1 2 2 7
theorem p3227 : page 3 2 2 7 = v3227 := by decide +kernel
def a322 : List ℤ := eval% stack 2 [v3220,v3221,v3222,v3223,v3224,v3225,v3226,v3227]
theorem b322 : band 3 2 2 = a322 := by
  change stack 2 [page 3 2 2 0,page 3 2 2 1,page 3 2 2 2,page 3 2 2 3,page 3 2 2 4,page 3 2 2 5,page 3 2 2 6,page 3 2 2 7] = _
  rw [p3220,p3221,p3222,p3223,p3224,p3225,p3226,p3227]
  decide +kernel
#print axioms b322
end Uniform2754.Small.Digits.Upper
