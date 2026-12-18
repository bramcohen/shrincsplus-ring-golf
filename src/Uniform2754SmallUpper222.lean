import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2220 : List ℤ := eval% Generator.hintUpper 32 1 2 2 0
theorem p2220 : page 2 2 2 0 = v2220 := by decide +kernel
def v2221 : List ℤ := eval% Generator.hintUpper 32 1 2 2 1
theorem p2221 : page 2 2 2 1 = v2221 := by decide +kernel
def v2222 : List ℤ := eval% Generator.hintUpper 32 1 2 2 2
theorem p2222 : page 2 2 2 2 = v2222 := by decide +kernel
def v2223 : List ℤ := eval% Generator.hintUpper 32 1 2 2 3
theorem p2223 : page 2 2 2 3 = v2223 := by decide +kernel
def v2224 : List ℤ := eval% Generator.hintUpper 32 1 2 2 4
theorem p2224 : page 2 2 2 4 = v2224 := by decide +kernel
def v2225 : List ℤ := eval% Generator.hintUpper 32 1 2 2 5
theorem p2225 : page 2 2 2 5 = v2225 := by decide +kernel
def v2226 : List ℤ := eval% Generator.hintUpper 32 1 2 2 6
theorem p2226 : page 2 2 2 6 = v2226 := by decide +kernel
def v2227 : List ℤ := eval% Generator.hintUpper 32 1 2 2 7
theorem p2227 : page 2 2 2 7 = v2227 := by decide +kernel
def a222 : List ℤ := eval% stack 2 [v2220,v2221,v2222,v2223,v2224,v2225,v2226,v2227]
theorem b222 : band 2 2 2 = a222 := by
  change stack 2 [page 2 2 2 0,page 2 2 2 1,page 2 2 2 2,page 2 2 2 3,page 2 2 2 4,page 2 2 2 5,page 2 2 2 6,page 2 2 2 7] = _
  rw [p2220,p2221,p2222,p2223,p2224,p2225,p2226,p2227]
  decide +kernel
#print axioms b222
end Uniform2754.Small.Digits.Upper
