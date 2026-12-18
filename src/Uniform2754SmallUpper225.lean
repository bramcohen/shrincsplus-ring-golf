import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2250 : List ℤ := eval% Generator.hintUpper 32 1 2 5 0
theorem p2250 : page 2 2 5 0 = v2250 := by decide +kernel
def v2251 : List ℤ := eval% Generator.hintUpper 32 1 2 5 1
theorem p2251 : page 2 2 5 1 = v2251 := by decide +kernel
def v2252 : List ℤ := eval% Generator.hintUpper 32 1 2 5 2
theorem p2252 : page 2 2 5 2 = v2252 := by decide +kernel
def v2253 : List ℤ := eval% Generator.hintUpper 32 1 2 5 3
theorem p2253 : page 2 2 5 3 = v2253 := by decide +kernel
def v2254 : List ℤ := eval% Generator.hintUpper 32 1 2 5 4
theorem p2254 : page 2 2 5 4 = v2254 := by decide +kernel
def v2255 : List ℤ := eval% Generator.hintUpper 32 1 2 5 5
theorem p2255 : page 2 2 5 5 = v2255 := by decide +kernel
def v2256 : List ℤ := eval% Generator.hintUpper 32 1 2 5 6
theorem p2256 : page 2 2 5 6 = v2256 := by decide +kernel
def v2257 : List ℤ := eval% Generator.hintUpper 32 1 2 5 7
theorem p2257 : page 2 2 5 7 = v2257 := by decide +kernel
def a225 : List ℤ := eval% stack 2 [v2250,v2251,v2252,v2253,v2254,v2255,v2256,v2257]
theorem b225 : band 2 2 5 = a225 := by
  change stack 2 [page 2 2 5 0,page 2 2 5 1,page 2 2 5 2,page 2 2 5 3,page 2 2 5 4,page 2 2 5 5,page 2 2 5 6,page 2 2 5 7] = _
  rw [p2250,p2251,p2252,p2253,p2254,p2255,p2256,p2257]
  decide +kernel
#print axioms b225
end Uniform2754.Small.Digits.Upper
