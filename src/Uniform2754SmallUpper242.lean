import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2420 : List ℤ := eval% Generator.hintUpper 32 1 4 2 0
theorem p2420 : page 2 4 2 0 = v2420 := by decide +kernel
def v2421 : List ℤ := eval% Generator.hintUpper 32 1 4 2 1
theorem p2421 : page 2 4 2 1 = v2421 := by decide +kernel
def v2422 : List ℤ := eval% Generator.hintUpper 32 1 4 2 2
theorem p2422 : page 2 4 2 2 = v2422 := by decide +kernel
def v2423 : List ℤ := eval% Generator.hintUpper 32 1 4 2 3
theorem p2423 : page 2 4 2 3 = v2423 := by decide +kernel
def v2424 : List ℤ := eval% Generator.hintUpper 32 1 4 2 4
theorem p2424 : page 2 4 2 4 = v2424 := by decide +kernel
def v2425 : List ℤ := eval% Generator.hintUpper 32 1 4 2 5
theorem p2425 : page 2 4 2 5 = v2425 := by decide +kernel
def v2426 : List ℤ := eval% Generator.hintUpper 32 1 4 2 6
theorem p2426 : page 2 4 2 6 = v2426 := by decide +kernel
def v2427 : List ℤ := eval% Generator.hintUpper 32 1 4 2 7
theorem p2427 : page 2 4 2 7 = v2427 := by decide +kernel
def a242 : List ℤ := eval% stack 4 [v2420,v2421,v2422,v2423,v2424,v2425,v2426,v2427]
theorem b242 : band 2 4 2 = a242 := by
  change stack 4 [page 2 4 2 0,page 2 4 2 1,page 2 4 2 2,page 2 4 2 3,page 2 4 2 4,page 2 4 2 5,page 2 4 2 6,page 2 4 2 7] = _
  rw [p2420,p2421,p2422,p2423,p2424,p2425,p2426,p2427]
  decide +kernel
#print axioms b242
end Uniform2754.Small.Digits.Upper
