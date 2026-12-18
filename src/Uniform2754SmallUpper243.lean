import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2430 : List ℤ := eval% Generator.hintUpper 32 1 4 3 0
theorem p2430 : page 2 4 3 0 = v2430 := by decide +kernel
def v2431 : List ℤ := eval% Generator.hintUpper 32 1 4 3 1
theorem p2431 : page 2 4 3 1 = v2431 := by decide +kernel
def v2432 : List ℤ := eval% Generator.hintUpper 32 1 4 3 2
theorem p2432 : page 2 4 3 2 = v2432 := by decide +kernel
def v2433 : List ℤ := eval% Generator.hintUpper 32 1 4 3 3
theorem p2433 : page 2 4 3 3 = v2433 := by decide +kernel
def v2434 : List ℤ := eval% Generator.hintUpper 32 1 4 3 4
theorem p2434 : page 2 4 3 4 = v2434 := by decide +kernel
def v2435 : List ℤ := eval% Generator.hintUpper 32 1 4 3 5
theorem p2435 : page 2 4 3 5 = v2435 := by decide +kernel
def v2436 : List ℤ := eval% Generator.hintUpper 32 1 4 3 6
theorem p2436 : page 2 4 3 6 = v2436 := by decide +kernel
def v2437 : List ℤ := eval% Generator.hintUpper 32 1 4 3 7
theorem p2437 : page 2 4 3 7 = v2437 := by decide +kernel
def a243 : List ℤ := eval% stack 4 [v2430,v2431,v2432,v2433,v2434,v2435,v2436,v2437]
theorem b243 : band 2 4 3 = a243 := by
  change stack 4 [page 2 4 3 0,page 2 4 3 1,page 2 4 3 2,page 2 4 3 3,page 2 4 3 4,page 2 4 3 5,page 2 4 3 6,page 2 4 3 7] = _
  rw [p2430,p2431,p2432,p2433,p2434,p2435,p2436,p2437]
  decide +kernel
#print axioms b243
end Uniform2754.Small.Digits.Upper
