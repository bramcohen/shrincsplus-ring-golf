import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3430 : List ℤ := eval% Generator.hintUpper 64 1 4 3 0
theorem p3430 : page 3 4 3 0 = v3430 := by decide +kernel
def v3431 : List ℤ := eval% Generator.hintUpper 64 1 4 3 1
theorem p3431 : page 3 4 3 1 = v3431 := by decide +kernel
def v3432 : List ℤ := eval% Generator.hintUpper 64 1 4 3 2
theorem p3432 : page 3 4 3 2 = v3432 := by decide +kernel
def v3433 : List ℤ := eval% Generator.hintUpper 64 1 4 3 3
theorem p3433 : page 3 4 3 3 = v3433 := by decide +kernel
def v3434 : List ℤ := eval% Generator.hintUpper 64 1 4 3 4
theorem p3434 : page 3 4 3 4 = v3434 := by decide +kernel
def v3435 : List ℤ := eval% Generator.hintUpper 64 1 4 3 5
theorem p3435 : page 3 4 3 5 = v3435 := by decide +kernel
def v3436 : List ℤ := eval% Generator.hintUpper 64 1 4 3 6
theorem p3436 : page 3 4 3 6 = v3436 := by decide +kernel
def v3437 : List ℤ := eval% Generator.hintUpper 64 1 4 3 7
theorem p3437 : page 3 4 3 7 = v3437 := by decide +kernel
def a343 : List ℤ := eval% stack 4 [v3430,v3431,v3432,v3433,v3434,v3435,v3436,v3437]
theorem b343 : band 3 4 3 = a343 := by
  change stack 4 [page 3 4 3 0,page 3 4 3 1,page 3 4 3 2,page 3 4 3 3,page 3 4 3 4,page 3 4 3 5,page 3 4 3 6,page 3 4 3 7] = _
  rw [p3430,p3431,p3432,p3433,p3434,p3435,p3436,p3437]
  decide +kernel
#print axioms b343
end Uniform2754.Small.Digits.Upper
