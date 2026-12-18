import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3450 : List ℤ := eval% Generator.hintUpper 64 1 4 5 0
theorem p3450 : page 3 4 5 0 = v3450 := by decide +kernel
def v3451 : List ℤ := eval% Generator.hintUpper 64 1 4 5 1
theorem p3451 : page 3 4 5 1 = v3451 := by decide +kernel
def v3452 : List ℤ := eval% Generator.hintUpper 64 1 4 5 2
theorem p3452 : page 3 4 5 2 = v3452 := by decide +kernel
def v3453 : List ℤ := eval% Generator.hintUpper 64 1 4 5 3
theorem p3453 : page 3 4 5 3 = v3453 := by decide +kernel
def v3454 : List ℤ := eval% Generator.hintUpper 64 1 4 5 4
theorem p3454 : page 3 4 5 4 = v3454 := by decide +kernel
def v3455 : List ℤ := eval% Generator.hintUpper 64 1 4 5 5
theorem p3455 : page 3 4 5 5 = v3455 := by decide +kernel
def v3456 : List ℤ := eval% Generator.hintUpper 64 1 4 5 6
theorem p3456 : page 3 4 5 6 = v3456 := by decide +kernel
def v3457 : List ℤ := eval% Generator.hintUpper 64 1 4 5 7
theorem p3457 : page 3 4 5 7 = v3457 := by decide +kernel
def a345 : List ℤ := eval% stack 4 [v3450,v3451,v3452,v3453,v3454,v3455,v3456,v3457]
theorem b345 : band 3 4 5 = a345 := by
  change stack 4 [page 3 4 5 0,page 3 4 5 1,page 3 4 5 2,page 3 4 5 3,page 3 4 5 4,page 3 4 5 5,page 3 4 5 6,page 3 4 5 7] = _
  rw [p3450,p3451,p3452,p3453,p3454,p3455,p3456,p3457]
  decide +kernel
#print axioms b345
end Uniform2754.Small.Digits.Upper
