import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3070 : List ℤ := eval% Generator.hintUpper 64 1 0 7 0
theorem p3070 : page 3 0 7 0 = v3070 := by decide +kernel
def v3071 : List ℤ := eval% Generator.hintUpper 64 1 0 7 1
theorem p3071 : page 3 0 7 1 = v3071 := by decide +kernel
def v3072 : List ℤ := eval% Generator.hintUpper 64 1 0 7 2
theorem p3072 : page 3 0 7 2 = v3072 := by decide +kernel
def v3073 : List ℤ := eval% Generator.hintUpper 64 1 0 7 3
theorem p3073 : page 3 0 7 3 = v3073 := by decide +kernel
def v3074 : List ℤ := eval% Generator.hintUpper 64 1 0 7 4
theorem p3074 : page 3 0 7 4 = v3074 := by decide +kernel
def v3075 : List ℤ := eval% Generator.hintUpper 64 1 0 7 5
theorem p3075 : page 3 0 7 5 = v3075 := by decide +kernel
def v3076 : List ℤ := eval% Generator.hintUpper 64 1 0 7 6
theorem p3076 : page 3 0 7 6 = v3076 := by decide +kernel
def v3077 : List ℤ := eval% Generator.hintUpper 64 1 0 7 7
theorem p3077 : page 3 0 7 7 = v3077 := by decide +kernel
def a307 : List ℤ := eval% stack 0 [v3070,v3071,v3072,v3073,v3074,v3075,v3076,v3077]
theorem b307 : band 3 0 7 = a307 := by
  change stack 0 [page 3 0 7 0,page 3 0 7 1,page 3 0 7 2,page 3 0 7 3,page 3 0 7 4,page 3 0 7 5,page 3 0 7 6,page 3 0 7 7] = _
  rw [p3070,p3071,p3072,p3073,p3074,p3075,p3076,p3077]
  decide +kernel
#print axioms b307
end Uniform2754.Small.Digits.Upper
