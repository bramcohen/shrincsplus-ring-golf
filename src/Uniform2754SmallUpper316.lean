import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3160 : List ℤ := eval% Generator.hintUpper 64 1 1 6 0
theorem p3160 : page 3 1 6 0 = v3160 := by decide +kernel
def v3161 : List ℤ := eval% Generator.hintUpper 64 1 1 6 1
theorem p3161 : page 3 1 6 1 = v3161 := by decide +kernel
def v3162 : List ℤ := eval% Generator.hintUpper 64 1 1 6 2
theorem p3162 : page 3 1 6 2 = v3162 := by decide +kernel
def v3163 : List ℤ := eval% Generator.hintUpper 64 1 1 6 3
theorem p3163 : page 3 1 6 3 = v3163 := by decide +kernel
def v3164 : List ℤ := eval% Generator.hintUpper 64 1 1 6 4
theorem p3164 : page 3 1 6 4 = v3164 := by decide +kernel
def v3165 : List ℤ := eval% Generator.hintUpper 64 1 1 6 5
theorem p3165 : page 3 1 6 5 = v3165 := by decide +kernel
def v3166 : List ℤ := eval% Generator.hintUpper 64 1 1 6 6
theorem p3166 : page 3 1 6 6 = v3166 := by decide +kernel
def v3167 : List ℤ := eval% Generator.hintUpper 64 1 1 6 7
theorem p3167 : page 3 1 6 7 = v3167 := by decide +kernel
def a316 : List ℤ := eval% stack 1 [v3160,v3161,v3162,v3163,v3164,v3165,v3166,v3167]
theorem b316 : band 3 1 6 = a316 := by
  change stack 1 [page 3 1 6 0,page 3 1 6 1,page 3 1 6 2,page 3 1 6 3,page 3 1 6 4,page 3 1 6 5,page 3 1 6 6,page 3 1 6 7] = _
  rw [p3160,p3161,p3162,p3163,p3164,p3165,p3166,p3167]
  decide +kernel
#print axioms b316
end Uniform2754.Small.Digits.Upper
