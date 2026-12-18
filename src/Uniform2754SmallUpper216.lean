import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2160 : List ℤ := eval% Generator.hintUpper 32 1 1 6 0
theorem p2160 : page 2 1 6 0 = v2160 := by decide +kernel
def v2161 : List ℤ := eval% Generator.hintUpper 32 1 1 6 1
theorem p2161 : page 2 1 6 1 = v2161 := by decide +kernel
def v2162 : List ℤ := eval% Generator.hintUpper 32 1 1 6 2
theorem p2162 : page 2 1 6 2 = v2162 := by decide +kernel
def v2163 : List ℤ := eval% Generator.hintUpper 32 1 1 6 3
theorem p2163 : page 2 1 6 3 = v2163 := by decide +kernel
def v2164 : List ℤ := eval% Generator.hintUpper 32 1 1 6 4
theorem p2164 : page 2 1 6 4 = v2164 := by decide +kernel
def v2165 : List ℤ := eval% Generator.hintUpper 32 1 1 6 5
theorem p2165 : page 2 1 6 5 = v2165 := by decide +kernel
def v2166 : List ℤ := eval% Generator.hintUpper 32 1 1 6 6
theorem p2166 : page 2 1 6 6 = v2166 := by decide +kernel
def v2167 : List ℤ := eval% Generator.hintUpper 32 1 1 6 7
theorem p2167 : page 2 1 6 7 = v2167 := by decide +kernel
def a216 : List ℤ := eval% stack 1 [v2160,v2161,v2162,v2163,v2164,v2165,v2166,v2167]
theorem b216 : band 2 1 6 = a216 := by
  change stack 1 [page 2 1 6 0,page 2 1 6 1,page 2 1 6 2,page 2 1 6 3,page 2 1 6 4,page 2 1 6 5,page 2 1 6 6,page 2 1 6 7] = _
  rw [p2160,p2161,p2162,p2163,p2164,p2165,p2166,p2167]
  decide +kernel
#print axioms b216
end Uniform2754.Small.Digits.Upper
