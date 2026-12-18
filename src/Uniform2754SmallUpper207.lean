import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2070 : List ℤ := eval% Generator.hintUpper 32 1 0 7 0
theorem p2070 : page 2 0 7 0 = v2070 := by decide +kernel
def v2071 : List ℤ := eval% Generator.hintUpper 32 1 0 7 1
theorem p2071 : page 2 0 7 1 = v2071 := by decide +kernel
def v2072 : List ℤ := eval% Generator.hintUpper 32 1 0 7 2
theorem p2072 : page 2 0 7 2 = v2072 := by decide +kernel
def v2073 : List ℤ := eval% Generator.hintUpper 32 1 0 7 3
theorem p2073 : page 2 0 7 3 = v2073 := by decide +kernel
def v2074 : List ℤ := eval% Generator.hintUpper 32 1 0 7 4
theorem p2074 : page 2 0 7 4 = v2074 := by decide +kernel
def v2075 : List ℤ := eval% Generator.hintUpper 32 1 0 7 5
theorem p2075 : page 2 0 7 5 = v2075 := by decide +kernel
def v2076 : List ℤ := eval% Generator.hintUpper 32 1 0 7 6
theorem p2076 : page 2 0 7 6 = v2076 := by decide +kernel
def v2077 : List ℤ := eval% Generator.hintUpper 32 1 0 7 7
theorem p2077 : page 2 0 7 7 = v2077 := by decide +kernel
def a207 : List ℤ := eval% stack 0 [v2070,v2071,v2072,v2073,v2074,v2075,v2076,v2077]
theorem b207 : band 2 0 7 = a207 := by
  change stack 0 [page 2 0 7 0,page 2 0 7 1,page 2 0 7 2,page 2 0 7 3,page 2 0 7 4,page 2 0 7 5,page 2 0 7 6,page 2 0 7 7] = _
  rw [p2070,p2071,p2072,p2073,p2074,p2075,p2076,p2077]
  decide +kernel
#print axioms b207
end Uniform2754.Small.Digits.Upper
