import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2150 : List ℤ := eval% Generator.hintUpper 32 1 1 5 0
theorem p2150 : page 2 1 5 0 = v2150 := by decide +kernel
def v2151 : List ℤ := eval% Generator.hintUpper 32 1 1 5 1
theorem p2151 : page 2 1 5 1 = v2151 := by decide +kernel
def v2152 : List ℤ := eval% Generator.hintUpper 32 1 1 5 2
theorem p2152 : page 2 1 5 2 = v2152 := by decide +kernel
def v2153 : List ℤ := eval% Generator.hintUpper 32 1 1 5 3
theorem p2153 : page 2 1 5 3 = v2153 := by decide +kernel
def v2154 : List ℤ := eval% Generator.hintUpper 32 1 1 5 4
theorem p2154 : page 2 1 5 4 = v2154 := by decide +kernel
def v2155 : List ℤ := eval% Generator.hintUpper 32 1 1 5 5
theorem p2155 : page 2 1 5 5 = v2155 := by decide +kernel
def v2156 : List ℤ := eval% Generator.hintUpper 32 1 1 5 6
theorem p2156 : page 2 1 5 6 = v2156 := by decide +kernel
def v2157 : List ℤ := eval% Generator.hintUpper 32 1 1 5 7
theorem p2157 : page 2 1 5 7 = v2157 := by decide +kernel
def a215 : List ℤ := eval% stack 1 [v2150,v2151,v2152,v2153,v2154,v2155,v2156,v2157]
theorem b215 : band 2 1 5 = a215 := by
  change stack 1 [page 2 1 5 0,page 2 1 5 1,page 2 1 5 2,page 2 1 5 3,page 2 1 5 4,page 2 1 5 5,page 2 1 5 6,page 2 1 5 7] = _
  rw [p2150,p2151,p2152,p2153,p2154,p2155,p2156,p2157]
  decide +kernel
#print axioms b215
end Uniform2754.Small.Digits.Upper
