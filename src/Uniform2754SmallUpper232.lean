import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2320 : List ℤ := eval% Generator.hintUpper 32 1 3 2 0
theorem p2320 : page 2 3 2 0 = v2320 := by decide +kernel
def v2321 : List ℤ := eval% Generator.hintUpper 32 1 3 2 1
theorem p2321 : page 2 3 2 1 = v2321 := by decide +kernel
def v2322 : List ℤ := eval% Generator.hintUpper 32 1 3 2 2
theorem p2322 : page 2 3 2 2 = v2322 := by decide +kernel
def v2323 : List ℤ := eval% Generator.hintUpper 32 1 3 2 3
theorem p2323 : page 2 3 2 3 = v2323 := by decide +kernel
def v2324 : List ℤ := eval% Generator.hintUpper 32 1 3 2 4
theorem p2324 : page 2 3 2 4 = v2324 := by decide +kernel
def v2325 : List ℤ := eval% Generator.hintUpper 32 1 3 2 5
theorem p2325 : page 2 3 2 5 = v2325 := by decide +kernel
def v2326 : List ℤ := eval% Generator.hintUpper 32 1 3 2 6
theorem p2326 : page 2 3 2 6 = v2326 := by decide +kernel
def v2327 : List ℤ := eval% Generator.hintUpper 32 1 3 2 7
theorem p2327 : page 2 3 2 7 = v2327 := by decide +kernel
def a232 : List ℤ := eval% stack 3 [v2320,v2321,v2322,v2323,v2324,v2325,v2326,v2327]
theorem b232 : band 2 3 2 = a232 := by
  change stack 3 [page 2 3 2 0,page 2 3 2 1,page 2 3 2 2,page 2 3 2 3,page 2 3 2 4,page 2 3 2 5,page 2 3 2 6,page 2 3 2 7] = _
  rw [p2320,p2321,p2322,p2323,p2324,p2325,p2326,p2327]
  decide +kernel
#print axioms b232
end Uniform2754.Small.Digits.Upper
