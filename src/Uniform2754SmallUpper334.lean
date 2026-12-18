import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3340 : List ℤ := eval% Generator.hintUpper 64 1 3 4 0
theorem p3340 : page 3 3 4 0 = v3340 := by decide +kernel
def v3341 : List ℤ := eval% Generator.hintUpper 64 1 3 4 1
theorem p3341 : page 3 3 4 1 = v3341 := by decide +kernel
def v3342 : List ℤ := eval% Generator.hintUpper 64 1 3 4 2
theorem p3342 : page 3 3 4 2 = v3342 := by decide +kernel
def v3343 : List ℤ := eval% Generator.hintUpper 64 1 3 4 3
theorem p3343 : page 3 3 4 3 = v3343 := by decide +kernel
def v3344 : List ℤ := eval% Generator.hintUpper 64 1 3 4 4
theorem p3344 : page 3 3 4 4 = v3344 := by decide +kernel
def v3345 : List ℤ := eval% Generator.hintUpper 64 1 3 4 5
theorem p3345 : page 3 3 4 5 = v3345 := by decide +kernel
def v3346 : List ℤ := eval% Generator.hintUpper 64 1 3 4 6
theorem p3346 : page 3 3 4 6 = v3346 := by decide +kernel
def v3347 : List ℤ := eval% Generator.hintUpper 64 1 3 4 7
theorem p3347 : page 3 3 4 7 = v3347 := by decide +kernel
def a334 : List ℤ := eval% stack 3 [v3340,v3341,v3342,v3343,v3344,v3345,v3346,v3347]
theorem b334 : band 3 3 4 = a334 := by
  change stack 3 [page 3 3 4 0,page 3 3 4 1,page 3 3 4 2,page 3 3 4 3,page 3 3 4 4,page 3 3 4 5,page 3 3 4 6,page 3 3 4 7] = _
  rw [p3340,p3341,p3342,p3343,p3344,p3345,p3346,p3347]
  decide +kernel
#print axioms b334
end Uniform2754.Small.Digits.Upper
