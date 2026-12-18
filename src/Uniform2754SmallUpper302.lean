import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3020 : List ℤ := eval% Generator.hintUpper 64 1 0 2 0
theorem p3020 : page 3 0 2 0 = v3020 := by decide +kernel
def v3021 : List ℤ := eval% Generator.hintUpper 64 1 0 2 1
theorem p3021 : page 3 0 2 1 = v3021 := by decide +kernel
def v3022 : List ℤ := eval% Generator.hintUpper 64 1 0 2 2
theorem p3022 : page 3 0 2 2 = v3022 := by decide +kernel
def v3023 : List ℤ := eval% Generator.hintUpper 64 1 0 2 3
theorem p3023 : page 3 0 2 3 = v3023 := by decide +kernel
def v3024 : List ℤ := eval% Generator.hintUpper 64 1 0 2 4
theorem p3024 : page 3 0 2 4 = v3024 := by decide +kernel
def v3025 : List ℤ := eval% Generator.hintUpper 64 1 0 2 5
theorem p3025 : page 3 0 2 5 = v3025 := by decide +kernel
def v3026 : List ℤ := eval% Generator.hintUpper 64 1 0 2 6
theorem p3026 : page 3 0 2 6 = v3026 := by decide +kernel
def v3027 : List ℤ := eval% Generator.hintUpper 64 1 0 2 7
theorem p3027 : page 3 0 2 7 = v3027 := by decide +kernel
def a302 : List ℤ := eval% stack 0 [v3020,v3021,v3022,v3023,v3024,v3025,v3026,v3027]
theorem b302 : band 3 0 2 = a302 := by
  change stack 0 [page 3 0 2 0,page 3 0 2 1,page 3 0 2 2,page 3 0 2 3,page 3 0 2 4,page 3 0 2 5,page 3 0 2 6,page 3 0 2 7] = _
  rw [p3020,p3021,p3022,p3023,p3024,p3025,p3026,p3027]
  decide +kernel
#print axioms b302
end Uniform2754.Small.Digits.Upper
