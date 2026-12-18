import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0020 : List ℤ := eval% Generator.hintUpper 16 0 0 2 0
theorem p0020 : page 0 0 2 0 = v0020 := by decide +kernel
def v0021 : List ℤ := eval% Generator.hintUpper 16 0 0 2 1
theorem p0021 : page 0 0 2 1 = v0021 := by decide +kernel
def v0022 : List ℤ := eval% Generator.hintUpper 16 0 0 2 2
theorem p0022 : page 0 0 2 2 = v0022 := by decide +kernel
def v0023 : List ℤ := eval% Generator.hintUpper 16 0 0 2 3
theorem p0023 : page 0 0 2 3 = v0023 := by decide +kernel
def v0024 : List ℤ := eval% Generator.hintUpper 16 0 0 2 4
theorem p0024 : page 0 0 2 4 = v0024 := by decide +kernel
def v0025 : List ℤ := eval% Generator.hintUpper 16 0 0 2 5
theorem p0025 : page 0 0 2 5 = v0025 := by decide +kernel
def v0026 : List ℤ := eval% Generator.hintUpper 16 0 0 2 6
theorem p0026 : page 0 0 2 6 = v0026 := by decide +kernel
def v0027 : List ℤ := eval% Generator.hintUpper 16 0 0 2 7
theorem p0027 : page 0 0 2 7 = v0027 := by decide +kernel
def v0028 : List ℤ := eval% Generator.hintUpper 16 0 0 2 8
theorem p0028 : page 0 0 2 8 = v0028 := by decide +kernel
def a002 : List ℤ := eval% stack 0 [v0020,v0021,v0022,v0023,v0024,v0025,v0026,v0027,v0028]
theorem b002 : band 0 0 2 = a002 := by
  change stack 0 [page 0 0 2 0,page 0 0 2 1,page 0 0 2 2,page 0 0 2 3,page 0 0 2 4,page 0 0 2 5,page 0 0 2 6,page 0 0 2 7,page 0 0 2 8] = _
  rw [p0020,p0021,p0022,p0023,p0024,p0025,p0026,p0027,p0028]
  decide +kernel
#print axioms b002
end Uniform2754.Small.Digits.Upper
