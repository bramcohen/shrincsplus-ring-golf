import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1020 : List ℤ := eval% Generator.hintUpper 16 1 0 2 0
theorem p1020 : page 1 0 2 0 = v1020 := by decide +kernel
def v1021 : List ℤ := eval% Generator.hintUpper 16 1 0 2 1
theorem p1021 : page 1 0 2 1 = v1021 := by decide +kernel
def v1022 : List ℤ := eval% Generator.hintUpper 16 1 0 2 2
theorem p1022 : page 1 0 2 2 = v1022 := by decide +kernel
def v1023 : List ℤ := eval% Generator.hintUpper 16 1 0 2 3
theorem p1023 : page 1 0 2 3 = v1023 := by decide +kernel
def v1024 : List ℤ := eval% Generator.hintUpper 16 1 0 2 4
theorem p1024 : page 1 0 2 4 = v1024 := by decide +kernel
def v1025 : List ℤ := eval% Generator.hintUpper 16 1 0 2 5
theorem p1025 : page 1 0 2 5 = v1025 := by decide +kernel
def v1026 : List ℤ := eval% Generator.hintUpper 16 1 0 2 6
theorem p1026 : page 1 0 2 6 = v1026 := by decide +kernel
def v1027 : List ℤ := eval% Generator.hintUpper 16 1 0 2 7
theorem p1027 : page 1 0 2 7 = v1027 := by decide +kernel
def a102 : List ℤ := eval% stack 0 [v1020,v1021,v1022,v1023,v1024,v1025,v1026,v1027]
theorem b102 : band 1 0 2 = a102 := by
  change stack 0 [page 1 0 2 0,page 1 0 2 1,page 1 0 2 2,page 1 0 2 3,page 1 0 2 4,page 1 0 2 5,page 1 0 2 6,page 1 0 2 7] = _
  rw [p1020,p1021,p1022,p1023,p1024,p1025,p1026,p1027]
  decide +kernel
#print axioms b102
end Uniform2754.Small.Digits.Upper
