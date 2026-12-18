import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v0010 : List ℤ := eval% Generator.hintUpper 16 0 0 1 0
theorem p0010 : page 0 0 1 0 = v0010 := by decide +kernel
def v0011 : List ℤ := eval% Generator.hintUpper 16 0 0 1 1
theorem p0011 : page 0 0 1 1 = v0011 := by decide +kernel
def v0012 : List ℤ := eval% Generator.hintUpper 16 0 0 1 2
theorem p0012 : page 0 0 1 2 = v0012 := by decide +kernel
def v0013 : List ℤ := eval% Generator.hintUpper 16 0 0 1 3
theorem p0013 : page 0 0 1 3 = v0013 := by decide +kernel
def v0014 : List ℤ := eval% Generator.hintUpper 16 0 0 1 4
theorem p0014 : page 0 0 1 4 = v0014 := by decide +kernel
def v0015 : List ℤ := eval% Generator.hintUpper 16 0 0 1 5
theorem p0015 : page 0 0 1 5 = v0015 := by decide +kernel
def v0016 : List ℤ := eval% Generator.hintUpper 16 0 0 1 6
theorem p0016 : page 0 0 1 6 = v0016 := by decide +kernel
def v0017 : List ℤ := eval% Generator.hintUpper 16 0 0 1 7
theorem p0017 : page 0 0 1 7 = v0017 := by decide +kernel
def v0018 : List ℤ := eval% Generator.hintUpper 16 0 0 1 8
theorem p0018 : page 0 0 1 8 = v0018 := by decide +kernel
def a001 : List ℤ := eval% stack 0 [v0010,v0011,v0012,v0013,v0014,v0015,v0016,v0017,v0018]
theorem b001 : band 0 0 1 = a001 := by
  change stack 0 [page 0 0 1 0,page 0 0 1 1,page 0 0 1 2,page 0 0 1 3,page 0 0 1 4,page 0 0 1 5,page 0 0 1 6,page 0 0 1 7,page 0 0 1 8] = _
  rw [p0010,p0011,p0012,p0013,p0014,p0015,p0016,p0017,p0018]
  decide +kernel
#print axioms b001
end Uniform2754.Small.Digits.Upper
