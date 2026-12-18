import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v3010 : List ℤ := eval% Generator.hintUpper 64 1 0 1 0
theorem p3010 : page 3 0 1 0 = v3010 := by decide +kernel
def v3011 : List ℤ := eval% Generator.hintUpper 64 1 0 1 1
theorem p3011 : page 3 0 1 1 = v3011 := by decide +kernel
def v3012 : List ℤ := eval% Generator.hintUpper 64 1 0 1 2
theorem p3012 : page 3 0 1 2 = v3012 := by decide +kernel
def v3013 : List ℤ := eval% Generator.hintUpper 64 1 0 1 3
theorem p3013 : page 3 0 1 3 = v3013 := by decide +kernel
def v3014 : List ℤ := eval% Generator.hintUpper 64 1 0 1 4
theorem p3014 : page 3 0 1 4 = v3014 := by decide +kernel
def v3015 : List ℤ := eval% Generator.hintUpper 64 1 0 1 5
theorem p3015 : page 3 0 1 5 = v3015 := by decide +kernel
def v3016 : List ℤ := eval% Generator.hintUpper 64 1 0 1 6
theorem p3016 : page 3 0 1 6 = v3016 := by decide +kernel
def v3017 : List ℤ := eval% Generator.hintUpper 64 1 0 1 7
theorem p3017 : page 3 0 1 7 = v3017 := by decide +kernel
def a301 : List ℤ := eval% stack 0 [v3010,v3011,v3012,v3013,v3014,v3015,v3016,v3017]
theorem b301 : band 3 0 1 = a301 := by
  change stack 0 [page 3 0 1 0,page 3 0 1 1,page 3 0 1 2,page 3 0 1 3,page 3 0 1 4,page 3 0 1 5,page 3 0 1 6,page 3 0 1 7] = _
  rw [p3010,p3011,p3012,p3013,p3014,p3015,p3016,p3017]
  decide +kernel
#print axioms b301
end Uniform2754.Small.Digits.Upper
