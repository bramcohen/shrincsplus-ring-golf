import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2410 : List ℤ := eval% Generator.hintUpper 32 1 4 1 0
theorem p2410 : page 2 4 1 0 = v2410 := by decide +kernel
def v2411 : List ℤ := eval% Generator.hintUpper 32 1 4 1 1
theorem p2411 : page 2 4 1 1 = v2411 := by decide +kernel
def v2412 : List ℤ := eval% Generator.hintUpper 32 1 4 1 2
theorem p2412 : page 2 4 1 2 = v2412 := by decide +kernel
def v2413 : List ℤ := eval% Generator.hintUpper 32 1 4 1 3
theorem p2413 : page 2 4 1 3 = v2413 := by decide +kernel
def v2414 : List ℤ := eval% Generator.hintUpper 32 1 4 1 4
theorem p2414 : page 2 4 1 4 = v2414 := by decide +kernel
def v2415 : List ℤ := eval% Generator.hintUpper 32 1 4 1 5
theorem p2415 : page 2 4 1 5 = v2415 := by decide +kernel
def v2416 : List ℤ := eval% Generator.hintUpper 32 1 4 1 6
theorem p2416 : page 2 4 1 6 = v2416 := by decide +kernel
def v2417 : List ℤ := eval% Generator.hintUpper 32 1 4 1 7
theorem p2417 : page 2 4 1 7 = v2417 := by decide +kernel
def a241 : List ℤ := eval% stack 4 [v2410,v2411,v2412,v2413,v2414,v2415,v2416,v2417]
theorem b241 : band 2 4 1 = a241 := by
  change stack 4 [page 2 4 1 0,page 2 4 1 1,page 2 4 1 2,page 2 4 1 3,page 2 4 1 4,page 2 4 1 5,page 2 4 1 6,page 2 4 1 7] = _
  rw [p2410,p2411,p2412,p2413,p2414,p2415,p2416,p2417]
  decide +kernel
#print axioms b241
end Uniform2754.Small.Digits.Upper
