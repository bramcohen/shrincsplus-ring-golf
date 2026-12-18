import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1330 : List ℤ := eval% Generator.hintUpper 16 1 3 3 0
theorem p1330 : page 1 3 3 0 = v1330 := by decide +kernel
def v1331 : List ℤ := eval% Generator.hintUpper 16 1 3 3 1
theorem p1331 : page 1 3 3 1 = v1331 := by decide +kernel
def v1332 : List ℤ := eval% Generator.hintUpper 16 1 3 3 2
theorem p1332 : page 1 3 3 2 = v1332 := by decide +kernel
def v1333 : List ℤ := eval% Generator.hintUpper 16 1 3 3 3
theorem p1333 : page 1 3 3 3 = v1333 := by decide +kernel
def v1334 : List ℤ := eval% Generator.hintUpper 16 1 3 3 4
theorem p1334 : page 1 3 3 4 = v1334 := by decide +kernel
def v1335 : List ℤ := eval% Generator.hintUpper 16 1 3 3 5
theorem p1335 : page 1 3 3 5 = v1335 := by decide +kernel
def v1336 : List ℤ := eval% Generator.hintUpper 16 1 3 3 6
theorem p1336 : page 1 3 3 6 = v1336 := by decide +kernel
def v1337 : List ℤ := eval% Generator.hintUpper 16 1 3 3 7
theorem p1337 : page 1 3 3 7 = v1337 := by decide +kernel
def a133 : List ℤ := eval% stack 3 [v1330,v1331,v1332,v1333,v1334,v1335,v1336,v1337]
theorem b133 : band 1 3 3 = a133 := by
  change stack 3 [page 1 3 3 0,page 1 3 3 1,page 1 3 3 2,page 1 3 3 3,page 1 3 3 4,page 1 3 3 5,page 1 3 3 6,page 1 3 3 7] = _
  rw [p1330,p1331,p1332,p1333,p1334,p1335,p1336,p1337]
  decide +kernel
#print axioms b133
end Uniform2754.Small.Digits.Upper
