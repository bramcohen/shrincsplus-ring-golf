import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1220 : List ℤ := eval% Generator.hintUpper 16 1 2 2 0
theorem p1220 : page 1 2 2 0 = v1220 := by decide +kernel
def v1221 : List ℤ := eval% Generator.hintUpper 16 1 2 2 1
theorem p1221 : page 1 2 2 1 = v1221 := by decide +kernel
def v1222 : List ℤ := eval% Generator.hintUpper 16 1 2 2 2
theorem p1222 : page 1 2 2 2 = v1222 := by decide +kernel
def v1223 : List ℤ := eval% Generator.hintUpper 16 1 2 2 3
theorem p1223 : page 1 2 2 3 = v1223 := by decide +kernel
def v1224 : List ℤ := eval% Generator.hintUpper 16 1 2 2 4
theorem p1224 : page 1 2 2 4 = v1224 := by decide +kernel
def v1225 : List ℤ := eval% Generator.hintUpper 16 1 2 2 5
theorem p1225 : page 1 2 2 5 = v1225 := by decide +kernel
def v1226 : List ℤ := eval% Generator.hintUpper 16 1 2 2 6
theorem p1226 : page 1 2 2 6 = v1226 := by decide +kernel
def v1227 : List ℤ := eval% Generator.hintUpper 16 1 2 2 7
theorem p1227 : page 1 2 2 7 = v1227 := by decide +kernel
def a122 : List ℤ := eval% stack 2 [v1220,v1221,v1222,v1223,v1224,v1225,v1226,v1227]
theorem b122 : band 1 2 2 = a122 := by
  change stack 2 [page 1 2 2 0,page 1 2 2 1,page 1 2 2 2,page 1 2 2 3,page 1 2 2 4,page 1 2 2 5,page 1 2 2 6,page 1 2 2 7] = _
  rw [p1220,p1221,p1222,p1223,p1224,p1225,p1226,p1227]
  decide +kernel
#print axioms b122
end Uniform2754.Small.Digits.Upper
