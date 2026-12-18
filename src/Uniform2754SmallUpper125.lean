import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v1250 : List ℤ := eval% Generator.hintUpper 16 1 2 5 0
theorem p1250 : page 1 2 5 0 = v1250 := by decide +kernel
def v1251 : List ℤ := eval% Generator.hintUpper 16 1 2 5 1
theorem p1251 : page 1 2 5 1 = v1251 := by decide +kernel
def v1252 : List ℤ := eval% Generator.hintUpper 16 1 2 5 2
theorem p1252 : page 1 2 5 2 = v1252 := by decide +kernel
def v1253 : List ℤ := eval% Generator.hintUpper 16 1 2 5 3
theorem p1253 : page 1 2 5 3 = v1253 := by decide +kernel
def v1254 : List ℤ := eval% Generator.hintUpper 16 1 2 5 4
theorem p1254 : page 1 2 5 4 = v1254 := by decide +kernel
def v1255 : List ℤ := eval% Generator.hintUpper 16 1 2 5 5
theorem p1255 : page 1 2 5 5 = v1255 := by decide +kernel
def v1256 : List ℤ := eval% Generator.hintUpper 16 1 2 5 6
theorem p1256 : page 1 2 5 6 = v1256 := by decide +kernel
def v1257 : List ℤ := eval% Generator.hintUpper 16 1 2 5 7
theorem p1257 : page 1 2 5 7 = v1257 := by decide +kernel
def a125 : List ℤ := eval% stack 2 [v1250,v1251,v1252,v1253,v1254,v1255,v1256,v1257]
theorem b125 : band 1 2 5 = a125 := by
  change stack 2 [page 1 2 5 0,page 1 2 5 1,page 1 2 5 2,page 1 2 5 3,page 1 2 5 4,page 1 2 5 5,page 1 2 5 6,page 1 2 5 7] = _
  rw [p1250,p1251,p1252,p1253,p1254,p1255,p1256,p1257]
  decide +kernel
#print axioms b125
end Uniform2754.Small.Digits.Upper
