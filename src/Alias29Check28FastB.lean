import Alias29Check28FastA

namespace Alias29.Integer.Alias29Check28Fast
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z1 := fetch data 1
def v1 := Tree.read (fun k => broad 16 28 10 k (memo v0)) z1
theorem V1 : v1 = uniform 16 28 1 := certifyBroadFast 16 28 0 v0 z1 V0 (by decide +kernel)
def t1 := fetch data 2
def c1 := Tree.read (uncached 16 28 0 v0 a0) t1
theorem C1 : c1 = phase 16 28 1 := certifyFast 16 28 0 v0 a0 t1 V0 A0 (by decide +kernel)
#print axioms C1
end Alias29.Integer.Alias29Check28Fast
