import Alias29Check14B
namespace Alias29.Integer.Alias29Check14
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z2 := fetch data 3
def v2 := Tree.read (fun k => broad 16 14 9 k (memo v1)) z2
theorem V2 : v2 = uniform 16 14 2 := certifyBroadFast 16 14 1 v1 z2 V1 (by decide +kernel)
def t2 := fetch data 4
def c2 := Tree.read (uncached 16 14 1 v1 c1) t2
theorem C2 : c2 = phase 16 14 2 := certifyFast 16 14 1 v1 c1 t2 V1 C1 (by decide +kernel)

def z3 := fetch data 5
def v3 := Tree.read (fun k => broad 16 14 8 k (memo v2)) z3
theorem V3 : v3 = uniform 16 14 3 := certifyBroadFast 16 14 2 v2 z3 V2 (by decide +kernel)
def t3 := fetch data 6
def c3 := Tree.read (uncached 16 14 2 v2 c2) t3
theorem C3 : c3 = phase 16 14 3 := certifyFast 16 14 2 v2 c2 t3 V2 C2 (by decide +kernel)
#print axioms C3
end Alias29.Integer.Alias29Check14
