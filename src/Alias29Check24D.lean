import Alias29Check24C
namespace Alias29.Integer.Alias29Check24
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z4 := fetch data 7
def v4 := Tree.read (fun k => broad 16 24 7 k (memo v3)) z4
theorem V4 : v4 = uniform 16 24 4 := certifyBroadFast 16 24 3 v3 z4 V3 (by decide +kernel)
def t4 := fetch data 8
def c4 := Tree.read (uncached 16 24 3 v3 c3) t4
theorem C4 : c4 = phase 16 24 4 := certifyFast 16 24 3 v3 c3 t4 V3 C3 (by decide +kernel)

def z5 := fetch data 9
def v5 := Tree.read (fun k => broad 16 24 6 k (memo v4)) z5
theorem V5 : v5 = uniform 16 24 5 := certifyBroadFast 16 24 4 v4 z5 V4 (by decide +kernel)
def t5 := fetch data 10
def c5 := Tree.read (uncached 16 24 4 v4 c4) t5
theorem C5 : c5 = phase 16 24 5 := certifyFast 16 24 4 v4 c4 t5 V4 C4 (by decide +kernel)
#print axioms C5
end Alias29.Integer.Alias29Check24
