import Alias29Check17D
namespace Alias29.Integer.Alias29Check17
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z6 := fetch data 11
def v6 := Tree.read (fun k => broad 16 17 5 k (memo v5)) z6
theorem V6 : v6 = uniform 16 17 6 := certifyBroadFast 16 17 5 v5 z6 V5 (by decide +kernel)
def t6 := fetch data 12
def c6 := Tree.read (uncached 16 17 5 v5 c5) t6
theorem C6 : c6 = phase 16 17 6 := certifyFast 16 17 5 v5 c5 t6 V5 C5 (by decide +kernel)

def z7 := fetch data 13
def v7 := Tree.read (fun k => broad 16 17 4 k (memo v6)) z7
theorem V7 : v7 = uniform 16 17 7 := certifyBroadFast 16 17 6 v6 z7 V6 (by decide +kernel)
def t7 := fetch data 14
def c7 := Tree.read (uncached 16 17 6 v6 c6) t7
theorem C7 : c7 = phase 16 17 7 := certifyFast 16 17 6 v6 c6 t7 V6 C6 (by decide +kernel)
#print axioms C7
end Alias29.Integer.Alias29Check17
