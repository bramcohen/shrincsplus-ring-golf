import Alias29Check11E
namespace Alias29.Integer.Alias29Check11
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def z8 := fetch data 15
def v8 := Tree.read (fun k => broad 16 11 3 k (memo v7)) z8
theorem V8 : v8 = uniform 16 11 8 := certifyBroadFast 16 11 7 v7 z8 V7 (by decide +kernel)
def t8 := fetch data 16
def c8 := Tree.read (uncached 16 11 7 v7 c7) t8
theorem C8 : c8 = phase 16 11 8 := certifyFast 16 11 7 v7 c7 t8 V7 C7 (by decide +kernel)

def z9 := fetch data 17
def v9 := Tree.read (fun k => broad 16 11 2 k (memo v8)) z9
theorem V9 : v9 = uniform 16 11 9 := certifyBroadFast 16 11 8 v8 z9 V8 (by decide +kernel)
def t9 := fetch data 18
def c9 := Tree.read (uncached 16 11 8 v8 c8) t9
theorem C9 : c9 = phase 16 11 9 := certifyFast 16 11 8 v8 c8 t9 V8 C8 (by decide +kernel)
#print axioms C9
end Alias29.Integer.Alias29Check11
