import Alias29Host
import Alias29CheckFast
namespace Alias29.Integer.Alias29Check12
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

open Suggest in
def data : List Tree := eval% Suggest.eval 16 12 (12 < 7)
def a0 := stopAt 12
theorem A0 : a0 = phase 16 12 0 := rfl
def b0 := fun k => uniform 16 12 0 k
theorem B0 : b0 = uniform 16 12 0 := rfl
def z0 := fetch data 0
theorem w0 : Tree.test b0 z0 = true := by decide +kernel
def v0 := Tree.read b0 z0
theorem V0 : v0 = uniform 16 12 0 := cached _ _ _ w0 B0
#print axioms V0
end Alias29.Integer.Alias29Check12
