import Alias29Check22A
namespace Alias29.Integer.Alias29Check22
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v1 := mkV 16 22 0 v0 data 1
theorem V1 : v1 = uniform 16 22 1 := cv 16 22 0 v0 data 1 V0
def c1 := mkC 16 22 0 v0 a0 data 2
theorem C1 : c1 = phase 16 22 1 := cc 16 22 0 v0 a0 data 2 V0 A0
end Alias29.Integer.Alias29Check22
