import Alias29Check13B
namespace Alias29.Integer.Alias29Check13
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v2 := mkV 16 13 1 v1 data 3
theorem V2 : v2 = uniform 16 13 2 := cv 16 13 1 v1 data 3 V1
def c2 := mkC 16 13 1 v1 c1 data 4
theorem C2 : c2 = phase 16 13 2 := cc 16 13 1 v1 c1 data 4 V1 C1

def v3 := mkV 16 13 2 v2 data 5
theorem V3 : v3 = uniform 16 13 3 := cv 16 13 2 v2 data 5 V2
def c3 := mkC 16 13 2 v2 c2 data 6
theorem C3 : c3 = phase 16 13 3 := cc 16 13 2 v2 c2 data 6 V2 C2
end Alias29.Integer.Alias29Check13
