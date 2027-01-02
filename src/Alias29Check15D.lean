import Alias29Check15C
namespace Alias29.Integer.Alias29Check15
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v4 := mkV 16 15 3 v3 data 7
theorem V4 : v4 = uniform 16 15 4 := cv 16 15 3 v3 data 7 V3
def c4 := mkC 16 15 3 v3 c3 data 8
theorem C4 : c4 = phase 16 15 4 := cc 16 15 3 v3 c3 data 8 V3 C3

def v5 := mkV 16 15 4 v4 data 9
theorem V5 : v5 = uniform 16 15 5 := cv 16 15 4 v4 data 9 V4
def c5 := mkC 16 15 4 v4 c4 data 10
theorem C5 : c5 = phase 16 15 5 := cc 16 15 4 v4 c4 data 10 V4 C4
end Alias29.Integer.Alias29Check15
