import Alias29Check12D
namespace Alias29.Integer.Alias29Check12
open CheckFast
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
set_option Elab.async false

def v6 := mkV 16 12 5 v5 data 11
theorem V6 : v6 = uniform 16 12 6 := cv 16 12 5 v5 data 11 V5
def c6 := mkC 16 12 5 v5 c5 data 12
theorem C6 : c6 = phase 16 12 6 := cc 16 12 5 v5 c5 data 12 V5 C5

def v7 := mkV 16 12 6 v6 data 13
theorem V7 : v7 = uniform 16 12 7 := cv 16 12 6 v6 data 13 V6
def c7 := mkC 16 12 6 v6 c6 data 14
theorem C7 : c7 = phase 16 12 7 := cc 16 12 6 v6 c6 data 14 V6 C6
end Alias29.Integer.Alias29Check12
