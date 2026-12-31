import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated1002 : List Nat := eval% CacheBatch2752.batch 1 3 0 [(5,0,1)]
theorem eval1002 : code 1 3 0 5 0 1 = ((generated1002.getD 0 0 : Nat) : Int) := by decide +kernel
#print axioms eval1002
end Alias29.FastRows
