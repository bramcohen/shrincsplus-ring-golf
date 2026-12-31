import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4007 : List Nat := eval% CacheBatch2752.batch 2 0 0 [(5,1,0)]
theorem eval4007 : code 2 0 0 5 1 0 = ((generated4007.getD 0 0 : Nat) : Int) := by decide +kernel
#print axioms eval4007
end Alias29.FastRows
