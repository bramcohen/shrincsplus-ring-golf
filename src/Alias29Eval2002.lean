import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated2002 : List Nat := eval% CacheBatch2752.batch 1 2 0 [(5,0,1)]
theorem eval2002 : code 1 2 0 5 0 1 = ((generated2002.getD 0 0 : Nat) : Int) := by decide +kernel
#print axioms eval2002
end Alias29.FastRows
