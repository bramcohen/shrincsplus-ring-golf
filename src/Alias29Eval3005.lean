import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated3005 : List Nat := eval% CacheBatch2752.batch 1 1 0 [(3,0,2), (3,0,3), (3,1,0), (3,1,1), (3,1,2), (3,2,0), (3,2,1)]
theorem eval3005 : code 1 1 0 3 0 2 = ((generated3005.getD 0 0 : Nat) : Int) ∧
  code 1 1 0 3 0 3 = ((generated3005.getD 1 0 : Nat) : Int) ∧
  code 1 1 0 3 1 0 = ((generated3005.getD 2 0 : Nat) : Int) ∧
  code 1 1 0 3 1 1 = ((generated3005.getD 3 0 : Nat) : Int) ∧
  code 1 1 0 3 1 2 = ((generated3005.getD 4 0 : Nat) : Int) ∧
  code 1 1 0 3 2 0 = ((generated3005.getD 5 0 : Nat) : Int) ∧
  code 1 1 0 3 2 1 = ((generated3005.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval3005
end Alias29.FastRows
