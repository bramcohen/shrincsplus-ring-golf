import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4006 : List Nat := eval% CacheBatch2752.batch 2 0 0 [(3,3,0), (4,0,1), (4,0,2), (4,1,0), (4,1,1), (4,2,0), (5,0,1)]
theorem eval4006 : code 2 0 0 3 3 0 = ((generated4006.getD 0 0 : Nat) : Int) ∧
  code 2 0 0 4 0 1 = ((generated4006.getD 1 0 : Nat) : Int) ∧
  code 2 0 0 4 0 2 = ((generated4006.getD 2 0 : Nat) : Int) ∧
  code 2 0 0 4 1 0 = ((generated4006.getD 3 0 : Nat) : Int) ∧
  code 2 0 0 4 1 1 = ((generated4006.getD 4 0 : Nat) : Int) ∧
  code 2 0 0 4 2 0 = ((generated4006.getD 5 0 : Nat) : Int) ∧
  code 2 0 0 5 0 1 = ((generated4006.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval4006
end Alias29.FastRows
