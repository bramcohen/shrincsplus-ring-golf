import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4205 : List Nat := eval% CacheBatch2752.batch 2 0 2 [(2,4,0), (3,0,0), (3,0,1), (3,0,2), (3,0,3), (3,1,0), (3,1,1)]
theorem eval4205 : code 2 0 2 2 4 0 = ((generated4205.getD 0 0 : Nat) : Int) ∧
  code 2 0 2 3 0 0 = ((generated4205.getD 1 0 : Nat) : Int) ∧
  code 2 0 2 3 0 1 = ((generated4205.getD 2 0 : Nat) : Int) ∧
  code 2 0 2 3 0 2 = ((generated4205.getD 3 0 : Nat) : Int) ∧
  code 2 0 2 3 0 3 = ((generated4205.getD 4 0 : Nat) : Int) ∧
  code 2 0 2 3 1 0 = ((generated4205.getD 5 0 : Nat) : Int) ∧
  code 2 0 2 3 1 1 = ((generated4205.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval4205
end Alias29.FastRows
