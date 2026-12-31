import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4000 : List Nat := eval% CacheBatch2752.batch 2 0 0 [(1,0,1), (1,0,2), (1,0,3), (1,0,4), (1,0,5), (1,1,0), (1,1,1)]
theorem eval4000 : code 2 0 0 1 0 1 = ((generated4000.getD 0 0 : Nat) : Int) ∧
  code 2 0 0 1 0 2 = ((generated4000.getD 1 0 : Nat) : Int) ∧
  code 2 0 0 1 0 3 = ((generated4000.getD 2 0 : Nat) : Int) ∧
  code 2 0 0 1 0 4 = ((generated4000.getD 3 0 : Nat) : Int) ∧
  code 2 0 0 1 0 5 = ((generated4000.getD 4 0 : Nat) : Int) ∧
  code 2 0 0 1 1 0 = ((generated4000.getD 5 0 : Nat) : Int) ∧
  code 2 0 0 1 1 1 = ((generated4000.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval4000
end Alias29.FastRows
