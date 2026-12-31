import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4002 : List Nat := eval% CacheBatch2752.batch 2 0 0 [(1,3,0), (1,3,1), (1,3,2), (1,4,0), (1,4,1), (1,5,0), (2,0,1)]
theorem eval4002 : code 2 0 0 1 3 0 = ((generated4002.getD 0 0 : Nat) : Int) ∧
  code 2 0 0 1 3 1 = ((generated4002.getD 1 0 : Nat) : Int) ∧
  code 2 0 0 1 3 2 = ((generated4002.getD 2 0 : Nat) : Int) ∧
  code 2 0 0 1 4 0 = ((generated4002.getD 3 0 : Nat) : Int) ∧
  code 2 0 0 1 4 1 = ((generated4002.getD 4 0 : Nat) : Int) ∧
  code 2 0 0 1 5 0 = ((generated4002.getD 5 0 : Nat) : Int) ∧
  code 2 0 0 2 0 1 = ((generated4002.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval4002
end Alias29.FastRows
