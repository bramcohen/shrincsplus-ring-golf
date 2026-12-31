import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated4202 : List Nat := eval% CacheBatch2752.batch 2 0 2 [(1,2,3), (1,3,0), (1,3,1), (1,3,2), (1,4,0), (1,4,1), (1,5,0)]
theorem eval4202 : code 2 0 2 1 2 3 = ((generated4202.getD 0 0 : Nat) : Int) ∧
  code 2 0 2 1 3 0 = ((generated4202.getD 1 0 : Nat) : Int) ∧
  code 2 0 2 1 3 1 = ((generated4202.getD 2 0 : Nat) : Int) ∧
  code 2 0 2 1 3 2 = ((generated4202.getD 3 0 : Nat) : Int) ∧
  code 2 0 2 1 4 0 = ((generated4202.getD 4 0 : Nat) : Int) ∧
  code 2 0 2 1 4 1 = ((generated4202.getD 5 0 : Nat) : Int) ∧
  code 2 0 2 1 5 0 = ((generated4202.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval4202
end Alias29.FastRows
