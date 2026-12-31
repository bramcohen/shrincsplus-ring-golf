import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated1201 : List Nat := eval% CacheBatch2752.batch 1 3 2 [(2,0,1), (2,0,2), (2,0,3), (2,0,4), (3,0,0), (3,0,1), (3,0,2)]
theorem eval1201 : code 1 3 2 2 0 1 = ((generated1201.getD 0 0 : Nat) : Int) ∧
  code 1 3 2 2 0 2 = ((generated1201.getD 1 0 : Nat) : Int) ∧
  code 1 3 2 2 0 3 = ((generated1201.getD 2 0 : Nat) : Int) ∧
  code 1 3 2 2 0 4 = ((generated1201.getD 3 0 : Nat) : Int) ∧
  code 1 3 2 3 0 0 = ((generated1201.getD 4 0 : Nat) : Int) ∧
  code 1 3 2 3 0 1 = ((generated1201.getD 5 0 : Nat) : Int) ∧
  code 1 3 2 3 0 2 = ((generated1201.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval1201
end Alias29.FastRows
