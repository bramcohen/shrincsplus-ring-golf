import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated1200 : List Nat := eval% CacheBatch2752.batch 1 3 2 [(1,0,0), (1,0,1), (1,0,2), (1,0,3), (1,0,4), (1,0,5), (2,0,0)]
theorem eval1200 : code 1 3 2 1 0 0 = ((generated1200.getD 0 0 : Nat) : Int) ∧
  code 1 3 2 1 0 1 = ((generated1200.getD 1 0 : Nat) : Int) ∧
  code 1 3 2 1 0 2 = ((generated1200.getD 2 0 : Nat) : Int) ∧
  code 1 3 2 1 0 3 = ((generated1200.getD 3 0 : Nat) : Int) ∧
  code 1 3 2 1 0 4 = ((generated1200.getD 4 0 : Nat) : Int) ∧
  code 1 3 2 1 0 5 = ((generated1200.getD 5 0 : Nat) : Int) ∧
  code 1 3 2 2 0 0 = ((generated1200.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval1200
end Alias29.FastRows
