import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated5001 : List Nat := eval% CacheBatch2752.batch 8 0 0 [(1,1,2), (1,1,3), (1,1,4), (1,2,0), (1,2,1), (1,2,2), (1,2,3)]
theorem eval5001 : code 8 0 0 1 1 2 = ((generated5001.getD 0 0 : Nat) : Int) ∧
  code 8 0 0 1 1 3 = ((generated5001.getD 1 0 : Nat) : Int) ∧
  code 8 0 0 1 1 4 = ((generated5001.getD 2 0 : Nat) : Int) ∧
  code 8 0 0 1 2 0 = ((generated5001.getD 3 0 : Nat) : Int) ∧
  code 8 0 0 1 2 1 = ((generated5001.getD 4 0 : Nat) : Int) ∧
  code 8 0 0 1 2 2 = ((generated5001.getD 5 0 : Nat) : Int) ∧
  code 8 0 0 1 2 3 = ((generated5001.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval5001
end Alias29.FastRows
