import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated5201 : List Nat := eval% CacheBatch2752.batch 8 0 2 [(1,1,1), (1,1,2), (1,1,3), (1,1,4), (1,2,0), (1,2,1), (1,2,2)]
theorem eval5201 : code 8 0 2 1 1 1 = ((generated5201.getD 0 0 : Nat) : Int) ∧
  code 8 0 2 1 1 2 = ((generated5201.getD 1 0 : Nat) : Int) ∧
  code 8 0 2 1 1 3 = ((generated5201.getD 2 0 : Nat) : Int) ∧
  code 8 0 2 1 1 4 = ((generated5201.getD 3 0 : Nat) : Int) ∧
  code 8 0 2 1 2 0 = ((generated5201.getD 4 0 : Nat) : Int) ∧
  code 8 0 2 1 2 1 = ((generated5201.getD 5 0 : Nat) : Int) ∧
  code 8 0 2 1 2 2 = ((generated5201.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval5201
end Alias29.FastRows
