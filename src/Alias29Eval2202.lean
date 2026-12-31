import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated2202 : List Nat := eval% CacheBatch2752.batch 1 2 2 [(3,0,3), (4,0,0), (4,0,1), (4,0,2), (5,0,0), (5,0,1), (6,0,0)]
theorem eval2202 : code 1 2 2 3 0 3 = ((generated2202.getD 0 0 : Nat) : Int) ∧
  code 1 2 2 4 0 0 = ((generated2202.getD 1 0 : Nat) : Int) ∧
  code 1 2 2 4 0 1 = ((generated2202.getD 2 0 : Nat) : Int) ∧
  code 1 2 2 4 0 2 = ((generated2202.getD 3 0 : Nat) : Int) ∧
  code 1 2 2 5 0 0 = ((generated2202.getD 4 0 : Nat) : Int) ∧
  code 1 2 2 5 0 1 = ((generated2202.getD 5 0 : Nat) : Int) ∧
  code 1 2 2 6 0 0 = ((generated2202.getD 6 0 : Nat) : Int) := by decide +kernel
#print axioms eval2202
end Alias29.FastRows
