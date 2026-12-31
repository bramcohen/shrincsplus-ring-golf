import CacheBatch2752
import Alias29FastRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
def generated0200 : List Nat := eval% CacheBatch2752.batch 0 4 2 [(1,0,0), (2,0,0), (3,0,0), (4,0,0), (5,0,0), (6,0,0)]
theorem eval0200 : code 0 4 2 1 0 0 = ((generated0200.getD 0 0 : Nat) : Int) ∧
  code 0 4 2 2 0 0 = ((generated0200.getD 1 0 : Nat) : Int) ∧
  code 0 4 2 3 0 0 = ((generated0200.getD 2 0 : Nat) : Int) ∧
  code 0 4 2 4 0 0 = ((generated0200.getD 3 0 : Nat) : Int) ∧
  code 0 4 2 5 0 0 = ((generated0200.getD 4 0 : Nat) : Int) ∧
  code 0 4 2 6 0 0 = ((generated0200.getD 5 0 : Nat) : Int) := by decide +kernel
#print axioms eval0200
end Alias29.FastRows
