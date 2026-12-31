import TrioFibres
namespace Short2755.Primary.Trio.Joint
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
def aligned (y z : ℕ) := z%256 = y%256 ∧ z ≠ y
instance (y z : ℕ) : Decidable (aligned y z) := by unfold aligned; infer_instance
def area (x L y : ℕ) :=
 (range L).filter fun u => aligned y ((x+u)%2049)
end Short2755.Primary.Trio.Joint
