import Shares
import Pooled
import Flex
import PoolCharge
namespace Short2755.Primary.Grid
open PathRepair Shared RepairPool Diagonal
set_option maxHeartbeats 5000000
structure Item (slot q : ℕ) where
 pair : Growth
 terminal : ℚ
 nonneg : 0 ≤ terminal
 slices : List Slice
 split : pair.extra.value = terminal + (slices.map Slice.mass).sum
 weights : slices.map Slice.weight = (shares slot q).2
variable {slot q : ℕ}
def eligible (s n : ℕ) :=
 (s = 25 ∧ 10 ≤ n ∧ n ≤ 27) ∨ (s = 30 ∧ 15 ≤ n ∧ n ≤ 27)
end Short2755.Primary.Grid
