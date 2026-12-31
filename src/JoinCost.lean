import HistoryBill
import Flex
namespace Short2755.Primary.Grid.Join
open Shared PathRepair RepairPool Windows Credit Coverage
set_option maxHeartbeats 5000000
structure Entry where
 slot : ℕ
 q : ℕ
 ok : eligible slot q
 items : List (Item slot q)
 weight : ℚ
 pos : 0 ≤ weight
 residual : ℚ
 valid : 0 ≤ residual
 observed : ℚ
 nonneg : 0 ≤ observed
 dominates : observed ≤ gross (full (items.map Item.pair)) + residual
namespace Entry
end Entry
end Short2755.Primary.Grid.Join
