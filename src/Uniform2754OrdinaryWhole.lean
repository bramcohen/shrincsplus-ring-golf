import Uniform2754OrdinaryReplayAll
import Uniform2754OrdinarySplit
import Alias29CostLiteral
import MomentGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Batch Finset Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
abbrev Costs := ∀ (_ : Fin 3) (n : ℕ),Fin 4 → RowCost (Fin n)
def covers (j : Fin 44) := 28 ≤ j.val ∧ j.val ≤ 31
def otherLayers : Rates := fun k i => if i.val+1 ≤ 2 then 0 else
 ∑ j : Fin 44, if covers j then 0 else occurrenceCost (deepAt j.val) k (i.val+1)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
