import Uniform2754OrdinaryHistoryOmitMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
 {z : ℚ}
def exitKept (u k : ℕ) (d : Fin 4) (C : RowCost H) (x : Bits 4) : Cut.Bill H :=
 fun i g => max 0 (∑ m ∈ Partial.missing d,maskKept g u k (stencil 7 x) (Partial.due i d m) m C)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
