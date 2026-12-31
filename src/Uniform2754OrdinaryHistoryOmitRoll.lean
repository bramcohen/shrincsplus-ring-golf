import Uniform2754OrdinaryHistoryOmitExit
import Uniform2754OrdinaryHistoryOmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {z : ℚ}
def keptRoll (u k : ℕ) (d : Fin 4) (C : RowCost H) : ℕ → Paired.Local H
 | 0 => fun i _ g => avg fun f => exitKept u k d C f i g
 | a+1 => fun i s g =>
   let c := 7-(a+1)
   avg fun f => keepFee u c k (stencil c f) defer (fun _ => keptRoll u k d C a) i s g
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
