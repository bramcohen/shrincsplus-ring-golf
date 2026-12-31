import Uniform2754OrdinaryHistoryMarks
import Uniform2754OrdinaryHistoryArrivalProduct
import Uniform2754OrdinaryHistoryArrivalPlain
import Alias29PinAllGroup
import Alias29PinTerminal
import Alias29PinCounts
import Alias29PinEndMark
import Alias29ContactsPhysical
import Alias29ContactsRanks
import Alias29ContactsGuard
import Alias29ContactsEnvelope
import Alias29PinEndSimple
import Alias29PinEndRate
import Alias29PinAllBill
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Alias29ContactsDrawAll
import Uniform2754OrdinaryHistoryArrivalState
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
 {m : Mask} {C : RowCost H}
def limitedRow (C : RowCost H) : RowCost H :=
 fun m g r b => min (C m g r b) 1
omit [DecidableEq H] [Fintype H] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
