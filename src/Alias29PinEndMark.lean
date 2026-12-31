import Alias29PinChain
import Alias29PinLongSegment
import Alias29ContactsTail
import Alias29ContactsEvents
import Alias29ContactsRun
import Alias29ContactsPhysical
import Alias29ContactsRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {w : Path}
 {u : ℕ} {key : X → Fin u} {g : Status}
def extendedSite (p : Path) (c : Column) (t : ℕ) :=
 if t≤44 then p.site t else step (p.site 44) c.1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
