import Alias29PinEndMark
import Alias29ContactsPhysical
import Alias29ContactsRanks
import Alias29PinEndRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : Finset X}
 {M : ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : Status} {r : Run} {o : Option Pin}
def density (g : Status) := (endUnits g:ℚ)/2048
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
