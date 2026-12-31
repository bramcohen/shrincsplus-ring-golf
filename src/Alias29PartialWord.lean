import Alias29ContactsPairTicket
import Alias29CoverRoots
import Alias29CoverTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H]
def due (incoming : Bool) (d : Fin 4) (mask : Mask) :=
 needMask incoming (mask.filter fun i => i.val < d.val)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
