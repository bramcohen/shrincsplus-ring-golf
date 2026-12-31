import Alias29ContactsTarget
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3) (a : H → Ticket)
def ordinaryMass := avg (fun r : Ticket => Masks.ind (ordinaryEvent k a r))
end
end Short2755.Primary.RootGame.Alias29.Reentry
