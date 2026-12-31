import Alias29ContactsPhysical
import Alias29ContactsQuote
import Alias29ContactsEnvelope
import Alias29PinEndSimple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
structure Whole (H : Type) where
 run : H → Run
 marks : H → Option Pin
 team : Finset H
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
namespace Whole
variable (t : Whole H)
end Whole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
