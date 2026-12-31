import Alias29PinWideTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u b : ℕ} {key : X → Fin u} {U V Z : Finset X} {v : Status} {M N : ℚ}
def nameAfter (v : Status) : Option Ticket → Status
 | none => normalize v
 | some _ => .pending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
