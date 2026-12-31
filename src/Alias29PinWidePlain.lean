import Alias29PinWideList
import Alias29PinWideEnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u b : ℕ} {key : X → Fin u} {M : H → ℚ}
def fee (u b : ℕ) (v : Status) (r : Run) := Paired.cost v u b true (.plain r)
def available (u b : ℕ) (v : H → Status) :=
 Fintype.piFinset fun j => (Paired.menu (v j) u b).toFinset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
