import Alias29PinWideOffer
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
variable {q z u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
 {r : H → Run} {m : H → Bool} {T : ℕ → ℕ → ℚ}
def plainAfter (g : H → Status) (b : ℕ) (r : H → Run) (m : H → Bool) :=
 fun j => (g j).after b (.plain (r j)) (m j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
