import Alias29PinFlexExpand
import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def amount (W : H → Bool → ℚ) (g : H → Status) (T : ℕ → ℕ → ℚ) :=
 ∑ s ∈ (others g).powerset,weight W g s * T (centers g).card s.card
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
