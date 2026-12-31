import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def centers (g : H → Status) := univ.filter fun j => (g j).live=true
def others (g : H → Status) := univ.filter fun j => ¬ (g j).live=true
def weight (W : H → Bool → ℚ) (g : H → Status) (s : Finset H) :=
 (∏ j ∈ centers g,W j false)*(∏ j ∈ s,W j true)*(∏ j ∈ others g \ s,W j false)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
