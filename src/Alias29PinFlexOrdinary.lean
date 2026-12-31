import Alias29PinFlexDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u : ℕ} {key : X → Fin u} {U : Finset X} {v : Status} {M : ℚ}
def normalize (v : Status) := if v.live then Status.centered else Status.pending
def assigned (v : Status) (M : ℚ) := if v.live then M else M*density v
def basicWeight (v : Status) (M : ℚ) (b : Bool) := if b then assigned v M else M
variable (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v)
include old
include hu hw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
