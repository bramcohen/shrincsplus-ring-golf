import Alias29PinAllLegs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
def partA8 (f : Run → ℚ) := (still4.map f).sum
def partB8 (f : Run → ℚ) := f (.initial 4)
def partX8 (f : Run → ℚ) := (new4.map f).sum
def partY8 (f : Run → ℚ) := (thru4.map f).sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
