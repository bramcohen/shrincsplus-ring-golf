import Alias29ContactsPairRoles
import Alias29ContactsPairDuty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b : ℕ} {key : X → Fin u}
 {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z : ℚ} {m : Mask}
omit [DecidableEq H] in
def count (g : H → Status) (r : H → Choice) :=
 (univ.filter fun j => (g j).live=false ∧ (r j).shape≠.dark).card
omit [DecidableEq H] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
