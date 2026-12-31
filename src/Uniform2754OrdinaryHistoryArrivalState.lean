import Uniform2754OrdinaryHistoryArrivalSweep
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
 {f : Fin 4 → Bool} {l : H → Role}
def regular (b : ℕ) : Status → Prop
 | .pending | .centered => True
 | .released a i r m => a < b ∧ i < 4 ∧ Available r i m
def domain (b : ℕ) (g : H → Status) := ∀ j,regular b (g j)
omit [Fintype H] [DecidableEq H] in
omit [DecidableEq H] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
