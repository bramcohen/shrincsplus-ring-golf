import Alias29PinAllDifference
import Alias29PinAllPolynomial
import Mathlib.Algebra.Polynomial.Coeff
import Alias29PinAllGroup
import Alias29PinTerminal
import Alias29PinCounts
import Alias29PinEndMark
import Alias29ContactsPhysical
import Alias29ContactsRanks
import Alias29ContactsGuard
import Alias29ContactsEnvelope
import Alias29PinEndSimple
import Alias29PinEndRate
import Alias29PinAllBill
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
theorem sumAvg8 {A J : Type} [Fintype A] (s : Finset J) (f : A → J → ℚ) :
  avg (fun a => ∑ j ∈ s,f a j) = ∑ j ∈ s, avg (fun a => f a j) := by
 unfold avg
 rw [sum_comm,sum_div]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
