import Alias29PinFlexSelect
import Alias29PinFlexClub
import Alias29PinFlexOrdinary
import Alias29PinFlexTotal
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
import Alias29PinTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u b i j J n : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
def startCost (u b i j : ℕ) (v : Status) :=
 match v with
 | .released a d r _ => if i+1+j < 4*a+d+1+minimumAge r then 0 else startPin u b (i+1+j) v
 | _ => startPin u b (i+1+j) v
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
