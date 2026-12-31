import Uniform2754OrdinaryHistoryReplay
import Uniform2754OrdinaryHistoryEvery
import Uniform2754OrdinaryHistorySlot
import Alias29PartialPhysical
import Alias29PartialStep
import Alias29ContactsPairCutRoot
import Alias29ContactsPairCut
import Uniform2754OrdinaryGapLimits
import Alias29ContactsPairSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16500
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
 {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}
omit [Fintype H] in
def suffix (m : Paired.Mask) (d : Fin 4) := m.filter fun i => d.val < i.val
omit [Fintype H] in
def block (V : Finset H) (r : H → Choice) : H → Choice :=
 fun i => if i ∈ V then .plain (.visit 0) else r i
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
