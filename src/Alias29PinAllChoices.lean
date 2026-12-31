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
import Mathlib.Algebra.MonoidAlgebra.Defs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
abbrev Pick8 := Bool × Run × Bool
def detail8 (k : Bundle8 H) (j : H) : Pick8 :=
 (decide (j ∈ k.1),k.2.1 j,decide (j ∈ k.2.2))
def fold8 (f : H → Pick8) : Bundle8 H :=
 (univ.filter fun j => (f j).1,fun j => (f j).2.1,univ.filter fun j => (f j).2.2)
@[simp] theorem detailFold (f : H → Pick8) : detail8 (fold8 f)=f := by
  funext j
  simp [detail8,fold8]
@[simp] theorem foldDetail (k : Bundle8 H) : fold8 (detail8 k)=k := by
  simp [fold8,detail8]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
