import Alias29ContactsReturn
import Uniform2754HighSourceOrbitSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
variable (k : Fin 3) (i : ℕ) (y : Ticket) (key : Key i) (v : Slot) (hot : Bool)
def target :=
 18≤v.t ∨ ∃ w : Path,(∀ j,j≤8 → w.site j=(Event.path k y).site j) ∧ ∃ c, Pair v.u (step (w.site v.t) c)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
