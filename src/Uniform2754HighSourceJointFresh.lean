import Uniform2754HighSourceJointStart
import Uniform2754HighSourceJointCharge
import Mathlib.Tactic
import Alias29Balance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
structure Release where
 time : Fin 46
 pos : 0 < time.val
def Release.cut (r : Release) := r.time.val/4
variable (r : Release)
variable {n : ℕ} (R : Fin n → Release)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
