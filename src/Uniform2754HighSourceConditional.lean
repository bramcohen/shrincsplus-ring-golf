import Uniform2754HighSourceTop
import Alias29ContactsDrawAll
import Alias29ContactsPairTier
import Alias29ContactsEvents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Alias29ContactsTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {n : ℕ}
def probability {A : Type} [Fintype A] (P : A → Prop) := avg (fun x => Masks.ind (P x))
def history (H : Fin n → Ticket → Prop) (a : Bucket n) := ∀ i, H i (a i)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
