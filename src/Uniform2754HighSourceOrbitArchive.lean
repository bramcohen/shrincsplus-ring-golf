import Uniform2754HighSourceRollingProject
import Uniform2754HighSourceRollingBook
import Uniform2754HighSourceRollingSparseBook
import Uniform2754HighSourceRollingRim
import Uniform2754HighSourceOrbitFirst
import Alias29PinReuse
import Alias29PinNested
import Uniform2754HighSourceOrbitProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Rolling
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
 {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)
structure Replay {y : Ticket} (P : Part k i y n) where
 ledger : Rolling.Ledger
 choice : ledger=sparseTuned ∨ ledger=tuned
 ok : P.u.grant.ok
 moves : List Rolling.Step
 degree : ℕ
 small : degree≤78
 col : ℕ
 grid : P.grid=Joint.packed (Rolling.project (Rolling.run moves (prices ledger)) degree col)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
