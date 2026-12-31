import Uniform2754HighSourceOrbitPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
def signature (x : Ticket) (t : Fin (i+1)) :=
 (decide (send k y t.val x),decide (childHit k y t.val false x),decide (childHit k y t.val true x))
abbrev Key (i : ℕ) := Fin (i+1) → Bool × Bool × Bool
variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
 (C : Programs (firstFrame k y i) k (i+1) u)
 (F : Ticket → Demands u C (n-3))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
