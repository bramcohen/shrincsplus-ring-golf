import Uniform2754OrdinaryHistoryProbeLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
def needed (j : ℕ) : Probe → Prop
 | .early i _ => i<j
 | .later i ys => j ≤ i ∧ i<44 ∧ ys.length=45-i
 | .last _ => True
 | .cover _ => False
def selected (j : ℕ) (b : Bool) (q : Probe) :=
 needed j q ∨ (b=true ∧ q=.early j false)
variable (j : ℕ) (m : Claims)
variable (k : Fin 3) (j : ℕ) (r : Ticket)
variable (U : Bool → Finset Probe)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
