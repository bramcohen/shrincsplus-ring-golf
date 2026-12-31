import Uniform2754OrdinaryHistoryBranch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
inductive Probe where
 | early (i : ℕ) (b : Bool)
 | later (i : ℕ) (ys : List Bool)
 | last (i : Fin 4)
 | cover (z : ℤ)
def solo (k : Fin 3) (a : Ticket) := Event.tapes k (fun _ : Unit => a)
def directBit (k : Fin 3) (r a : Ticket) (i : ℕ) :=
 Direct (solo k a) (Event.path k r) (fun _ => Event.digits a) (Event.digits r) i
def probe (k : Fin 3) (j : ℕ) (r a : Ticket) : Probe → Prop
 | .early i b => i ≤ j ∧ (directBit k r a i ∨
   Pair ((Event.path k a).site (i+1)) (step (Sibling (Event.path k r) i) b))
 | .later i ys => j ≤ i ∧ i < 44 ∧ ys.length=45-i ∧
   (directBit k r a i ∨ branchHit (solo k a) () ys (i+1) (Sibling (Event.path k r) i))
 | .last i => Masks.supplies (Event.terminal k a) (Event.terminal k r) i
 | .cover z => (firstFrame k r j).blocked (solo k a) (j+1) (min 11 (45-j)) z
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
