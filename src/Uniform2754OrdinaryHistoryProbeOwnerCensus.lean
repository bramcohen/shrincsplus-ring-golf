import Uniform2754OrdinaryHistoryProbeOwnerGroups
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Assignment
variable {N : Type} [DecidableEq N] {S T : Finset N}
def category (n : ℕ) (u : ℚ) (l : ℕ) (f : Eval) :=
 ∑ i ∈ range (n+1), (n.choose i:ℚ) * (u^i * f i (i*l))
structure Block where
 n : ℕ
 u : ℚ
 recent : ℕ
def aggregate : List Block → Eval → ℚ
 | [],f => f 0 0
 | c::cs,f => category c.n c.u c.recent (fun i j =>
     aggregate cs (fun k l => f (i+k) (j+l)))
inductive Partition (w : N → ℚ) (z : N → ℕ) : Finset N → List Block → Prop
 | empty : Partition w z ∅ []
 | step {X Y : Finset N} {u : ℚ} {l : ℕ} {cs : List Block}
    (h : Disjoint X Y) (a : ∀ i ∈ X,w i=u) (b : ∀ i ∈ X,z i=l)
    (tail : Partition w z Y cs) : Partition w z (X ∪ Y) (⟨X.card,u,l⟩::cs)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
