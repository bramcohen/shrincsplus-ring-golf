import Uniform2754HighSourceOrbitProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)
def signature (x : Ticket) (t : Fin (i+1)) :=
 if t.val=i then (decide (send k y i x),false,false)
 else PriorMask.signature k i y x t
def relax (b : Bucket n) := passed (allTests k y i) b ∧ ¬directHere k y b i
def profile (b : Bucket n) := signature k i y ∘ b
def group (x : Fin n → Key i) := univ.filter fun b : Bucket n => profile k i y b=x
variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
 (C : Programs (firstFrame k y i) k (i+1) u)
 (F : Ticket → Demands u C (n-3))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
