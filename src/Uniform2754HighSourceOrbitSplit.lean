import Uniform2754HighSourceOrbitNormalize
import Uniform2754HighSourceThreeRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (u : Joint.Query)
 (p : ℕ → ℚ) (C : Programs (firstFrame k y i) k (i+1) u)
 (A B : Demands u C n)
def prefixBill (x : Bucket 3) :=
 ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
   booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
   0 ≤ avg (A a d s e g j) ∧
     (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 * avg (A a d s e g j)) ≤
      p (a+u.extra)*dated u a d*(C a d s e).w j
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
