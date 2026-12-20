import Uniform2754HighSourceOrderedEventOrdPosteriorMax
import Uniform2754HighSourceOrderedEventOrdPosteriorHits

/-! Fix the target before pricing the Guard. This retains dependence on its rank and on all the observed states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def guardPrice (start : X) (screen : Bucket q → Prop) (z : X) : ℚ :=
  terminalMax k x D (guardRate k x screen) z 11 start (fun _ => True)

theorem terminal_guard (start : X) (screen : Bucket q → Prop) (j : ℕ) (m : Fin 9)
    (hs : ∀ v, physicalEvent k q j m x v → screen v)
    (z : X) (E : Bucket q → Prop) (h : Reach k x D 11 start 0 z E) :
    probability (fun v => E v ∧ physicalEvent k q j m x v) ≤
      probability E * guardPrice k x D start screen z := by
  exact (guarded_physical k x screen E j m hs).trans
    (mul_le_mul_of_nonneg_left (terminal_le k x D (guardRate k x screen) z h) (probNN E))

#print axioms terminal_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
