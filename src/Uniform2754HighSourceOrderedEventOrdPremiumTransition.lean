import Uniform2754HighSourceOrderedEventOrdPremiumPool

/-! A transition is the conditional mass of the valid block and the next
state. The sum against a continuation equals the weighted ticket average
divided by the history mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (b : ℕ) (R : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (out : Ticket → RE) (next : ℕ → X)

def stateOf (v : Bucket q) := next (countC fun i => (out (v i)).e)

def transition (z : X) : ℚ :=
  probability (fun v => (history H v ∧ BlockValid k x (4*b) R v) ∧
    stateOf out next v = z) / probability (history H)

omit [Fintype X] [DecidableEq X] in
theorem transition_nn (z : X) : 0 ≤ transition k x b R H out next z :=
  div_nonneg (probNN _) (probNN _)

theorem transition_sum (V : X → ℚ) :
    ∑ z, transition k x b R H out next z * V z =
      avg (fun v => Masks.ind (history H v ∧ BlockValid k x (4*b) R v) *
        endValue out (fun e => V (next (countC e))) v) / probability (history H) := by
  unfold transition
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact congrArg (fun w => w / probability (history H))
    (weighted_partition (fun v => history H v ∧ BlockValid k x (4*b) R v)
      (stateOf out next) V).symm

#print axioms transition_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
