import Uniform2754HighSourceOrderedEventOrdPremiumET

/-! The true history is retained across blocks. A comparison of the
weighted continuation is needed only at reachable histories. The numerical
target is the backward continuation of the companion census through the
terminal Guard. A fit to the census alone does not establish this input. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def passes (i : ℕ) (v : Bucket q) :=
  BlockValid k x (4 * D.index i) (D.days (D.index i)) v

def advance (i : ℕ) (z : X) (E : Bucket q → Prop) (w : X) (v : Bucket q) :=
  E v ∧ passes k x D i v ∧ stateOf (D.read i z) (D.dest i z) v = w

inductive Reach (n : ℕ) (start : X) : ℕ → X → (Bucket q → Prop) → Prop
  | initial : Reach n start n start (fun _ => True)
  | step {i z E} (h : Reach n start (i+1) z E) (w : X) :
      Reach n start i w (advance k x D i z E w)

/-- Named input for the physical posterior. No assumption that the
companion count determines the law of the bucket. -/
def ConditionalContinuation (n : ℕ) (start : X) (g : X → ℚ) : Prop :=
  ∀ i z E, Reach k x D n start (i+1) z E →
    ∑ w, probability (advance k x D i z E w) * ET (kernelT k x D) g i w ≤
      probability E * ∑ w, kernelT k x D i z w * ET (kernelT k x D) g i w

theorem through_history (n : ℕ) (start : X) (g : X → ℚ) (P : Bucket q → Prop)
    (valid : ∀ i < n, ∀ v, P v → passes k x D i v)
    (hc : ConditionalContinuation k x D n start g)
    (terminal : ∀ z E, Reach k x D n start 0 z E →
      probability (fun v => E v ∧ P v) ≤ probability E * g z) :
    probability P ≤ ET (kernelT k x D) g n start := by
  have bound : ∀ i ≤ n, ∀ z E, Reach k x D n start i z E →
      probability (fun v => E v ∧ P v) ≤ probability E * ET (kernelT k x D) g i z := by
    intro i
    induction i with
    | zero => exact fun _ z E h => terminal z E h
    | succ i ih =>
      intro hi z E h
      let read := fun v : Bucket q => stateOf (D.read i z) (D.dest i z) v
      have he : probability (fun v => E v ∧ P v) =
          ∑ w, probability (fun v => E v ∧ P v ∧ read v = w) := by
        simpa only [and_true,if_true,and_assoc] using
          (prob_partition (fun v => E v ∧ P v) read (fun _ => True)).symm
      rw [he,ET]
      apply le_trans _ (hc i z E h)
      apply sum_le_sum
      intro w _
      apply le_trans _ (ih (by omega) w _ (Reach.step h w))
      exact probMono fun v hv => ⟨⟨hv.1,valid i hi v hv.2.1,hv.2.2⟩,hv.2.1⟩
  have h := bound n le_rfl start _ Reach.initial
  rw [prob_true (default : Bucket q),one_mul] at h
  simpa only [true_and] using h

#print axioms through_history
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
