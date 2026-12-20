import Uniform2754HighSourceOrderedEventOrdPosteriorTree

/-! A zero sum certifies every reachable node. Conversely any failure produces a strictly positive sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

variable (loss : ℕ → X → (Bucket q → Prop) → ℚ)

theorem audit_iff (n : ℕ) (start : X) :
    auditTree k x D loss n start (fun _ => True) = 0 ↔
    ∀ i z E, Reach k x D n start i z E → loss i z E ≤ 0 := by
  constructor
  · intro ha i z E h
    have ht := audit_at k x D loss h
    rw [ha] at ht
    apply le_trans _ ht
    cases i with
    | zero => rw [auditTree]; exact le_max_right _ _
    | succ i =>
      rw [auditTree]
      exact le_add_of_le_of_nonneg (le_max_right _ _)
        (sum_nonneg fun _ _ => audit_nn _ _ _ _ _ _ _)
  · intro h
    have aux : ∀ i z E, Reach k x D n start i z E → auditTree k x D loss i z E = 0 := by
      intro i
      induction i with
      | zero =>
        intro z E hr
        rw [auditTree,max_eq_left (h _ _ _ hr)]
      | succ i ih =>
        intro z E hr
        rw [auditTree,max_eq_left (h _ _ _ hr),zero_add]
        exact sum_eq_zero fun w _ => ih _ _ (Reach.step hr w)
    exact aux _ _ _ Reach.initial

#print axioms audit_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
