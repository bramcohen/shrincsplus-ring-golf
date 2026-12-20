import Uniform2754HighSourceOrderedEventOrdPremiumCell

/-! Accumulate positive errors over the finite tree of observed counts. A path with no buckets is allowed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

variable (loss : ℕ → X → (Bucket q → Prop) → ℚ)

def auditTree : ℕ → X → (Bucket q → Prop) → ℚ
  | 0, z, E => max 0 (loss 0 z E)
  | i+1, z, E => max 0 (loss (i+1) z E) +
      ∑ w, auditTree i w (advance k x D i z E w)

theorem audit_nn (i : ℕ) (z : X) (E : Bucket q → Prop) :
    0 ≤ auditTree k x D loss i z E := by
  induction i generalizing z E with
  | zero => rw [auditTree]; exact le_max_left _ _
  | succ i ih =>
    rw [auditTree]
    exact add_nonneg (le_max_left _ _) (sum_nonneg fun _ _ => ih _ _)

theorem audit_at {n i : ℕ} {start z : X} {E : Bucket q → Prop}
    (h : Reach k x D n start i z E) :
    auditTree k x D loss i z E ≤ auditTree k x D loss n start (fun _ => True) := by
  induction h with
  | initial => exact le_rfl
  | @step i z E h w ih =>
    apply le_trans _ ih
    conv_rhs => rw [auditTree]
    exact le_add_of_nonneg_of_le (le_max_left _ _)
      (single_le_sum (f := fun y => auditTree k x D loss i y (advance k x D i z E y))
        (fun _ _ => audit_nn _ _ _ _ _ _ _) (mem_univ w))

#print axioms audit_at
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
