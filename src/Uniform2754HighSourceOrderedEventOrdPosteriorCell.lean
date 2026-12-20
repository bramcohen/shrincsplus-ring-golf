import Uniform2754HighSourceOrderedEventOrdPosteriorResidual
import Uniform2754HighSourceOrderedEventOrdPosteriorIff

/-! One exact scalar test per cell. Its data are counts of actual buckets, including the accumulated passes and observed state path. The companion census alone does not give these counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {X : Type} [Fintype X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def pathLoss (g : X → ℚ) : ℕ → X → (Bucket q → Prop) → ℚ
  | 0, _, _ => 0
  | i+1, z, E => residual k x D g i z E

theorem path_iff (n : ℕ) (start : X) (g : X → ℚ) :
    auditTree k x D (pathLoss k x D g) n start (fun _ => True) = 0 ↔
      ConditionalContinuation k x D n start g := by
  rw [audit_iff]
  constructor
  · intro h i z E hr
    exact (residual_iff k x D g i z E).mp (h _ _ _ hr)
  · intro h i z E hr
    cases i with
    | zero => exact le_rfl
    | succ i => exact (residual_iff k x D g i z E).mpr (h i z E hr)

variable (B : Ticket → BlockData q X) (s : Ticket → X) (G : Ticket → X → ℚ)

def cellError : ℚ :=
  ∑ t, auditTree k t (B t) (pathLoss k t (B t) (G t)) 11 (s t) (fun _ => True)

theorem cellError_iff :
    cellError k B s G = 0 ↔ ∀ t, ConditionalContinuation k t (B t) 11 (s t) (G t) := by
  unfold cellError
  rw [sum_eq_zero_iff_of_nonneg (fun t _ => audit_nn _ _ _ _ _ _ _)]
  simp only [mem_univ,forall_true_left,path_iff]

#print axioms cellError_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
