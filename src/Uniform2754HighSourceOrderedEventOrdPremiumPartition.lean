import Uniform2754HighSourceOrderedEventOrdPremiumMissing

/-! Disjoint readout boxes. An arbitrary continuation may still inspect
the entire bucket, so a shared visit is not treated as independent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} {A : Type} [Fintype A]

def refineBox (H : Fin q → Ticket → Prop) (read : Ticket → A)
    (f : Fin q → A) (i : Fin q) (y : Ticket) : Prop :=
  H i y ∧ read y = f i

def boxValue (H : Fin q → Ticket → Prop) (P : Bucket q → Prop)
    (V : Bucket q → ℚ) : ℚ :=
  avg (fun b => Masks.ind (history H b ∧ P b) * V b)

theorem refine_value (H : Fin q → Ticket → Prop) (read : Ticket → A)
    (P : (Fin q → A) → Bucket q → Prop) (V : Bucket q → ℚ) :
    boxValue H (fun b => P (fun i => read (b i)) b) V =
      ∑ f, boxValue (refineBox H read f) (P f) V := by
  unfold boxValue avg
  rw [← sum_div,sum_comm (s := (univ : Finset (Fin q → A)))]
  apply congrArg (fun v : ℚ => v / (Fintype.card (Bucket q) : ℚ))
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single (fun i => read (b i))]
  · have e : history (refineBox H read (fun i => read (b i))) b ↔ history H b :=
      ⟨fun h i => (h i).1, fun h i => ⟨h i,rfl⟩⟩
    rw [e]
  · intro f _ hf
    have hn : ¬ history (refineBox H read f) b :=
      fun h => hf (funext fun i => (h i).2.symm)
    simp [Masks.ind,hn]
  · simp

#print axioms refine_value
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
